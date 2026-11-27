#!/bin/bash
# gate.sh — repo-level gate for Paper M (AF+BG, Bezout, Cayley–Bacharach).
#
# On success prints exactly one line:   PASS (<n> declarations, standard axioms only)
# On failure prints                       FAIL: <reason>      and exits non-zero.
# Full details of the last run go to checks/evidence/gate_last.log.
#
# Stages (all must hold):
#  0. every PaperM/*.lean is free of forbidden tokens: sorry, admit, native_decide, axiom,
#     plus constructs that could subvert the axiom report or the kernel (macro/elab/syntax,
#     non-local notation, #eval/#exit/run_cmd, set_option, import/open Lean, IO, initialize,
#     debug.*, implemented_by, extern, unsafe, csimp).  Only `local notation "S" => ...` is allowed;
#  1. `lake build` of the library and of every module PaperM/*.lean succeeds, with no error and
#     no "declaration uses 'sorry'" warning;
#  2. the gate generates checks/AxiomsGate.lean (import every module, one `#print axioms` per
#     REQUIRED declaration) and runs `lake env lean` on it; every REQUIRED declaration must exist
#     and produce exactly one report whose axioms are within {propext, Classical.choice, Quot.sound};
#  3. a sweep (checks/AxiomsSweep.lean, generated) of EVERY constant defined in a PaperM module
#     must also use only those three axioms (catches defects in non-REQUIRED declarations).
# <n> is the number of REQUIRED declarations whose axiom report was actually parsed.
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")" || { echo "FAIL: cannot cd to repo"; exit 1; }
mkdir -p checks/evidence
LOG=checks/evidence/gate_last.log
: > "$LOG"
log()  { printf '%s\n' "$*" >> "$LOG"; }
fail() { log "FAIL: $*"; echo "FAIL: $*"; exit 1; }
log "gate.sh $(date -u '+%Y-%m-%d %H:%M:%S UTC') in $(pwd)"

# --- REQUIRED declarations (namespace PaperM).  The first 29 are the brief's list (never drop one);
# --- the rest are further headline results found in the sources (Targets / `_Statement` instances).
REQUIRED="
intMult_chart_independent intMult_mul_left multP_mul_multP_le_intMult bezout_number
cone_additivity bezout_plane bezout_plane_distinct local_piece_eq_intMult afbg noether_afbg
mem_span_of_noether afbg_reduced afbg_reduced_statement afbg_of_multBound
mem_of_vanishes_and_distinct cayleyBacharach_GP mem_span_of_cayleyBacharach_GP
cayleyBacharach_distinct cayleyBacharach_statement_red mem_span_of_vanishes_off_one
exists_separator not_isSeparator imposesIndependentConditions_off_one vanishingIdeal_eq_span
cayleyBacharach mem_span_of_cayleyBacharach cayleyBacharach_statement cayleyBacharach_via_GP
cayleyBacharach_cubic_full
cayleyBacharach_GP_statement cayleyBacharach_GP_le cayleyBacharach_cubic cayleyBacharach_cubic_hind
intMult_le_mul intMult_ne_top isectSet_finite finrank_affQ_eq_sum_intMult cone_additivity'
intMult_ne_zero_iff one_le_intMult intMult_linForm noetherCondAt_iff_local
imposesIndependentConditions_of_distinct formsThrough_eq_idealPiece_of_distinct
mem_span_of_two_linear_mul_mem vanishesOnIntersection_of_noether
intersectionMult_eq_intMult intersectionMult_eq_intMult_of_homog intersectionMult_eq_intMultAt
intersectionMult_eq_one_iff_intMult_eq_one sum_intersectionMult_eq_mul flat_phiP
intersectionMult_eq_one_of_meetInDistinctPoints intersectionMult_ne_top
multP_mk_eq_multAt multP_eq_multAt_rep multAt_eq_ord0 mem_pointIdeal_pow_iff_transl
multAt_pos_iff multAt_eq_zero_iff multP_pos_iff le_multAt_iff multAt_le_intMult
multAt_le_intMult_linForm intMult_eq_zero_of_eval_ne_zero
"

[ -e .lake/packages/mathlib ] || fail "Mathlib packages missing (.lake/packages/mathlib); not fetched by the gate"
ls PaperM/*.lean >/dev/null 2>&1 || fail "no PaperM/*.lean sources"
SOURCES="PaperM.lean $(ls PaperM/*.lean | tr '\n' ' ')"
MODULES=$(for f in PaperM/*.lean; do b=$(basename "$f" .lean); echo "PaperM.$b"; done | tr '\n' ' ')
log "sources: $SOURCES"

# --- stage 0: forbidden tokens --------------------------------------------------------------
FORBID='\bsorry\b|\badmit\b|native_decide|\baxiom\b|#eval|#exit|\brun_cmd\b|\brun_tac\b|\binitialize\b|\bIO\b|\bdebug\.|\bmacro\b|\bmacro_rules\b|\belab\b|\belab_rules\b|\bsyntax\b|\bnotation\b|\binfix[lr]?\b|\bprefix\b|\bpostfix\b|import Lean|open Lean|\bset_option\b|implemented_by|@\[extern|\bunsafe\b|@\[csimp|ofReduceBool|\bsimproc\b'
hits=$(grep -nE "$FORBID" $SOURCES | grep -vE '^[^:]+:[0-9]+:local notation "S" => MvPolynomial \(Fin 3\) K$')
if [ -n "$hits" ]; then
  log "$hits"
  first=$(printf '%s\n' "$hits" | head -1 | cut -c1-160)
  fail "forbidden token: $first"
fi
log "stage 0: no forbidden tokens"

# --- stage 1: build ---------------------------------------------------------------------------
build=$(lake build PaperM $MODULES 2>&1); bst=$?
log "--- lake build PaperM $MODULES (exit $bst)"; log "$(printf '%s\n' "$build" | tail -40)"
[ "$bst" -eq 0 ] || { e=$(printf '%s\n' "$build" | grep -m1 -E 'error' | cut -c1-200); fail "build: ${e:-lake build exited $bst}"; }
printf '%s\n' "$build" | grep -qE '(^|[^a-zA-Z])error(:|\()' && fail "build: error in build output"
printf '%s\n' "$build" | grep -qE "declaration uses ['\`]sorry['\`]" && fail "build: declaration uses 'sorry'"

# --- stage 2: axiom report on REQUIRED --------------------------------------------------------
GATE=checks/AxiomsGate.lean
{
  echo "-- generated by gate.sh; do not edit"
  echo "import PaperM"
  for m in $MODULES; do echo "import $m"; done
  for t in $REQUIRED; do echo "#print axioms PaperM.$t"; done
} > "$GATE"
out=$(lake env lean "$GATE" 2>&1); ost=$?
log "--- lake env lean $GATE (exit $ost)"; log "$out"
miss=$(printf '%s\n' "$out" | grep -oE "Unknown (constant|identifier) \`[^\`]+\`" | sed -E 's/.*`(.*)`/\1/' | tr '\n' ' ')
[ -n "$miss" ] && fail "missing REQUIRED declaration(s): $miss"
[ "$ost" -eq 0 ] || fail "axiom report: lean exited $ost"
printf '%s\n' "$out" | grep -qE '(^|:)[[:space:]]*error' && fail "axiom report: Lean reported an error"
flat=$(printf '%s\n' "$out" | awk '/^'"'"'/{if(buf!="")print buf; buf=$0; next} {buf=buf" "$0} END{if(buf!="")print buf}')
reports=$(printf '%s\n' "$flat" | grep -E "depends on axioms|does not depend on any axioms")
n=0
for t in $REQUIRED; do
  te=$(printf '%s' "PaperM.$t" | sed 's/[.]/\\./g')
  c=$(printf '%s\n' "$reports" | grep -cE "^'$te' (depends on axioms|does not depend)")
  [ "$c" -eq 1 ] || fail "expected one axiom report for PaperM.$t, found $c (missing declaration?)"
  n=$((n+1))
done
nr=$(printf '%s\n' "$reports" | grep -c .)
[ "$nr" -eq "$n" ] || fail "unexpected extra axiom reports ($nr reports for $n declarations)"
printf '%s\n' "$reports" | grep "depends on axioms" | grep -qv '\]' && fail "unterminated axiom list"
ALLOW='^(propext|Classical\.choice|Quot\.sound)$'
bad=$(printf '%s\n' "$reports" | grep "depends on axioms" | sed 's/.*depends on axioms: *\[//; s/\].*//' \
      | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v '^$' | sort -u | grep -vE "$ALLOW" | tr '\n' ' ')
[ -n "$bad" ] && fail "nonstandard axioms: $bad"
log "stage 2: $n REQUIRED declarations, standard axioms only"

# --- stage 3: sweep of every constant defined in a PaperM module -----------------------------
SWEEP=checks/AxiomsSweep.lean
{
  echo "-- generated by gate.sh; do not edit"
  echo "import PaperM"
  for m in $MODULES; do echo "import $m"; done
  cat <<'LEAN'
open Lean Elab Command in
elab "#paperM_sweep" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut n : Nat := 0
  let mut bad : Array String := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? c then
      if (`PaperM).isPrefixOf mods[idx.toNat]! then
        n := n + 1
        for a in (← liftCoreM <| Lean.collectAxioms c) do
          unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
            bad := bad.push s!"{c} -> {a}"
  logInfo m!"SWEEP {n} constants, {bad.size} nonstandard"
  for b in bad do logInfo m!"SWEEPBAD {b}"
#paperM_sweep
LEAN
} > "$SWEEP"
sw=$(lake env lean "$SWEEP" 2>&1); sst=$?
log "--- lake env lean $SWEEP (exit $sst)"; log "$sw"
[ "$sst" -eq 0 ] || fail "sweep: lean exited $sst"
sline=$(printf '%s\n' "$sw" | grep -oE 'SWEEP [0-9]+ constants, [0-9]+ nonstandard' | head -1)
[ -n "$sline" ] || fail "sweep: no SWEEP line"
nconst=$(printf '%s' "$sline" | awk '{print $2}'); nbad=$(printf '%s' "$sline" | awk '{print $4}')
[ "$nconst" -gt 0 ] || fail "sweep: no PaperM constants found"
if [ "$nbad" -ne 0 ]; then
  b=$(printf '%s\n' "$sw" | grep -oE 'SWEEPBAD .*' | head -3 | sed 's/SWEEPBAD //' | tr '\n' ';')
  fail "nonstandard axioms (sweep, $nbad constants): $b"
fi
log "stage 3: sweep of $nconst PaperM constants, standard axioms only"

log "PASS ($n declarations, standard axioms only)"
echo "PASS ($n declarations, standard axioms only)"
