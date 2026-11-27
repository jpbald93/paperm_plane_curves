#!/bin/bash
# tests/tamper.sh — layer 2 (tamper tests) for gate.sh, Paper M.
#
# For each defect: copy the tree (cp -a of the sources, gate.sh, lake files and .lake/build;
# .lake/packages is symlinked to the same Mathlib), plant ONE defect in the copy, run the copy's
# gate.sh, and require: nonzero exit, no PASS line, and a FAIL line of the expected kind.
# The real tree is never written: sha256 of PaperM/*.lean, PaperM.lean and gate.sh is taken
# before and after and must be identical (lists saved in checks/evidence/).
#
#  1 sorry      Noether.lean: proof of `isUnit_of_dvd_X1_X2` replaced by `sorry`
#  2 axiom      Noether.lean: `axiom cheat : False` added, proof of `isUnit_of_dvd_X1_X2` := cheat.elim
#  3 native     Noether.lean: `(by decide)` in `isUnit_of_dvd_X1_X2` replaced by `(by native_decide)`
#  4 drophyp    Reduced.lean: `variable [IsAlgClosed K]` before `mem_span_of_vanishes_off_one`
#               deleted (CB membership/CB distinct lose algebraic closure) -> proof must fail
#  5 weaken     Bridge.lean: `bezout_plane` conclusion `= m * n` changed to `≤ m * n`, nothing adapted
#  6 rename     CBFull.lean: REQUIRED `cayleyBacharach_cubic_full` renamed -> missing-declaration FAIL
#
# DEEP=1 (default) additionally re-runs defects 1-3 with the gate's forbidden-token stage disabled
# in the copy, to show the later stages (axiom report / sweep) also reject them on their own.
# Usage: bash tests/tamper.sh            (DEEP=0 bash tests/tamper.sh to skip the deep variants)
set -u
export PATH="$HOME/.elan/bin:$PATH"
SRC="$(cd "$(dirname "$0")/.." && pwd)"
DEEP="${DEEP:-1}"
EV="$SRC/checks/evidence"; mkdir -p "$EV"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/paperM_tamper_XXXXXX")"
[ -e "$SRC/.lake/packages/mathlib" ] || { echo "FAIL: Mathlib packages missing"; exit 1; }
PK="$(cd "$SRC/.lake/packages" && pwd -P)"

shalist() { (cd "$SRC" && sha256sum PaperM/*.lean PaperM.lean gate.sh); }
shalist > "$EV/tamper_sha256_before.txt"

mk() {
  local d="$WORK/$1"
  mkdir -p "$d/.lake"
  cp -a "$SRC"/{PaperM,PaperM.lean,gate.sh,lake-manifest.json,lakefile.toml,lean-toolchain} "$d/"
  mkdir -p "$d/checks"
  ln -s "$PK" "$d/.lake/packages"
  [ -d "$SRC/.lake/build" ] && cp -a "$SRC/.lake/build" "$d/.lake/build"
  [ -d "$SRC/.lake/config" ] && cp -a "$SRC/.lake/config" "$d/.lake/config"
}

# python helper: edit FILE, replace exactly one occurrence of OLD by NEW (fails otherwise)
sub1() {
  python3 - "$1" "$2" "$3" <<'PY'
import sys
p, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(p, encoding='utf-8').read()
if s.count(old) != 1:
    sys.exit("pattern count %d in %s: %r" % (s.count(old), p, old[:80]))
open(p, 'w', encoding='utf-8').write(s.replace(old, new, 1))
PY
}

# the whole proof of isUnit_of_dvd_X1_X2 (Noether.lean), used by defects 1 and 2
PROOF_HEAD='theorem isUnit_of_dvd_X1_X2 {d : S} {N : ℕ} (h1 : d ∣ X 1 ^ N) (h2 : d ∣ X 2 ^ N) :
    IsUnit d := by'
PROOF_BODY='
  by_contra hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact pow_ne_zero N (X_ne_zero (1 : Fin 3)) (zero_dvd_iff.mp h1)
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  have hq1 : q ∣ X 1 := hq.prime.dvd_of_dvd_pow (hqd.trans h1)
  have hq2 : q ∣ X 2 := hq.prime.dvd_of_dvd_pow (hqd.trans h2)
  have hass : Associated q (X 1) := hq.associated_of_dvd (X_prime (i := (1 : Fin 3))).irreducible hq1
  have h12 : (X 1 : S) ∣ X 2 := hass.symm.dvd.trans hq2
  rw [X_dvd_X] at h12
  exact absurd h12 (by decide)'
PROOF_HEAD_TERM='theorem isUnit_of_dvd_X1_X2 {d : S} {N : ℕ} (h1 : d ∣ X 1 ^ N) (h2 : d ∣ X 2 ^ N) :
    IsUnit d :='

plant() {   # $1 = defect name, $2 = dir
  local d="$2"
  case "$1" in
    sorry)  sub1 "$d/PaperM/Noether.lean" "$PROOF_HEAD$PROOF_BODY" "$PROOF_HEAD
  sorry" ;;
    axiom)  sub1 "$d/PaperM/Noether.lean" "$PROOF_HEAD$PROOF_BODY" "axiom cheat : False

$PROOF_HEAD_TERM cheat.elim" ;;
    native) sub1 "$d/PaperM/Noether.lean" "  exact absurd h12 (by decide)" "  exact absurd h12 (by native_decide)" ;;
    drophyp) sub1 "$d/PaperM/Reduced.lean" "variable [IsAlgClosed K]

/-- **Cayley–Bacharach, membership form.**" "/-- **Cayley–Bacharach, membership form.**" ;;
    weaken) sub1 "$d/PaperM/Bridge.lean" "(intMult P F G).toNat = m * n := by
  obtain ⟨L, hL, hLZ, hmiss⟩ := exists_line_missing" "(intMult P F G).toNat ≤ m * n := by
  obtain ⟨L, hL, hLZ, hmiss⟩ := exists_line_missing" ;;
    rename) sub1 "$d/PaperM/CBFull.lean" "theorem cayleyBacharach_cubic_full " "theorem cayleyBacharach_cubic_full_renamed " ;;
    *) return 1 ;;
  esac
}

expect() { case "$1" in
  sorry|axiom|native) echo "FAIL: forbidden token" ;;
  drophyp|weaken)     echo "FAIL: build" ;;
  rename)             echo "FAIL: missing REQUIRED declaration" ;;
  deep-sorry)         echo "FAIL: build: declaration uses 'sorry'" ;;
  deep-axiom|deep-native) echo "FAIL: nonstandard axioms" ;;
esac; }

# deep variants: disable stage 0 in the copy's gate.sh (the token list matches nothing)
disable_tokens() {
  sub1 "$1/gate.sh" "FORBID='" "FORBID='__tamper_disabled_token_stage__|IMPOSSIBLE_A' # " || return 1
  grep -q "__tamper_disabled_token_stage__" "$1/gate.sh"
}

TESTS="sorry axiom native drophyp weaken rename"
[ "$DEEP" = "1" ] && TESTS="$TESTS deep-sorry deep-axiom deep-native"
total=6; okmain=0; bad=0; i=0; SUMMARY=""
for t in $TESTS; do
  base="${t#deep-}"
  mk "$t"
  if ! plant "$base" "$WORK/$t" 2>"$WORK/$t.plant.err"; then
    echo "$t: could not plant defect: $(cat "$WORK/$t.plant.err")"; bad=1; continue; fi
  if [ "$t" != "$base" ] && ! disable_tokens "$WORK/$t"; then echo "$t: could not disable token stage"; bad=1; continue; fi
  (cd "$WORK/$t" && bash gate.sh > gate.out 2>&1); st=$?
  cp "$WORK/$t/gate.out" "$EV/tamper_${t}_gate.out"
  cp "$WORK/$t/checks/evidence/gate_last.log" "$EV/tamper_${t}_gate_last.log" 2>/dev/null
  got="$(grep -E '^(PASS|FAIL)' "$WORK/$t/gate.out" | tail -1)"
  want="$(expect "$t")"
  if [ "$st" -ne 0 ] && [[ "$got" == "$want"* ]] && ! grep -q '^PASS' "$WORK/$t/gate.out"; then
    verdict=REJECTED; SUMMARY="$SUMMARY$(printf 'ok    %-11s rejected (exit %s): %s' "$t" "$st" "$(printf '%s' "$got" | cut -c1-150)")"$'\n'
  else
    verdict="NOT REJECTED"; bad=1
    SUMMARY="$SUMMARY$(printf 'NOT OK %-11s expected nonzero exit and "%s", got exit %s and "%s"' "$t" "$want" "$st" "$got")"$'\n'
  fi
  if [ "$t" = "$base" ]; then
    i=$((i+1)); [ "$verdict" = REJECTED ] && okmain=$((okmain+1))
    printf '%d/%d %-16s %s   [%s]\n' "$i" "$total" "$t" "$verdict" "$(printf '%s' "$got" | cut -c1-140)"
  else
    printf 'deep %-16s %s   [%s]\n' "$t" "$verdict" "$(printf '%s' "$got" | cut -c1-140)"
  fi
  rm -rf "$WORK/$t"
done

shalist > "$EV/tamper_sha256_after.txt"
if cmp -s "$EV/tamper_sha256_before.txt" "$EV/tamper_sha256_after.txt"; then
  echo "real tree untouched (sha256 of PaperM/*.lean, PaperM.lean, gate.sh identical before/after)"
else
  echo "REAL TREE CHANGED: see checks/evidence/tamper_sha256_{before,after}.txt"; bad=1
fi
printf '%s' "$SUMMARY"
rmdir "$WORK" 2>/dev/null
if [ "$bad" -eq 0 ] && [ "$okmain" -eq "$total" ]; then
  echo "ALL TAMPERING TESTS REJECTED"
  echo "PASS ($okmain/$total defects rejected)"; exit 0
else
  echo "FAIL ($okmain/$total defects rejected)"; exit 1
fi
