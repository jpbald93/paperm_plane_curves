# BRIEF — Paper M layers 1–9 (repo-level verification battery), jack

You are running **ON jack**, in `/home/jackagent/paperM_jack`. Do not ssh anywhere. Do not run
`lake update` or `lake exe cache get`.

The library is complete and green: eight modules (`Mult`, `Graded`, `Defs`, `Bridge`, `Noether`,
`CBGeneral`, `Reduced`, `CBFull`), 4593 lines, `lake build` clean (8715 jobs), and
`checks/AxiomsAll.lean` prints 29 headline theorems all on `[propext, Classical.choice, Quot.sound]`.
Read `checks/AxiomsAll.lean` for the declaration list.

Your job is the **repo-level verification battery** (AFM layers 1, 2, 4, 5, 7, 9) that a paper can cite.
Never edit a proof file under `PaperM/`. New files only (`gate.sh`, `tests/`, `checks/`, reports).

## Deliverable 1 — `gate.sh` at the repo root

A real gate, not a stub:

1. `lake build` the library; any error → FAIL.
2. Generate a module `checks/AxiomsGate.lean` (import `PaperM`, then one `#print axioms <name>` per
   REQUIRED declaration) and run `lake env lean` on it; parse the output.
3. FAIL if any REQUIRED declaration is missing, if any line shows an axiom outside
   `{propext, Classical.choice, Quot.sound}`, or if any source file under `PaperM/` matches
   `sorry`, `admit`, `native_decide`, or a top-level `axiom`.
4. Count the declarations actually checked and print exactly one line on success:
   `PASS (<n> declarations, standard axioms only)`; otherwise print `FAIL: <reason>` and exit non-zero.

REQUIRED list (extend it if you find more headline theorems; never drop one):
intMult_chart_independent, intMult_mul_left, multP_mul_multP_le_intMult, bezout_number,
cone_additivity, bezout_plane, bezout_plane_distinct, local_piece_eq_intMult, afbg, noether_afbg,
mem_span_of_noether, afbg_reduced, afbg_reduced_statement, afbg_of_multBound,
mem_of_vanishes_and_distinct, cayleyBacharach_GP, mem_span_of_cayleyBacharach_GP,
cayleyBacharach_distinct, cayleyBacharach_statement_red, mem_span_of_vanishes_off_one,
exists_separator, not_isSeparator, imposesIndependentConditions_off_one, vanishingIdeal_eq_span,
cayleyBacharach, mem_span_of_cayleyBacharach, cayleyBacharach_statement, cayleyBacharach_via_GP,
cayleyBacharach_cubic_full.

## Deliverable 2 — `tests/tamper.sh` (layer 2)

Copy the tree to a scratch directory (`cp -a`, keep `.lake` by symlink or reuse the oleans), plant
**six** defects there, run `gate.sh` in the copy, and require all six to be rejected (no PASS line):

1. replace one proof with `sorry` (e.g. a lemma in `Noether.lean`);
2. insert a top-level `axiom cheat : False` and use it;
3. replace a `decide`-style proof with `native_decide`;
4. delete a hypothesis from a theorem statement (e.g. drop `IsAlgClosed` or the distinctness
   hypothesis) and see the proof fail to compile;
5. weaken a conclusion (e.g. change `= m * n` to `≤ m * n` where the proof needs equality) and adapt
   nothing — expect an elaboration error;
6. rename/remove one REQUIRED declaration and expect the missing-declaration check to FAIL.

Print one line per defect: `1/6 sorry            REJECTED` … and a final `PASS (6/6 defects rejected)`.
The real tree must be untouched (`git status --porcelain`-equivalent: compare `sha256sum PaperM/*.lean`
before and after; record both lists).

## Deliverable 3 — run the house harness

If `~/leancheck/runall.sh` exists, run `bash ~/leancheck/runall.sh paperM_jack --fast` and archive its
report. If it does not exist (or refuses the layout), record exactly what is missing in the report and
deliver layers 1, 2, 4 (conclusion mutants you can generate yourself), 7 (linter if
`~/leancheck/lintlib.py` exists) and 9 (definition inventory: list every locally-defined notion in the
eight modules and say whether a bridge to a standard Mathlib notion exists, adding bridge lemmas only
in a NEW file `PaperM/Layer9Bridge.lean`).

## Deliverable 4 — `REPORT_LAYERS_1_9.md`

Verdict table (layer | checked | result | evidence), the exact commands, the sha256 of every
`PaperM/*.lean` before and after, the gate's declaration count, the tamper table, and an explicit
coverage-limits paragraph: what was NOT checked (no prose-vs-code, no blind re-formalization, no
hypothesis-ablation judgment calls that need a human).

Update `STATUS.md` after each deliverable so a restart resumes. Work until all four deliverables exist
or you have recorded exactly which one is blocked and why.
