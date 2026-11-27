# BRIEF M4 — Max Noether's AF+BG theorem (jack)

Paper M, the core novel step. `DESIGN_M4.md` §1 pins the statement and the hypothesis; this job proves it.

Machine: you are ON jack. Work directly in `/home/jackagent/paperM_jack` (do not ssh).

## What exists (all green, do not re-derive)

- `PaperM/Mult.lean` (M1): `intMult : ℕ∞` and its API (`intMult_chart_independent`, `intMult_mul_left`,
  `intMult_linForm`, `one_le_intMult`, `multP_mul_multP_le_intMult`, ...).
- `PaperM/Graded.lean` (M2): `quotPiece`, `graded_finrank`, `graded_finrank_boundary`, `bezout_number`.
- `PaperM/Bridge.lean` (M3): `isectSet_finite`, `intMult_lt_top`, `cone_additivity`, `bezout_plane`,
  `bezout_plane_distinct`, `finrank_local_piece_eq_intMult`.
- `PaperM/Defs.lean` (M4-S, from john): `NoetherConditions`, `VanishesOnIntersection`,
  `MultBoundOnIntersection`, `multAt`, `intersectionMult`, plus sanity lemmas.
- `DESIGN_M4.md` §1: the chosen statement, why `H(P) = 0` is false, why `I ≤ mult` is wrong.

## The theorem (from DESIGN §1)

`K` algebraically closed, `F`, `G` nonzero forms of degrees `m`, `n` with `IsRelPrime F G`, `H` a form of
degree `l`. If Noether's condition holds at every `P ∈ V(F) ∩ V(G)`, then `H ∈ (F,G)`, with cofactors of
degree `l − m` and `l − n` (zero when `l < m` resp. `l < n`). No degree bound on `l`.

## Targets, in order

1. **Local form of the condition.** Prove the equivalence you need between `NoetherConditions` (global,
   `∃ C, C(P) ≠ 0, C·H ∈ (F,G)`) and the local condition `H ∈ (F,G)·𝒪_P` in the chart ring — using the
   dictionary in `Mult.lean`/`Bridge.lean` (`Loc i q`, `residue`, `Localization.AtPrime`).
2. **AF+BG reduced.** When `V(F) ∩ V(G)` is finite and `I_Γ = (F,G)` (the vanishing ideal of the intersection
   equals `(F,G)` in every degree), every form vanishing on Γ lies in `(F,G)`. State it in the form your
   induction needs.
3. **AF+BG full** (`afbg` / `noether_afbg`): the theorem above from Noether's condition at every point.
   Suggested route (Fulton §5.5, unverified against the book): choose a linear form `L` with `L(P) ≠ 0` for all
   `P ∈ Γ` and `L ∤ F`, `L ∤ G` (needs `K` infinite); write the degree-`l` part of `(F,G)` modulo `L`; use
   induction on `l` and the local conditions to peel off `L·H'`, terminating because the condition survives
   the division by `L`. If the induction does not close, land targets 1–2 and record precisely where it fails.
4. **Corollaries that the paper quotes:** `afbg_of_multBound` (the `I ≤ mult` sufficient condition implies
   the hypothesis) and `mem_of_vanishes_and_distinct` (in the reduced distinct case, `H` vanishing on Γ and
   `deg H ≤ m+n-3` gives `H ∈ (F,G)` — this is what M5 uses).

## Rules

- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option ... in` cheats; standard axioms only.
- Do not edit Mathlib; do not copy from the `lean-eval` / `lean-bezout-multiplicity` / `Stacks` / `Tengoku` /
  `cayley-bacharach` repositories — derive it here.
- Incremental discipline: a new file `PaperM/Noether.lean` (add `import PaperM.Noether` to `PaperM.lean`),
  each lemma compiled as it lands, `STATUS.md` updated after each one so a restart resumes from the files.
- Time box 240 minutes. Report `REPORT_M4.md`: files, lines, sha256, compile commands + output tails,
  `#print axioms` per main theorem, per target PROVED / PARTIAL / NOT ATTEMPTED, and every hypothesis that
  turned out unnecessary or extra.
