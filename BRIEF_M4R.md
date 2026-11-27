# BRIEF M4R — the reduced case: `I_Γ = (F,G)`, separators, and Cayley–Bacharach for distinct points (john)

Paper M, companion to M4 (AF+BG on jack). This job supplies the half the general Cayley–Bacharach needs but
that does not require the full Noether theorem: in the transversal distinct-points situation, the vanishing
ideal of the intersection is exactly `(F,G)`, and the general CB follows by dimension counting.

Machine: you are ON john. Work directly in `/Users/john/lean/paperM_john` (do not ssh).

## What exists (all green, do not re-derive)

- `PaperM/Mult.lean` (M1, copied from jack): `intMult`, its API.
- `PaperM/Graded.lean` (M2): `quotPiece`, `graded_finrank`, `graded_finrank_boundary`, `bezout_number`.
- `PaperM/Bridge.lean` (M3, copied from jack): `isectSet_finite`, `intMult_lt_top`, `cone_additivity`,
  `bezout_plane`, `bezout_plane_distinct`.
- `PaperM/Defs.lean` (M4-S): `ImposesIndependentConditions`, `MeetInDistinctPoints`, `NoetherConditions`, ...
- `PaperM/CBGeneral.lean` (M5-GP): `cayleyBacharach_GP`, `cayleyBacharach_GP_le`, `mem_span_of_cayleyBacharach_GP`.
- `DESIGN_M4.md` §2.1–2.4 and §4 (D3, D8) — read this first.

## Setting

`K` algebraically closed, `F`, `G` nonzero forms of degrees `m`, `n`, `IsRelPrime F G`, intersecting in
exactly `m·n` distinct points `Γ = {P 0, …, P (mn−1)}` (in the sense of `MeetInDistinctPoints`), all of them
transversal (`intMult = 1`).

## Targets, in order

1. **Nonzerodivisor line** (DESIGN D3). A linear form `L` with `L(P) ≠ 0` for every `P ∈ Γ` is a
   nonzerodivisor on `A = S ⧸ (F,G)` (equivalently `F, G, L` is a regular sequence in the relevant degrees).
   Prove the version you need; note that `K` algebraically closed gives infinitely many linear forms to choose
   from (`avoiding_line_exists`).
2. **`vanishingIdeal_eq_span`** (DESIGN D8, reduced AF+BG): the ideal of forms vanishing on Γ equals
   `(F,G)` in every degree. Route: `(F,G) ⊆ I_Γ` is immediate; get equality by comparing `finrank` at
   degree `m+n−3` and then `m+n−2` (M2's `graded_finrank_boundary` and Bézout `bezout_plane_distinct`), then
   multiply by powers of a nonzerodivisor to reach all degrees, or argue with Hilbert functions.
3. **Separators**: for each `j` there is a form of degree `m+n−2` vanishing on `Γ ∖ {P j}` but not at `P j`
   (`exists_separator`), and none of degree `m+n−3` exists — the exactness of the CB degree bound.
4. **Cayley–Bacharach, distinct case** (`cayleyBacharach_distinct`, the DESIGN §2.1 statement for `IsAlgClosed`
   with `MeetInDistinctPoints` and no extra independence hypothesis): a form of degree `≤ m+n−3` vanishing at
   all points of `Γ ∖ {P j}` vanishes at `P j`. Prefer deriving it from 2 and 3 without the socle lemma; if a
   step needs the socle of a two-variable complete intersection (DESIGN D4), record that obstruction precisely.

## Rules

- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option ... in` cheats; standard axioms only.
- Do not edit Mathlib; do not copy from the `lean-eval` / `lean-bezout-multiplicity` / `Stacks` / `Tengoku` /
  `cayley-bacharach` repositories — derive it here.
- Incremental discipline: a new file `PaperM/Reduced.lean` (add `import PaperM.Reduced` to `PaperM.lean`), each
  lemma compiled as it lands, `STATUS.md` updated after each one so a restart resumes from the files.
- Time box 240 minutes. Report `REPORT_M4R.md`: files, lines, sha256, compile commands + output tails,
  `#print axioms` per main theorem, per target PROVED / PARTIAL / NOT ATTEMPTED.
