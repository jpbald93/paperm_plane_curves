# BRIEF M3 — local–global bridge: `Σ_P I(P;F,G) = dim (S/(F,G))_d` (jack)

Paper M. M1 (local intersection multiplicity) and M2 (graded count) are both green on this machine:
`PaperM/Mult.lean` and `PaperM/Graded.lean` compile, `PaperM.lean` imports both. This job is the bridge:
the degree-`d` dimension of `S ⧸ (F,G)` equals the sum of the local multiplicities over the intersection
points — i.e. Bézout for plane curves.

## Machine

```
ssh jackagent@100.72.132.55
cd /home/jackagent/paperM_jack          # Lean v4.33.1 + Mathlib, library PaperM, builds clean
~/.elan/bin/lake env lean PaperM/<File>.lean
```

Write in `~/paperM_jack/PaperM/Bridge.lean` (add `import PaperM.Bridge` to `PaperM.lean`).

## What already exists (do not re-derive)

From `PaperM/Mult.lean` (M1):
- `intMult P F G : ℕ∞` — `Module.length K (Localization.AtPrime (ker (eval q)) ⧸ span {f,g})` in a chart;
  `⊤` means infinite length.
- `intMult_chart_independent`, `intMult_ne_zero_iff`, `intMult_eq_zero_iff`,
  `intMult_mul_left` (additivity in the first argument, no hypotheses),
  `intMult_linForm` (two distinct lines through `P` give `1`),
  `one_le_intMult`, `one_le_intMult_of_isRelPrime`, `multP_mul_multP_le_intMult`.
- **Not proved:** `intMult P F G < ⊤` when `F`, `G` have no common component through `P`. That is Target 0 here.

From `PaperM/Graded.lean` (M2):
- `quotPiece I d` = image of `S_d` in `S ⧸ I`; `graded_finrank`, `graded_finrank_large(_sharp)`,
  `bezout_number {F G} (hF0) (hG0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) :
  ∃ D, ∀ d ≥ D, finrank K (quotPiece (Ideal.span {F,G}) d) = m * n`, with `D = m + n - 2`.
- Convention: `IsRelPrime F G` is the "no common factor" hypothesis (`IsCoprime` is unusable for positive degree).

## Targets, in this order

0. **Finiteness.** For `F`, `G` with no common factor, prove `intMult P F G ≠ ⊤` (equivalently
   `< ⊤` in `ℕ∞`) for every point. The cleanest route is local: in the two-variable local ring,
   `R ⧸ (f,g)` has finite length when `f`, `g` have no common factor in `R` — via `Ideal.span {f,g}`
   containing a power of the maximal ideal (a resultant/`IsArtinian`-style argument, or the
   `IsRelPrime` + `Module.Finite` route). If only a stronger hypothesis (e.g. an infinite field, or
   `P` rational) gets it, take the strongest statement you can close and say so.

1. **Local piece = local multiplicity.** For a rational point `P` with representative `v`, identify the
   `P`-local piece of `S ⧸ (F,G)` with the localisation used in `intMult`, and prove its `K`-dimension is
   `intMult P F G`. Suggested shape: let `C := V(F) ∩ V(G)` in `A³` (the affine cone), let `A := S ⧸ (F,G)`;
   for `P` let `𝔭_P` be the prime of the line through `P`; then `A_{𝔭_P}` has dimension `intMult P F G`
   (as a natural number) — and for `d` large, the degree-`d` piece of `A` splits as the direct sum of the
   degree-`d` pieces of the localisations over the finitely many lines in `C`.

2. **`cone_additivity`.** With `Z := {P : P ∈ V(F) ∩ V(G)}` finite,
   `finrank K (quotPiece (Ideal.span {F,G}) d) = ∑ P ∈ Z, (intMult P F G).toNat` for all large `d`
   (state the exact `d` bound you get). Use the Artinian/CRT decomposition
   (`Ideal.quotientInfRingEquivPiQuotient` is Mathlib's CRT for coprime ideals) and M2's graded count.

3. **`bezout_plane`.** `∑ P ∈ Z, (intMult P F G).toNat = m * n` — immediate from 2 and `bezout_number`.

4. **`bezout_plane_distinct`.** If the intersection consists of `m·n` distinct points with each
   `intMult = 1`, then `#Z = m·n` and conversely.

## Notes

- Keep the statements as close as the mathematics allows to the classical Bézout: the paper cites Bézout
  as an instance of the public lean-eval benchmark result (`bezout_projective_multiplicity`), so this
  development only has to be correct and self-contained, never "first".
- Finiteness of `Z` (finiteness of the projective intersection for coprime `F`, `G`) may be needed as an
  explicit hypothesis rather than proved; if so, state it as a hypothesis and note it in the report. Prefer
  a compiling theorem with an honest hypothesis over an unfinished general one.
- Split the work if you must (Target 0+1 first, then the global sum); every partial result that compiles and
  is recorded in `STATUS.md` is useful to the follow-up job.
- Do not modify `PaperM/Mult.lean` or `PaperM/Graded.lean` except to add imports; do not edit Mathlib.

## Rules

- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option ... in` cheats; standard axioms only.
- No copying code from `lean-eval`, `Pksingh1992/lean-bezout-multiplicity`, `AxiomMath/Stacks` or `Tengoku`.
- Time box 240 minutes. Keep `STATUS.md` current (what compiles, what does not, exact next step) so a
  follow-up job resumes without you.
- Report at the end: `REPORT_M3.md` — files, line counts, sha256, exact compile commands and output tails,
  `#print axioms` for each main theorem, and per target PROVED / PARTIAL (what is missing) / NOT ATTEMPTED.

## Deliverables

- `~/paperM_jack/PaperM/Bridge.lean` compiling on jack (plus the `PaperM.lean` import line).
- `~/paperM_jack/REPORT_M3.md`, `~/paperM_jack/STATUS.md`.
