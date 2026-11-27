# REPORT M4R — the reduced case: `I_Γ = (F,G)`, separators, Cayley–Bacharach for distinct points (jack)

Date: 2026-11-27 (finished 01:11 UTC). Machine: **jack**, `/home/jackagent/paperM_jack`. The brief says john,
but the launch instruction said jack, so the work was done on jack. Toolchain: Lean v4.33.1, Mathlib v4.33.1.

## Summary

All four targets are **PROVED**. John's `CayleyBacharach_Statement K` from `Defs.lean` (DESIGN §2.1) is proved
unchanged as `cayleyBacharach_statement`. The proof does **not use the socle lemma (D4)**: an elementary
three-variable Koszul argument replaces it. Only the standard axioms are used, and there is no `sorry`, `admit`,
`axiom`, `native_decide` or `set_option`.

## Files

| file | lines | sha256 |
|---|---|---|
| PaperM/Reduced.lean (new) | 432 | 412e2981d34c074562739ba3f2021369d3f76863f304bc33c6d88060061b1ce5 |
| PaperM.lean (adds `import PaperM.Reduced`) | 11 | b1b84a1c8ab47ef6dace958aa09c7ed865f8488481dc551bdc45e687e5e072c0 |
| Mult, Graded, Bridge, Defs, Noether | unchanged | unchanged |

`PaperM/CBGeneral.lean` (M5-GP), listed in the brief, is not on jack. It was not needed.

## Compile

```
$ ~/.elan/bin/lake env lean PaperM/Reduced.lean      # exit 0, no output (no warnings)
$ ~/.elan/bin/lake build
✔ [8711/8713] Built PaperM.Reduced (3.6s)
✔ [8712/8713] Built PaperM (2.5s)
Build completed successfully (8713 jobs).
```

## Axioms (`#print axioms`, all `[propext, Classical.choice, Quot.sound]`)

avoiding_line_exists, mem_of_homog_mul_mem, mem_of_linear_mul_mem, mk_mem_nonZeroDivisors,
exists_nonZeroDivisor_line, vanishingIdeal_eq_span, finrank_formsThrough_add, mem_span_of_two_linear_mul_mem,
mem_span_of_vanishes_off_one, cayleyBacharach_distinct, cayleyBacharach_statement, exists_separator,
not_isSeparator, imposesIndependentConditions_off_one.

## Targets

| target | status | Lean names |
|---|---|---|
| 1. Nonzerodivisor line (D3) | **PROVED** | `avoiding_line_exists` (`K` infinite, finitely many points). `mem_of_homog_mul_mem`: if a form `L` of any degree has no zero on `V(F)∩V(G)`, then `L p ∈ (F,G) ⇒ p ∈ (F,G)` for every `p`; needs only IsAlgClosed and coprimality, not reducedness. `mem_of_linear_mul_mem`: the same in the reduced setting, with `L(P i) ≠ 0`. `mk_mem_nonZeroDivisors`: `[L] ∈ (S ⧸ (F,G))⁰`. `exists_nonZeroDivisor_line` |
| 2. `vanishingIdeal_eq_span` (D8) | **PROVED** | `vanishingIdeal_eq_span`: `formsThrough (range P) d = (F,G) ⊓ S_d` for every `d`. `finrank_formsThrough_add`: Hilbert function `dim I_Γ(d) + dim (S/(F,G))_d = C(d+2,2)` |
| 3. Separators | **PROVED** | `exists_separator`: `∃ Y, IsSeparator P j (m+n−2) Y`. `not_isSeparator`: there is none of degree `s` with `s+3 ≤ m+n`. Extras: `choose_le_finrank_formsThrough_add` (any field), `imposesIndependentConditions_off_one` (DESIGN §2.2: `Γ∖{P j}` imposes independent conditions in degree `m+n−3`) |
| 4. CB, distinct case | **PROVED** | `cayleyBacharach_distinct`, `cayleyBacharach_statement : CayleyBacharach_Statement K`, `mem_span_of_vanishes_off_one` (membership form: `E ∈ (F,G)`) |

## Route

- **T1.** I did not use a graded regular-sequence count. If `L` misses `V(F,G)`, then every homogeneous component
  of `p` satisfies Noether's conditions with `C = L`, so M4's `mem_span_of_noether` (AF+BG) applies.
  The components lie in `(F,G)` because `(F,G)` is homogeneous (`homogeneousComponent_mem_span_pair`).
  `commonZero_eq_smul` converts "misses every `P i`" into "misses `V(F,G)`", using `meetInDistinct_spec`.
- **T2.** M4's `afbg_reduced_statement` gives `⊆`. Evaluation gives `⊇`. No `finrank` comparison is needed,
  because M4 already proved AF+BG reduced in every degree.
- **T4 without the socle lemma.** The key result is `mem_span_of_two_linear_mul_mem`, which holds over any field.
  - **Statement.** `F`, `G` are coprime forms. `M₁`, `M₂` are linear forms with `M₁ ∤ M₂`. `Y` has degree `s`,
    with `s+3 ≤ m+n`. If `M₁Y` and `M₂Y` lie in `(F,G)`, then `Y ∈ (F,G)`.
  - **Step 1: write the products in `(F,G)`.** Write `M₁Y = aF + bG` and `M₂Y = cF + dG` with homogeneous
    cofactors. Then `(M₂a − M₁c)F = (M₁d − M₂b)G`.
  - **Step 2: the syzygy vanishes.** The form `M₂a − M₁c` has degree `s+2−m < n`. By the relation it is divisible
    by `G`, so it is zero, and therefore `M₁d = M₂b`.
  - **Step 3: cancel `M₁`.** `M₁` is prime and does not divide `M₂`, so `M₁ | a` and `M₁ | b`. Cancelling `M₁`
    gives `Y ∈ (F,G)`.
  - **Application.** Choose `M₁`, `M₂` through `P j` (`exists_two_lines`). Then `M_k E` vanishes on all of `Γ`,
    so `M_k E ∈ (F,G)` by T2. The lemma gives `E ∈ (F,G)`, hence `E(P j) = 0`.
  - The descending induction of DESIGN §2.4 (steps 2–4) and the socle of `K[y,z]/(f,g)` are therefore
    **unnecessary**. The degree bound enters only through `s+2−m < n`.
- **T3.** For existence, compare dimensions. `dim I_Γ(m+n−2) = C(m+n,2) − mn` follows from T2 and M2's
  `graded_finrank_large_sharp`. Any `mn−1` points impose at most `mn−1` conditions, so
  `I_{Γ∖P j}(m+n−2) ⊋ I_Γ(m+n−2)`. For non-existence in degree `≤ m+n−3`, use T4.

## Hypotheses: notes

- T1 (`mem_of_homog_mul_mem`) does not need distinct points, only that `L` has no zero on `V(F)∩V(G)`.
- The Koszul lemma is field-independent. `IsAlgClosed` enters only through AF+BG reduced (T2) and Bézout (M3).
