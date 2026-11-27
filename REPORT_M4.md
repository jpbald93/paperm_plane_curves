# REPORT M4 — Max Noether's AF+BG theorem (jack)

Date: 2026-11-26 (finished 23:58 UTC). Machine: jack, `/home/jackagent/paperM_jack`. Toolchain: Lean v4.33.1, Mathlib v4.33.1.

## Summary

All targets are **PROVED**. Full AF+BG (`afbg : AFBG_Statement K`, John's statement from `Defs.lean`, unchanged) holds
for `K` algebraically closed, with no degree bound on `l`. Only the standard axioms are used, and there is no
`sorry`, `admit`, `axiom`, `native_decide` or `set_option`.

## Files

| file | lines | sha256 |
|---|---|---|
| PaperM/Noether.lean (new) | 799 | 915e4b94b517a82f8e063353430b80e1b543d291469d7933bdd48ab00299d822 |
| PaperM.lean (adds `import PaperM.Noether`) | 10 | 5b6298e67a956f38e786d965335ee6fd60a12486b6544941882844efdb4cf0ca |
| PaperM/Mult.lean, Graded.lean, Bridge.lean, Defs.lean | unchanged | unchanged |

## Compile

```
$ ~/.elan/bin/lake env lean PaperM/Noether.lean     # exit 0, no output (no warnings)
$ ~/.elan/bin/lake build
✔ [8710/8712] Built PaperM.Noether
✔ [8711/8712] Built PaperM
Build completed successfully (8712 jobs).
```

## Axioms

```
'PaperM.afbg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.noether_afbg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.mem_span_of_noether' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.noetherCondAt_iff_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.noetherCondAt_iff_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.afbg_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.afbg_reduced_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.afbg_of_multBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.mem_of_vanishes_and_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.mem_of_lineT_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof route (differs from the brief's suggestion)

I did **not** use Fulton's induction on `l`. I used this two-step argument instead:

- **Step B (any field)** `mem_of_lineT_mul_mem`: let `L = X₀ + tX₁ + t²X₂` with `(X₀,X₁,X₂)^N ⊆ (F,G,L)`
  (that is, `L` misses `V(F)∩V(G)`), and `deg F ≥ 1`. Then `L·p ∈ (F,G) ⇒ p ∈ (F,G)` for **every** `p`.
  - Restrict to the line through the substitution `killL t : X₀ ↦ −(tX₁+t²X₂)`. This map is idempotent and `p − killL p ∈ (L)`.
  - The images `F̄, Ḡ` are coprime because `X₁^N, X₂^N ∈ (F̄, Ḡ)`.
  - Koszul: `aF̄ + bḠ = 0` gives `ā = cḠ` and `b̄ = −cF̄`. Lifting back gives `p = a'F + b'G`.
  - This makes M3's degree restriction `e ≥ N, m+n−2` in `mem_of_L_mul_mem` unnecessary.
- **Step A (IsAlgClosed)** `exists_pow_mul_mem_of_noether`:
  - Noether's conditions say the colon ideal `(F,G):H` has no zero other than `0`.
  - By the Nullstellensatz, `L^k ∈ (F,G):H` for some `k`.
- **Together** (`mem_span_of_noether`): `L^k H ∈ (F,G)`, so Step B applied `k` times gives `H ∈ (F,G)`.
  - The cofactor degrees come from `exists_homog_cofactors`, which takes homogeneous components.
  - The case `m = 0` (`F` a nonzero constant) is handled separately.

## Targets

| target | status | Lean names |
|---|---|---|
| 1. Local form of the condition | **PROVED** (both directions, any field) | `noetherCondAt_iff_chart`: `NoetherCondAt F G H v ↔ locMap i q H ∈ (locMap i q F, locMap i q G)` in M1's chart ring `Loc i (affPt v i)`, for any `i` with `v i ≠ 0`. `noetherCondAt_iff_local`: `NoetherCondAt ↔ NoetherCondAtLocal` (John's `S_𝔭` form; dependency D6) |
| 2. AF+BG reduced | **PROVED** | `afbg_reduced`: if `I(P;F,G) = 1` at every `P ∈ Z`, every form vanishing on `Z` is in `(F,G)`, with cofactors. `afbg_reduced_statement : AFBG_Reduced_Statement K`. Helpers: `noetherCondAt_of_transversal` (any field), `meetInDistinct_spec` (`mn` distinct common zeros ⇒ they are all of `Z` and all transversal, via M3's Bézout) |
| 3. AF+BG full | **PROVED** | `afbg : AFBG_Statement K`, `noether_afbg` (alias), `mem_span_of_noether` |
| 4a. `afbg_of_multBound` | **PROVED** | `afbg_of_multBound`, `noetherConditions_of_multBound` (any field), `noetherCondAt_of_multBound`. Key lemma `maximalIdeal_pow_le_of_length_le`: in a Noetherian local ring, `ℓ(R/J) ≤ r ⇒ 𝔪^r ⊆ J` (Nakayama + a length chain) |
| 4b. `mem_of_vanishes_and_distinct` | **PROVED** | `mem_of_vanishes_and_distinct` (the brief's signature, with `s + 3 ≤ m + n`), `mem_of_vanishes_and_distinct'` (no degree bound) |

## Hypotheses that turned out unnecessary or extra

- **`deg H ≤ m+n−3` in T4b is unnecessary.** The bound is accepted as the unused argument `_hs`, and `mem_of_vanishes_and_distinct'` drops it.
- **No degree bound on `l` anywhere**, as DESIGN §1.1 predicted.
- **Step B needs only `deg F ≥ 1` and `L` missing the intersection.** It works over any field and in every degree.
  - It uses neither `IsRelPrime` nor `G ≠ 0`, only the Nullstellensatz-type hypothesis `(X)^N ⊆ (F,G,L)`.
  - `IsRelPrime` and `F, G ≠ 0` enter only to make `Z` finite (`isectSet_finite`), so that a missing line exists.
- **IsAlgClosed** is used only in Step A (Nullstellensatz) and in Bézout (T2's distinct-points route).
  - T1, T4a's pointwise implication and `noetherCondAt_of_transversal` hold over any field.
- **T1 needs no condition on `v`.** `noetherCondAt_iff_local` is stated and proved for every `v : Fin 3 → K`; no `v ≠ 0` hypothesis is needed.
- **T2's hypothesis "`V(F)∩V(G)` finite" is automatic** (M3's `isectSet_finite`), so it is not a hypothesis.
  - "`I_Γ = (F,G)`" is the *conclusion*, not an assumption.
  - The operative hypothesis is transversality, `I(P;F,G) = 1`.

## Notes

- The multiplicity used in T4a is John's `intersectionMult` (length over `S_𝔭`) and `multAt`, matching `MultBoundOnIntersection` in `Defs.lean`.
- T2 uses jack's M1 `intMult` (chart length over `K`).
- The bridge between the two multiplicities (risk R3) was **not** needed for any target, so it was not attempted.
- Fulton citations remain unverified (no copy available), as recorded in DESIGN_M4.
