# REPORT M3: local–global bridge and Bézout for plane curves (jack)

## Files

| file | lines | sha256 |
|---|---|---|
| PaperM/Bridge.lean (new) | 1219 | e2ee7da8304803d33cf30c9fa05e4f70a6cf9845f2f6472f40c8e71bf8bbabd7 |
| PaperM.lean (adds `import PaperM.Bridge`) | 8 | db40536d43496dac2c7284fab46a8edef6d9057f45ced7ddde3197c8b7ab6844 |
| PaperM/Mult.lean (unchanged) | 1081 | 67c73f73d90e59ce9c14aacaa6b0df9960ce0a9b0b8960edcf390d84ca56afb2 |
| PaperM/Graded.lean (unchanged) | 327 | 2f5fbc05e81528ff6d40c91876568eff3533a8707255fe47d5333f5ca4baa37a |

Lean v4.33.1, Mathlib v4.33.1. I did not change Mathlib, Mult.lean or Graded.lean.

## Compile

```
cd /home/jackagent/paperM_jack
~/.elan/bin/lake env lean PaperM/Bridge.lean     # no output, exit=0
~/.elan/bin/lake build
  ✔ [8708/8710] Built PaperM.Bridge (9.2s)
  ✔ [8709/8710] Built PaperM (2.5s)
  Build completed successfully (8710 jobs).
```

There is no `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in Bridge.lean (checked with grep).

## Axioms (`#print axioms`, run from a file that does `import PaperM`)

Every one of these depends only on `[propext, Classical.choice, Quot.sound]`:
`intMult_le_mul`, `intMult_ne_top`, `isectSet_finite`, `locAEquiv`, `local_piece_eq_intMult`,
`finrank_local_piece_eq_intMult`, `affQ_splits`, `cone_additivity`, `bezout_plane`,
`bezout_plane_enat`, `bezout_plane_distinct`.

## How the proof goes

For a linear form `L`, let `AffQ F G L := S ⧸ (F, G, L - 1)`. This is the coordinate ring of `V(F) ∩ V(G) ∩ {L ≠ 0}`.

* **Part A (any field).** Let `affPiece d` be the image of `S_d` in `AffQ`. These images form an increasing chain, because `p ≡ L·p`. Their union is all of `AffQ`. Each one is the image of `quotPiece (F,G) d`, so by M2 its dimension is at most `m n`. Therefore `AffQ` is finite-dimensional and `dim AffQ ≤ m n` (`finrank_affQ_le`).
* **Part B (any field).** Take `x` with `F x = G x = 0` and `L x = 1`, and a chart `i` with `x i ≠ 0`. I built explicit inverse `K`-algebra maps between `AffQ_{𝔪_x}` and `O_P ⧸ (f,g)`. The maps are `X_j ↦ X_j / L` and `X_j ↦ X_j / X_i`. This gives `locAEquiv` and `length_locA : length = intMultAt x i F G`.
* **Target 0.** `AffQ` is Artinian, so `AffQ → AffQ_𝔪` is surjective and `I ≤ dim AffQ ≤ m n`. Use `L = X_i / x_i` for this step.
* **Z finite.** On the set `{X_i ≠ 0}`, the points of `Z` inject into `Spec AffQ`, and that spectrum is finite (`isectSet_finite`).
* **Part C (IsAlgClosed).**
  1. A Vandermonde-type choice `L = X₀ + t X₁ + t² X₂` gives a form with no zero on `Z` (`exists_line_missing`, using that `K` is infinite).
  2. By the Nullstellensatz, `(F,G,L) ⊇ 𝔪^N`. Then `·L : (S/(F,G))_e → (S/(F,G))_{e+1}` is surjective, and by M2's dimension count it is bijective once `e ≥ max(N-1, m+n-2)`.
  3. It follows that `S_d ∩ (F,G,L-1) ⊆ (F,G)` for large `d` (`exists_saturation`, which uses a component-by-component recursion), so `dim AffQ = m n` (`finrank_affQ_eq`).
  4. Mathlib's `PrimeSpectrum.toPiLocalizationEquiv` (`AffQ ≅ ∏_𝔭 AffQ_𝔭`), together with the Nullstellensatz (every prime of `AffQ` is a point, `ptSpec_surjective`), turns this into a sum over `Z`.

## Targets

| # | status | main statement(s) |
|---|---|---|
| 0 | **PROVED** for any field and any point, with hypotheses F, G ≠ 0, homogeneous, `IsRelPrime F G` | `intMult_le_mul : intMult P F G ≤ m*n`; `intMult_ne_top`; `intMult_lt_top` |
| 1 | **PROVED** (any field) | `locAEquiv : LocA ≃ₐ[K] Loc i (affPt x i) ⧸ span{f,g}`; `local_piece_eq_intMult : length K (LocA …) = intMult P F G`; `finrank_local_piece_eq_intMult`; splitting `affQ_splits` (IsAlgClosed); and for `d ≫ 0`, `(S/(F,G))_d ≅ AffQ` (`finrank_affPiece_eq`, `exists_saturation`) |
| 2 | **PROVED** (IsAlgClosed) | `cone_additivity (hd : m + n ≤ d + 2) : finrank K (quotPiece (span{F,G}) d) = ∑ P ∈ Z, (intMult P F G).toNat`. The bound is exactly `d ≥ m + n - 2`, the same as M2's sharp bound. `cone_additivity'` gives the `∃ D` form. |
| 3 | **PROVED** (IsAlgClosed) | `bezout_plane : ∑ P ∈ Z, (intMult P F G).toNat = m * n`; `bezout_plane_enat` is the same sum in `ℕ∞` without `toNat` |
| 4 | **PROVED** (IsAlgClosed) | `bezout_plane_distinct : (∀ P ∈ isectSet F G, intMult P F G = 1) ↔ Z.card = m * n` |

Here `Z = (isectSet_finite hF0 hG0 hF hG hFG).toFinset`, where `isectSet F G = {P | OnCurve P F ∧ OnCurve P G}`.

## Hypotheses and caveats

* **Finiteness of Z is proved, not assumed.** It holds over any field (`isectSet_finite`).
* **Targets 2–4 assume `[IsAlgClosed K]`.** Over a field that is not algebraically closed, `Σ_{rational P} I(P)` can be smaller than `m n`, because closed points of higher degree are missing from the sum. So the statement is false there without an extra degree weight. Targets 0 and 1 have no hypothesis on `K`.
* The hypothesis "no common factor" is `IsRelPrime F G`, following M2's convention.
* No code was taken from lean-eval, lean-bezout-multiplicity, AxiomMath/Stacks or Tengoku.
