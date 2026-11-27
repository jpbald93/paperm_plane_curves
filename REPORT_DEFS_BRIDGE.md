# REPORT — Defs/Mult multiplicity bridge (risk R3), jack

**Verdict: PROVED.** Risk R3 is closed. `PaperM.Defs.intersectionMult` (the length of `S_𝔭 ⧸ (F,G)` over
`S_𝔭`) equals the chart multiplicity `PaperM.intMult` at every point, for **all forms**, over **any field**.
`bash gate.sh` → `PASS (54 declarations, standard axioms only)` (46 before + 8 new; sweep: 791 constants,
0 nonstandard). `bash tests/tamper.sh` → `PASS (6/6 defects rejected)`, deep variants also rejected, real
tree untouched.

## Files touched
- **new** `PaperM/DefsBridge.lean` (521 lines, written in incremental appends, compiled after each step;
  compiles with no errors and no warnings).
- `PaperM.lean`: one line added, `import PaperM.DefsBridge`.
- `gate.sh`: 8 names added to `REQUIRED` (nothing removed).
- No existing proof file edited.

## Main theorem (statement as in the brief)
```lean
theorem intersectionMult_eq_intMult (v : Fin 3 → K) (hv : v ≠ 0) (F G : S) (m n : ℕ)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (_hF0 : F ≠ 0) (_hG0 : G ≠ 0)
    (_hFG : IsRelPrime F G) :
    (intersectionMult F G v : ℕ∞) = intMult (Projectivization.mk K v hv) F G
```
`K` is any field (`[Field K]`). **About the hypotheses:** `F ≠ 0`, `G ≠ 0` and `IsRelPrime F G` are in the
brief's statement but the proof doesn't need them. They are carried as `_`-prefixed arguments so the
required statement is kept exactly. The sharp version is:

```lean
theorem intersectionMult_eq_intMult_of_homog (v : Fin 3 → K) (hv : v ≠ 0) {F G : S} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intersectionMult F G v = intMult (Projectivization.mk K v hv) F G
```
This holds in `ℕ∞`, and both sides are `⊤` exactly when `F` and `G` share a component through `[v]`.
Homogeneity is used on both sides, so there is no one-sided hypothesis to report. Chart form:
`intersectionMult_eq_intMultAt v hi hF hG : intersectionMult F G v = intMultAt v i F G` for any `i` with `v i ≠ 0`.

## Companion forms
- `intersectionMult_eq_one_iff_intMult_eq_one (v) (hv) (hF) (hG) :
   intersectionMult F G v = 1 ↔ intMult (mk K v hv) F G = 1`. Any field, forms only.
- `sum_intersectionMult_eq_mul [IsAlgClosed K] (hF0 hG0 hF hG hFG) :
   ∑ P ∈ (isectSet_finite hF0 hG0 hF hG hFG).toFinset, (intersectionMult F G P.rep).toNat = m * n`.
   This has the same shape and hypotheses as `bezout_plane`/`cone_additivity`, and is transported from `bezout_plane`.
- `intersectionMult_eq_one_of_meetInDistinctPoints [IsAlgClosed K] … (hP : MeetInDistinctPoints F G m n P) (j) :
   intersectionMult F G (P j) = 1`. So `MeetInDistinctPoints` means transversal intersection in the `Defs`
   sense, as in the classical statement.
- Also: `intersectionMult_rep` (`intersectionMult F G P.rep = intMult P F G`), `intersectionMult_ne_top`
  (finite for coprime nonzero forms), and `flat_phiP` (flatness of the comparison map).

## Proof route
Fix `i` with `v i ≠ 0`. Write `A = K[x_j : j ≠ i]`, `O = A_{𝔪_q}` with `q = affPt v i`, and `S_𝔭 = LocalAt v`.
1. **Residue map** `ptRes : S_𝔭 → K(t)`. It extends `H ↦ H(t·v)`, whose kernel is `pointIdeal v`. An element
   with nonzero residue is a unit.
2. **Comparison map** `phiP : O →ₐ[K] S_𝔭`, sending `x_j ↦ X_j / X_i`.
   - `phiP (locMap F) = X_i^{-m} F` for a form `F` of degree `m` (`phiP_locMap`). Hence
     `(f,g)·S_𝔭 = localIdeal F G v` (`map_span_phiP`).
   - `ptRes ∘ phiP = C ∘ residue`, so `phiP` is a local homomorphism (`isLocalHom_phiP`).
3. **Maximal ideal extends to maximal ideal** (`map_maximalIdeal_phiP`). Every homogeneous component of an
   element of `𝔭` vanishes at `v`, and each one equals `X_i^e · phiP(element of 𝔪_O)`.
4. **Flatness** (`flat_phiP`). Let `θ : A[T] → S_𝔭` send `x_j ↦ X_j/X_i` and `T ↦ X_i`.
   - `θ` is injective: use `σ : S → A[T]` with `θ ∘ σ = algebraMap`; every `b` has some `T^N b ∈ im σ`.
   - Every element of `S_𝔭` is `θ(σ a)/θ(σ s)`. So `S_𝔭` is the localisation of `A[T]` at `θ⁻¹(units)`.
   - Therefore `A → A[T] → S_𝔭` is flat. Localising at `𝔪` (`Module.flat_iff_of_isLocalization`)
     gives `O → S_𝔭` flat.
5. **Lengths.** Mathlib's `IsLocalRing.length_baseChange`, combined with `quotIdealMapEquivTensorQuot` and step 3,
   gives `ℓ_{S_𝔭}(S_𝔭 ⧸ J S_𝔭) = ℓ_O(O ⧸ J)`. Then `IsLocalRing.length_restrictScalars`, with residue field
   `O/𝔪 ≅ K` (`length_quot_maximalIdeal`), gives `ℓ_O = ℓ_K`.
6. Chart independence (`intMult_chart_independent`) passes from `intMultAt v i` to `intMult (mk K v hv)`.

`local_piece_eq_intMult` (Bridge.lean) wasn't needed. The direct flat comparison was shorter.

## Axioms
Every new declaration depends only on `[propext, Classical.choice, Quot.sound]`. This is confirmed by the
gate's REQUIRED report and its full sweep. No `sorry`/`admit`/`axiom`/`native_decide`/`set_option`.

## Not done / caveats
- Nothing in the brief is unproved.
- The docstrings of `LocalAt`/`intersectionMult` in `Defs.lean` still say the bridge is "to be proved (R3)".
  They are stale now, but I left them because the rules forbid editing existing files. A one-line docstring
  update pointing to `PaperM/DefsBridge.lean` is recommended when that file may be touched.
- The `MultBoundOnIntersection`/`multAt` side (`multAt v H` vs `multP`) is **not** covered by this bridge.
  It was not part of the brief.
