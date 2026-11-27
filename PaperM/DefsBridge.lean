import Mathlib
import PaperM.Mult
import PaperM.Defs
import PaperM.Noether
import PaperM.Bridge

/-!
# Paper M — the `Defs` / `Mult` multiplicity bridge (risk R3)

`intersectionMult F G v = length_{S_𝔭} (S_𝔭 ⧸ (F, G))` (with `𝔭 = pointIdeal v`, `Defs.lean`) agrees
with the chart multiplicity `intMult [v] F G = length_K (O ⧸ (f, g))` of `Mult.lean`
(`O = K[X_j : j ≠ i]_{𝔪_q}`, `q = affPt v i`), for all forms `F`, `G` (no coprimality needed).

Proof.  For `v i ≠ 0` we build a local homomorphism `φ : O → S_𝔭`, `x_j ↦ X_j / X_i`, and show
1. `φ (f) = X_i^{-m} F`, `φ (g) = X_i^{-n} G`, so `(f, g) S_𝔭 = (F, G) S_𝔭`;
2. `𝔪_O S_𝔭 = 𝔪_{S_𝔭}` (homogeneous components of an element of `𝔭`);
3. `φ` is flat: `S_𝔭` is a localisation of `A[T]` (`A = K[X_j : j ≠ i]`, `T ↦ X_i`), and `A[T]` is
   free over `A`; then localise at `𝔪`;
4. Mathlib's `IsLocalRing.length_baseChange` gives `ℓ_{S_𝔭}(S_𝔭 ⧸ J S_𝔭) = ℓ_O(O ⧸ J)`, and
   `ℓ_O = ℓ_K` on `O`-modules because the residue field of `O` is `K`.
The residue map `S_𝔭 → K(t)` (extending `H ↦ H(t v)`) is used to recognise units of `S_𝔭`.
-/

open MvPolynomial

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-! ## The residue map `S_𝔭 → K(t)` -/

/-- The field `K(t)`. -/
abbrev KtField (K : Type*) [Field K] := FractionRing (Polynomial K)

/-- `H ↦ H(t v) ∈ K[t] ⊂ K(t)`; its kernel is `pointIdeal v`. -/
noncomputable def tvMap (v : Fin 3 → K) : S →+* KtField K :=
  (algebraMap (Polynomial K) (KtField K)).comp
    (aeval (fun i => Polynomial.C (v i) * Polynomial.X) : S →ₐ[K] Polynomial K).toRingHom

theorem tvMap_eq_zero_iff (v : Fin 3 → K) (p : S) : tvMap v p = 0 ↔ p ∈ pointIdeal v := by
  rw [pointIdeal, RingHom.mem_ker, tvMap, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff]
  rfl

theorem isUnit_tvMap (v : Fin 3 → K) (y : (pointIdeal v).primeCompl) : IsUnit (tvMap v y) := by
  rw [isUnit_iff_ne_zero, Ne, tvMap_eq_zero_iff]; exact y.2

/-- The residue map `S_𝔭 → K(t)`. -/
noncomputable def ptRes (v : Fin 3 → K) : LocalAt v →+* KtField K :=
  IsLocalization.lift (M := (pointIdeal v).primeCompl) (isUnit_tvMap v)

theorem ptRes_algebraMap (v : Fin 3 → K) (p : S) :
    ptRes v (algebraMap S (LocalAt v) p) = tvMap v p :=
  IsLocalization.lift_eq _ _

theorem ptRes_eq_zero_of_mem (v : Fin 3 → K) {x : LocalAt v}
    (hx : x ∈ IsLocalRing.maximalIdeal (LocalAt v)) : ptRes v x = 0 := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hx
  have : Ideal.map (algebraMap S (LocalAt v)) (pointIdeal v) ≤ RingHom.ker (ptRes v) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, ptRes_algebraMap, tvMap_eq_zero_iff]; exact ha
  exact this hx

theorem isUnit_of_ptRes_ne_zero (v : Fin 3 → K) {x : LocalAt v} (hx : ptRes v x ≠ 0) :
    IsUnit x := by
  by_contra hu
  exact hx (ptRes_eq_zero_of_mem v ((IsLocalRing.mem_maximalIdeal x).mpr hu))

theorem tvMap_X (v : Fin 3 → K) (j : Fin 3) :
    tvMap v (X j) = algebraMap (Polynomial K) (KtField K) (Polynomial.C (v j) * Polynomial.X) := by
  simp [tvMap]

/-! ## The comparison homomorphism `O = K[x_j]_{𝔪_q} → S_𝔭`, `x_j ↦ X_j / X_i` -/

section Phi

variable (v : Fin 3 → K) {i : Fin 3} (hi : v i ≠ 0)

include hi in
theorem X_notMem_pointIdeal : X i ∉ pointIdeal v := by
  rw [mem_pointIdeal_iff_of_isHomogeneous v (isHomogeneous_X K i), eval_X]; exact hi

include hi in
theorem isUnit_algebraMap_X : IsUnit (algebraMap S (LocalAt v) (X i)) :=
  IsLocalization.map_units (LocalAt v)
    (⟨X i, X_notMem_pointIdeal v hi⟩ : (pointIdeal v).primeCompl)

/-- `1 / X_i` in `S_𝔭`. -/
noncomputable def wP : LocalAt v := ↑(isUnit_algebraMap_X v hi).unit⁻¹

theorem wP_mul : wP v hi * algebraMap S (LocalAt v) (X i) = 1 := by simp [wP]

/-- `A = K[x_j : j ≠ i] → S_𝔭`, `x_j ↦ X_j / X_i`. -/
noncomputable def phiP0 : MvPolynomial (Aff i) K →ₐ[K] LocalAt v :=
  aeval fun j => wP v hi * algebraMap S (LocalAt v) (X j.1)

theorem phiP0_dehom :
    (phiP0 v hi).comp (dehom i) = aeval fun j => wP v hi * algebraMap S (LocalAt v) (X j) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, dehom, aeval_X, dehomVar]
  split_ifs with h
  · subst h; simp [wP_mul]
  · simp [phiP0]

theorem algebraMap_eq_aeval :
    (IsScalarTower.toAlgHom K S (LocalAt v)) =
      aeval fun j => algebraMap S (LocalAt v) (X j) := by
  apply MvPolynomial.algHom_ext; intro j; simp

theorem phiP0_dehom_homog {F : S} {m : ℕ} (hF : F.IsHomogeneous m) :
    phiP0 v hi (dehom i F) = wP v hi ^ m * algebraMap S (LocalAt v) F := by
  rw [← AlgHom.comp_apply, phiP0_dehom, aeval_mul_of_isHomogeneous hF]
  congr 1
  have := congrArg (fun φ => φ F) (algebraMap_eq_aeval (K := K) v)
  simpa using this.symm

theorem ptRes_algebraMap_C (a : K) :
    ptRes v (algebraMap S (LocalAt v) (C a)) =
      algebraMap (Polynomial K) (KtField K) (Polynomial.C a) := by
  rw [ptRes_algebraMap]; simp [tvMap]

theorem ptRes_comp_phiP0 :
    (ptRes v).comp (phiP0 v hi).toRingHom =
      ((algebraMap (Polynomial K) (KtField K)).comp Polynomial.C).comp
        (eval (affPt v i)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, eval_C]
    rw [show (C a : MvPolynomial (Aff i) K) = algebraMap K _ a from rfl, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K S (LocalAt v), ptRes_algebraMap]
    simp [tvMap]
  · intro j
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, phiP0, aeval_X, eval_X, map_mul, ptRes_algebraMap, tvMap_X]
    have h := congrArg (ptRes v) (wP_mul v hi)
    rw [map_mul, map_one, ptRes_algebraMap, tvMap_X] at h
    have hpoly : Polynomial.C (v i) * Polynomial.X * Polynomial.C (affPt v i j) =
        (Polynomial.C (v j.1) * Polynomial.X : Polynomial K) := by
      rw [affPt, mul_right_comm, ← Polynomial.C_mul, mul_div_cancel₀ _ hi]
    rw [← map_mul, ← hpoly, map_mul, ← mul_assoc, h, one_mul]

theorem isUnit_phiP0 (y : (ptIdeal i (affPt v i)).primeCompl) : IsUnit (phiP0 v hi y) := by
  apply isUnit_of_ptRes_ne_zero
  have := congrArg (fun φ => φ (y : MvPolynomial (Aff i) K)) (ptRes_comp_phiP0 v hi)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [this, Ne, IsFractionRing.to_map_eq_zero_iff, Polynomial.C_eq_zero]
  have := y.2
  simpa [Ideal.primeCompl, ptIdeal, RingHom.mem_ker] using this

end Phi

section PhiLoc

variable (v : Fin 3 → K) {i : Fin 3} (hi : v i ≠ 0)

/-- The comparison homomorphism `O = K[x_j : j ≠ i]_{𝔪_q} → S_𝔭` (`q = affPt v i`). -/
noncomputable def phiP : Loc i (affPt v i) →ₐ[K] LocalAt v :=
  IsLocalization.liftAlgHom (M := (ptIdeal i (affPt v i)).primeCompl) (isUnit_phiP0 v hi)

theorem phiP_algebraMap (a : MvPolynomial (Aff i) K) :
    phiP v hi (algebraMap _ _ a) = phiP0 v hi a := by
  simp [phiP, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

theorem phiP_locMap {F : S} {m : ℕ} (hF : F.IsHomogeneous m) :
    phiP v hi (locMap i (affPt v i) F) = wP v hi ^ m * algebraMap S (LocalAt v) F := by
  rw [locMap, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', phiP_algebraMap,
    phiP0_dehom_homog v hi hF]

/-- `ptRes ∘ φ` factors through the residue field `K` of `O`. -/
theorem ptRes_phiP (x : Loc i (affPt v i)) :
    ptRes v (phiP v hi x) =
      algebraMap (Polynomial K) (KtField K) (Polynomial.C (residue i (affPt v i) x)) := by
  have : (ptRes v).comp (phiP v hi).toRingHom =
      ((algebraMap (Polynomial K) (KtField K)).comp Polynomial.C).comp
        (residue i (affPt v i)).toRingHom := by
    apply IsLocalization.ringHom_ext (ptIdeal i (affPt v i)).primeCompl
    apply MvPolynomial.ringHom_ext
    · intro a
      have h := congrArg (fun φ => φ (C a)) (ptRes_comp_phiP0 v hi)
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at h ⊢
      rw [phiP_algebraMap, h, residue_algebraMap]
    · intro j
      have h := congrArg (fun φ => φ (X j)) (ptRes_comp_phiP0 v hi)
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at h ⊢
      rw [phiP_algebraMap, h, residue_algebraMap]
  exact congrArg (fun φ => φ x) this

instance isLocalHom_phiP : IsLocalHom (phiP v hi).toRingHom := by
  refine ⟨fun x hx => ?_⟩
  rw [isUnit_iff_residue_ne_zero]
  intro h0
  have h1 := ptRes_phiP v hi x
  rw [h0, Polynomial.C_0, map_zero] at h1
  have h2 := hx.map (ptRes v)
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h1] at h2
  exact not_isUnit_zero h2

end PhiLoc

/-! ## The maximal ideal of `O` generates the maximal ideal of `S_𝔭` -/

theorem eval_homogeneousComponent_of_mem_pointIdeal (v : Fin 3 → K) {p : S}
    (hp : p ∈ pointIdeal v) (e : ℕ) : eval v (homogeneousComponent e p) = 0 := by
  rw [pointIdeal, RingHom.mem_ker] at hp
  rw [← sum_homogeneousComponent p, map_sum] at hp
  have hc := congrArg (fun r => Polynomial.coeff r e) hp
  simp only [aeval_tv_of_isHomogeneous v (homogeneousComponent_isHomogeneous _ p),
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single e] at hc
  · simpa using hc
  · intro b _ hb; simp [Ne.symm hb]
  · intro he
    simp only [Finset.mem_range, not_lt] at he
    simp [homogeneousComponent_eq_zero _ _ (by omega : p.totalDegree < e)]

section MaxIdeal

variable (v : Fin 3 → K) {i : Fin 3} (hi : v i ≠ 0)

include hi in
theorem algebraMap_homog_eq {F : S} {m : ℕ} (hF : F.IsHomogeneous m) :
    algebraMap S (LocalAt v) F =
      algebraMap S (LocalAt v) (X i) ^ m * phiP v hi (locMap i (affPt v i) F) := by
  rw [phiP_locMap v hi hF, ← mul_assoc, ← mul_pow, mul_comm _ (wP v hi), wP_mul, one_pow,
    one_mul]

theorem map_maximalIdeal_phiP :
    (IsLocalRing.maximalIdeal (Loc i (affPt v i))).map (phiP v hi).toRingHom =
      IsLocalRing.maximalIdeal (LocalAt v) := by
  apply le_antisymm (IsLocalRing.map_maximalIdeal_le _)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro p hp
  rw [Ideal.mem_comap, ← sum_homogeneousComponent p, map_sum]
  refine Ideal.sum_mem _ fun e _ => ?_
  have hH := homogeneousComponent_isHomogeneous e p
  rw [algebraMap_homog_eq v hi hH]
  refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
  exact locMap_eval_eq_zero_mem_max v i hi hH
    (eval_homogeneousComponent_of_mem_pointIdeal v hp e)

/-- `(f, g) S_𝔭 = (F, G) S_𝔭`. -/
theorem map_span_phiP {F G : S} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    (Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G}).map (phiP v hi).toRingHom =
      localIdeal F G v := by
  have hw : IsUnit (wP v hi) := IsUnit.of_mul_eq_one _ (wP_mul v hi)
  rw [Ideal.map_span, Set.image_pair, localIdeal, Ideal.map_span, Set.image_pair]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [phiP_locMap v hi hF, phiP_locMap v hi hG]
  exact span_pair_unit_mul (hw.pow m) (hw.pow n) _ _

end MaxIdeal

/-! ## `S_𝔭` is a localisation of `A[T]` (`A = K[x_j : j ≠ i]`, `T ↦ X_i`) -/

section Flat

variable (v : Fin 3 → K) {i : Fin 3} (hi : v i ≠ 0)

/-- `θ : A[T] → S_𝔭`, `x_j ↦ X_j / X_i`, `T ↦ X_i`. -/
noncomputable def thetaP : Polynomial (MvPolynomial (Aff i) K) →+* LocalAt v :=
  Polynomial.eval₂RingHom (phiP0 v hi).toRingHom (algebraMap S (LocalAt v) (X i))

/-- `σ : S → A[T]`, `X_i ↦ T`, `X_j ↦ x_j T`. -/
noncomputable def sigmaP (i : Fin 3) : S →ₐ[K] Polynomial (MvPolynomial (Aff i) K) :=
  aeval fun j => if h : j = i then Polynomial.X else Polynomial.C (X ⟨j, h⟩) * Polynomial.X

theorem thetaP_sigmaP (p : S) : thetaP v hi (sigmaP i p) = algebraMap S (LocalAt v) p := by
  have : (thetaP v hi).comp (sigmaP i).toRingHom = algebraMap S (LocalAt v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      rw [show (C a : S) = algebraMap K S a from rfl, AlgHom.commutes,
        Polynomial.algebraMap_apply, thetaP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    · intro j
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, sigmaP, aeval_X, thetaP, Polynomial.coe_eval₂RingHom]
      split_ifs with h
      · subst h; simp
      · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
          AlgHom.coe_toRingHom, phiP0, aeval_X]
        rw [mul_assoc, mul_comm (algebraMap S (LocalAt v) (X j)), ← mul_assoc, wP_mul, one_mul]
  exact congrArg (fun φ => φ p) this

/-- Every element of `A[T]` becomes a polynomial in the image of `σ` after multiplying by `T^N`. -/
theorem exists_X_pow_mul_eq_sigmaP (b : Polynomial (MvPolynomial (Aff i) K)) :
    ∃ (N : ℕ) (p : S), Polynomial.X ^ N * b = sigmaP i p := by
  have hadd : ∀ b b' : Polynomial (MvPolynomial (Aff i) K),
      (∃ (N : ℕ) (p : S), Polynomial.X ^ N * b = sigmaP i p) →
      (∃ (N : ℕ) (p : S), Polynomial.X ^ N * b' = sigmaP i p) →
      ∃ (N : ℕ) (p : S), Polynomial.X ^ N * (b + b') = sigmaP i p := by
    rintro b b' ⟨N, p, hp⟩ ⟨M, p', hp'⟩
    refine ⟨N + M, X i ^ M * p + X i ^ N * p', ?_⟩
    have hXi : sigmaP i (X i : S) = Polynomial.X := by simp [sigmaP]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hXi, ← hp, ← hp', pow_add]
    ring
  have hmul : ∀ b b' : Polynomial (MvPolynomial (Aff i) K),
      (∃ (N : ℕ) (p : S), Polynomial.X ^ N * b = sigmaP i p) →
      (∃ (N : ℕ) (p : S), Polynomial.X ^ N * b' = sigmaP i p) →
      ∃ (N : ℕ) (p : S), Polynomial.X ^ N * (b * b') = sigmaP i p := by
    rintro b b' ⟨N, p, hp⟩ ⟨M, p', hp'⟩
    refine ⟨N + M, p * p', ?_⟩
    rw [map_mul, ← hp, ← hp', pow_add]
    ring
  have hC : ∀ a : MvPolynomial (Aff i) K,
      ∃ (N : ℕ) (p : S), Polynomial.X ^ N * Polynomial.C a = sigmaP i p := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => exact ⟨0, C c, by simp [sigmaP]⟩
    | add a a' ha ha' => rw [Polynomial.C_add]; exact hadd _ _ ha ha'
    | mul_X a j ha =>
      rw [Polynomial.C_mul]
      refine hmul _ _ ha ⟨1, X j.1, ?_⟩
      rw [sigmaP, aeval_X, dif_neg j.2, pow_one, mul_comm]
  induction b using Polynomial.induction_on with
  | C a => exact hC a
  | add b b' hb hb' => exact hadd _ _ hb hb'
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    exact hmul _ _ h ⟨0, X i, by simp [sigmaP]⟩

theorem thetaP_C (a : MvPolynomial (Aff i) K) : thetaP v hi (Polynomial.C a) = phiP0 v hi a := by
  simp [thetaP]

theorem thetaP_injective : Function.Injective (thetaP v hi) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨N, p, hp⟩ := exists_X_pow_mul_eq_sigmaP b
  have h1 : algebraMap S (LocalAt v) p = 0 := by
    rw [← thetaP_sigmaP v hi, ← hp, map_mul, hb, mul_zero]
  have h2 : p = 0 :=
    IsLocalization.injective (LocalAt v) (pointIdeal v).primeCompl_le_nonZeroDivisors
      (h1.trans (map_zero _).symm)
  rw [h2, map_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)

/-- `S_𝔭` is the localisation of `A[T]` at the preimage of its units. -/
theorem isLocalization_thetaP :
    let := (thetaP v hi).toAlgebra
    IsLocalization (Submonoid.comap (thetaP v hi) (IsUnit.submonoid (LocalAt v))) (LocalAt v) := by
  let := (thetaP v hi).toAlgebra
  rw [isLocalization_iff]
  refine ⟨fun y => y.2, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (pointIdeal v).primeCompl z
    have hs : IsUnit (thetaP v hi (sigmaP i (s : S))) := by
      rw [thetaP_sigmaP]; exact IsLocalization.map_units (LocalAt v) s
    refine ⟨⟨sigmaP i a, ⟨sigmaP i (s : S), hs⟩⟩, ?_⟩
    change z * thetaP v hi (sigmaP i (s : S)) = thetaP v hi (sigmaP i a)
    rw [thetaP_sigmaP, thetaP_sigmaP]; exact hz
  · simp only [OneMemClass.coe_one, one_mul]; exact thetaP_injective v hi hxy

theorem flat_thetaP : (thetaP v hi).Flat := by
  let := (thetaP v hi).toAlgebra
  have := isLocalization_thetaP v hi
  exact IsLocalization.flat (LocalAt v)
    (Submonoid.comap (thetaP v hi) (IsUnit.submonoid (LocalAt v)))

theorem flat_phiP0 : (phiP0 v hi).toRingHom.Flat := by
  have h : (phiP0 v hi).toRingHom = (thetaP v hi).comp Polynomial.C := by
    ext a <;> simp [thetaP_C]
  rw [h]
  refine RingHom.Flat.comp ?_ (flat_thetaP v hi)
  rw [show (Polynomial.C : MvPolynomial (Aff i) K →+* _) = algebraMap _ _ from rfl,
    RingHom.flat_algebraMap_iff]
  infer_instance

/-- **Flatness of the comparison map** `O → S_𝔭`. -/
theorem flat_phiP : (phiP v hi).toRingHom.Flat := by
  let iO : Algebra (Loc i (affPt v i)) (LocalAt v) := (phiP v hi).toRingHom.toAlgebra
  let iA : Algebra (MvPolynomial (Aff i) K) (LocalAt v) := (phiP0 v hi).toRingHom.toAlgebra
  let mO : Module (Loc i (affPt v i)) (LocalAt v) := iO.toModule
  let mA : Module (MvPolynomial (Aff i) K) (LocalAt v) := iA.toModule
  have : IsScalarTower (MvPolynomial (Aff i) K) (Loc i (affPt v i)) (LocalAt v) :=
    IsScalarTower.of_algebraMap_eq fun a => (phiP_algebraMap v hi a).symm
  have hf : Module.Flat (MvPolynomial (Aff i) K) (LocalAt v) := flat_phiP0 v hi
  change Module.Flat (Loc i (affPt v i)) (LocalAt v)
  exact (Module.flat_iff_of_isLocalization (Loc i (affPt v i))
    (ptIdeal i (affPt v i)).primeCompl (LocalAt v)).mpr hf

end Flat

/-! ## Lengths -/

section Length

/-- Over a local `K`-algebra `O` with residue field `K` (`ℓ_K(O ⧸ 𝔪) = 1`), `K`-length and
`O`-length of an `O`-module agree. -/
theorem length_K_eq_length_local {O : Type*} [CommRing O] [IsLocalRing O] [Algebra K O]
    (hres : Module.length K (O ⧸ IsLocalRing.maximalIdeal O) = 1)
    (M : Type*) [AddCommGroup M] [Module O M] [Module K M] [IsScalarTower K O M] :
    Module.length K M = Module.length O M := by
  rw [IsLocalRing.length_restrictScalars K O M]
  have h1 : Module.length (IsLocalRing.ResidueField K) (IsLocalRing.ResidueField O) =
      Module.length K (IsLocalRing.ResidueField O) :=
    (Module.length_eq_of_surjective IsLocalRing.residue_surjective).symm
  rw [h1]
  change _ * Module.length K (O ⧸ IsLocalRing.maximalIdeal O) = _
  rw [hres, mul_one]

end Length

/-! ## The bridge -/

section BridgeChart

variable (v : Fin 3 → K) {i : Fin 3} (hi : v i ≠ 0)

theorem length_quot_maximalIdeal_self {B : Type*} [CommRing B] [IsLocalRing B] :
    Module.length B (B ⧸ IsLocalRing.maximalIdeal B) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_quot_maximal]
  exact ⟨_, IsLocalRing.maximalIdeal.isMaximal B, ⟨LinearEquiv.refl _ _⟩⟩

/-- Flat base change of lengths along `φ : O → S_𝔭`: for every ideal `J` of `O`,
`ℓ_{S_𝔭}(S_𝔭 ⧸ J S_𝔭) = ℓ_K(O ⧸ J)`. -/
theorem length_map_phiP (J : Ideal (Loc i (affPt v i))) :
    Module.length (LocalAt v) (LocalAt v ⧸ J.map (phiP v hi).toRingHom) =
      Module.length K (Loc i (affPt v i) ⧸ J) := by
  let : Algebra (Loc i (affPt v i)) (LocalAt v) := (phiP v hi).toRingHom.toAlgebra
  have : IsLocalHom (algebraMap (Loc i (affPt v i)) (LocalAt v)) := isLocalHom_phiP v hi
  have : Module.Flat (Loc i (affPt v i)) (LocalAt v) := flat_phiP v hi
  have hb := IsLocalRing.length_baseChange (Loc i (affPt v i)) (LocalAt v)
    (Loc i (affPt v i) ⧸ J)
  have hm : (IsLocalRing.maximalIdeal (Loc i (affPt v i))).map
      (algebraMap (Loc i (affPt v i)) (LocalAt v)) = IsLocalRing.maximalIdeal (LocalAt v) :=
    map_maximalIdeal_phiP v hi
  rw [hm, length_quot_maximalIdeal_self, mul_one] at hb
  let e : (LocalAt v ⧸ J.map (algebraMap (Loc i (affPt v i)) (LocalAt v))) ≃ₗ[LocalAt v]
      TensorProduct (Loc i (affPt v i)) (LocalAt v) (Loc i (affPt v i) ⧸ J) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (LocalAt v) J).toLinearEquiv
  have h2 := @LinearEquiv.length_eq (LocalAt v)
    (LocalAt v ⧸ J.map (algebraMap (Loc i (affPt v i)) (LocalAt v))) _ _ _
    (TensorProduct (Loc i (affPt v i)) (LocalAt v) (Loc i (affPt v i) ⧸ J)) _ _ e
  change Module.length (LocalAt v) (LocalAt v ⧸ J.map (algebraMap _ (LocalAt v))) = _
  rw [h2, hb]
  exact (length_K_eq_length_local (length_quot_maximalIdeal i (affPt v i)) _).symm

include hi in
/-- **Bridge, chart form.** For forms `F`, `G` and any chart `i` with `v i ≠ 0`,
`intersectionMult F G v = intMultAt v i F G`.  No coprimality, any field. -/
theorem intersectionMult_eq_intMultAt {F G : S} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) : intersectionMult F G v = intMultAt v i F G := by
  rw [intersectionMult, ← map_span_phiP v hi hF hG, length_map_phiP v hi]
  rfl

end BridgeChart

/-! ## Main theorem and companions -/

section Main

/-- **Bridge (sharp form).** For forms `F`, `G` and `v ≠ 0`,
`intersectionMult F G v = intMult [v] F G`.  Any field; no nonvanishing or coprimality needed
(both sides are `⊤` when `F`, `G` share a component through `[v]`). -/
theorem intersectionMult_eq_intMult_of_homog (v : Fin 3 → K) (hv : v ≠ 0) {F G : S} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intersectionMult F G v = intMult (Projectivization.mk K v hv) F G := by
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
  rw [intersectionMult_eq_intMultAt v hi hF hG,
    intMult_chart_independent _ hF hG v hv rfl i hi]

/-- **Bridge (the statement of `BRIEF_DEFS_BRIDGE.md`).**  `intersectionMult` is Fulton's
`I(P; F, G)` as formalised by `intMult`.  The hypotheses `F ≠ 0`, `G ≠ 0`, `IsRelPrime F G` are
carried but not used (see `intersectionMult_eq_intMult_of_homog`). -/
theorem intersectionMult_eq_intMult (v : Fin 3 → K) (hv : v ≠ 0) (F G : S) (m n : ℕ)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (_hF0 : F ≠ 0) (_hG0 : G ≠ 0)
    (_hFG : IsRelPrime F G) :
    (intersectionMult F G v : ℕ∞) = intMult (Projectivization.mk K v hv) F G :=
  intersectionMult_eq_intMult_of_homog v hv hF hG

/-- Transversality: `I(P;F,G) = 1` in the `Defs` sense iff in the `Mult` sense. -/
theorem intersectionMult_eq_one_iff_intMult_eq_one (v : Fin 3 → K) (hv : v ≠ 0) {F G : S}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intersectionMult F G v = 1 ↔ intMult (Projectivization.mk K v hv) F G = 1 := by
  rw [intersectionMult_eq_intMult_of_homog v hv hF hG]

/-- `intersectionMult` only depends on the projective point. -/
theorem intersectionMult_rep (P : Projectivization K (Fin 3 → K)) {F G : S} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intersectionMult F G P.rep = intMult P F G := by
  rw [intersectionMult_eq_intMult_of_homog P.rep P.rep_nonzero hF hG, Projectivization.mk_rep]

/-- `intersectionMult` is finite for coprime nonzero forms. -/
theorem intersectionMult_ne_top (v : Fin 3 → K) (hv : v ≠ 0) {F G : S} {m n : ℕ}
    (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hFG : IsRelPrime F G) : intersectionMult F G v ≠ ⊤ := by
  rw [intersectionMult_eq_intMult_of_homog v hv hF hG]
  exact intMult_ne_top hF0 hG0 hF hG hFG _

variable [IsAlgClosed K]

/-- **Bézout for `intersectionMult`** (transported from `bezout_plane`): over an algebraically
closed field, `Σ_{P ∈ V(F) ∩ V(G)} I(P; F, G) = m n`, with `I` the `Defs` multiplicity. -/
theorem sum_intersectionMult_eq_mul {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) :
    ∑ P ∈ (isectSet_finite hF0 hG0 hF hG hFG).toFinset, (intersectionMult F G P.rep).toNat =
      m * n := by
  rw [← bezout_plane hF0 hG0 hF hG hFG]
  exact Finset.sum_congr rfl fun P _ => by rw [intersectionMult_rep P hF hG]

/-- Under `MeetInDistinctPoints` every `P i` has `intersectionMult F G (P i) = 1`: the hypothesis
says what the classical statement says. -/
theorem intersectionMult_eq_one_of_meetInDistinctPoints {F G : S} {m n : ℕ} (hF0 : F ≠ 0)
    (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n)) :
    intersectionMult F G (P j) = 1 := by
  rw [intersectionMult_eq_one_iff_intMult_eq_one (P j) (hP.1.1 j) hF hG]
  exact (meetInDistinct_spec hF0 hG0 hF hG hFG hP).1 _
    ⟨(onCurve_mk_iff hF _ _).mpr (hP.2 j).1, (onCurve_mk_iff hG _ _).mpr (hP.2 j).2⟩

end Main

end PaperM
