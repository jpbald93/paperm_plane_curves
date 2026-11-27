import Mathlib

/-!
# Paper M, job M1 — local intersection multiplicity at a rational point of ℙ²

`S = K[X₀,X₁,X₂]`.  For a chart index `i` and an affine point `q : {j // j ≠ i} → K` we put
`A i = K[X_j : j ≠ i]`, `𝔪_q = ker (eval q)`, `O = A_{𝔪_q}` and
`chartMult i q F G = length_K (O ⧸ (f, g))` where `f, g` are the images of the dehomogenisations
(`X_i ↦ 1`) of `F, G`.
-/

open MvPolynomial

namespace PaperM

variable {K : Type*} [Field K]

/-! ## Homogeneous polynomials and scaling -/

theorem aeval_mul_of_isHomogeneous {σ B : Type*} [CommRing B] [Algebra K B]
    {F : MvPolynomial σ K} {m : ℕ} (hF : F.IsHomogeneous m) (c : B) (y : σ → B) :
    aeval (fun j => c * y j) F = c ^ m * aeval y F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hm := hF.degree_eq_sum_deg_support hd
  simp only [mul_pow, Finsupp.prod_mul]
  have : (d.prod fun _ e => c ^ e) = c ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hm]
  rw [this]
  ring

/-! ## Charts -/

/-- The affine coordinates of the chart `X_i ≠ 0`. -/
abbrev Aff (i : Fin 3) := {j : Fin 3 // j ≠ i}

/-- Value of the variable `X_j` under dehomogenisation at `X_i = 1`. -/
noncomputable def dehomVar (i j : Fin 3) : MvPolynomial (Aff i) K :=
  if h : j = i then 1 else X ⟨j, h⟩

/-- Dehomogenisation `X_i ↦ 1`. -/
noncomputable def dehom (i : Fin 3) : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Aff i) K :=
  aeval (dehomVar i)

/-- The affine coordinates `q j = v j / v i` of `v` in the chart `i`. -/
noncomputable def affPt (v : Fin 3 → K) (i : Fin 3) : Aff i → K := fun j => v j.1 / v i

/-- The maximal ideal `𝔪_q = ker (eval q)` of the point `q`. -/
noncomputable def ptIdeal (i : Fin 3) (q : Aff i → K) : Ideal (MvPolynomial (Aff i) K) :=
  RingHom.ker (eval q)

instance (i : Fin 3) (q : Aff i → K) : (ptIdeal i q).IsPrime := RingHom.ker_isPrime _

/-- The local ring `K[X_j : j ≠ i]_{𝔪_q}`. -/
abbrev Loc (i : Fin 3) (q : Aff i → K) := Localization.AtPrime (ptIdeal i q)

/-- `S → A i → A_{𝔪_q}` : dehomogenise, then localise. -/
noncomputable def locMap (i : Fin 3) (q : Aff i → K) : MvPolynomial (Fin 3) K →ₐ[K] Loc i q :=
  (IsScalarTower.toAlgHom K (MvPolynomial (Aff i) K) (Loc i q)).comp (dehom i)

/-- Intersection multiplicity computed in the chart `i` at the affine point `q`. -/
noncomputable def chartMult (i : Fin 3) (q : Aff i → K) (F G : MvPolynomial (Fin 3) K) : ℕ∞ :=
  Module.length K (Loc i q ⧸ Ideal.span {locMap i q F, locMap i q G})

/-- Intersection multiplicity at the point with representative `v`, computed in chart `i`. -/
noncomputable def intMultAt (v : Fin 3 → K) (i : Fin 3) (F G : MvPolynomial (Fin 3) K) : ℕ∞ :=
  chartMult i (affPt v i) F G

/-! ## Residue map -/

/-- The residue map `A_{𝔪_q} → K`. -/
noncomputable def residue (i : Fin 3) (q : Aff i → K) : Loc i q →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (ptIdeal i q).primeCompl) (f := aeval q)
    (fun y => isUnit_iff_ne_zero.mpr y.2)

theorem residue_algebraMap (i : Fin 3) (q : Aff i → K) (a : MvPolynomial (Aff i) K) :
    residue i q (algebraMap _ _ a) = eval q a := by
  simp [residue, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, coe_aeval_eq_eval]

theorem residue_eq_zero_of_mem_maximalIdeal (i : Fin 3) (q : Aff i → K) {x : Loc i q}
    (hx : x ∈ IsLocalRing.maximalIdeal (Loc i q)) : residue i q x = 0 := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hx
  have : Ideal.map (algebraMap _ (Loc i q)) (ptIdeal i q) ≤ RingHom.ker (residue i q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    rw [residue_algebraMap]
    exact ha
  exact this hx

theorem isUnit_iff_residue_ne_zero (i : Fin 3) (q : Aff i → K) (x : Loc i q) :
    IsUnit x ↔ residue i q x ≠ 0 := by
  constructor
  · intro hx
    exact (hx.map (residue i q)).ne_zero
  · intro hx
    by_contra hu
    exact hx (residue_eq_zero_of_mem_maximalIdeal i q
      ((IsLocalRing.mem_maximalIdeal x).mpr hu))

theorem eval_affPt_dehom (v : Fin 3 → K) (i : Fin 3) (hi : v i ≠ 0) {F : MvPolynomial (Fin 3) K}
    {m : ℕ} (hF : F.IsHomogeneous m) :
    eval (affPt v i) (dehom i F) = (v i)⁻¹ ^ m * eval v F := by
  have h1 : (eval (affPt v i)).comp (dehom i).toRingHom = (eval fun j => (v i)⁻¹ * v j) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [dehom]
    · intro j
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, dehom, aeval_X, eval_X, dehomVar]
      split_ifs with h
      · subst h; simp [hi]
      · simp [affPt, div_eq_inv_mul]
  have h2 := congrArg (fun φ => φ F) h1
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at h2
  rw [h2]
  have := aeval_mul_of_isHomogeneous hF (v i)⁻¹ v
  simpa [coe_aeval_eq_eval] using this

theorem residue_locMap (v : Fin 3 → K) (i : Fin 3) (hi : v i ≠ 0) {F : MvPolynomial (Fin 3) K}
    {m : ℕ} (hF : F.IsHomogeneous m) :
    residue i (affPt v i) (locMap i (affPt v i) F) = (v i)⁻¹ ^ m * eval v F := by
  rw [locMap, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', residue_algebraMap,
    eval_affPt_dehom v i hi hF]

theorem isUnit_locMap_iff (v : Fin 3 → K) (i : Fin 3) (hi : v i ≠ 0) {F : MvPolynomial (Fin 3) K}
    {m : ℕ} (hF : F.IsHomogeneous m) :
    IsUnit (locMap i (affPt v i) F) ↔ eval v F ≠ 0 := by
  rw [isUnit_iff_residue_ne_zero, residue_locMap v i hi hF]
  simp [hi]

theorem locMap_X_self (i : Fin 3) (q : Aff i → K) : locMap i q (X i) = 1 := by
  simp [locMap, dehom, dehomVar]

theorem locMap_X_ne (i : Fin 3) (q : Aff i → K) (j : Fin 3) (h : j ≠ i) :
    locMap i q (X j) = algebraMap _ _ (X ⟨j, h⟩ : MvPolynomial (Aff i) K) := by
  simp [locMap, dehom, dehomVar, h]


theorem locMap_eq_aeval (k : Fin 3) (q : Aff k → K) :
    locMap k q = aeval (fun j => locMap k q (X j)) := aeval_unique _

theorem locMap_homog_smul (k : Fin 3) (q : Aff k → K) (c : Loc k q) {F : MvPolynomial (Fin 3) K}
    {m : ℕ} (hF : F.IsHomogeneous m) :
    aeval (fun j => c * locMap k q (X j)) F = c ^ m * locMap k q F := by
  rw [aeval_mul_of_isHomogeneous hF, ← locMap_eq_aeval]

/-! ## Change of chart -/

section ChartChange

variable (v : Fin 3 → K) {i k : Fin 3}

/-- `X_i` is a unit in the local ring of the chart `k` at the point `v`. -/
theorem isUnit_w (hi : v i ≠ 0) (hk : v k ≠ 0) : IsUnit (locMap k (affPt v k) (X i)) := by
  rw [isUnit_locMap_iff v k hk (isHomogeneous_X K i)]
  simpa using hi

/-- The image of `X_i` in the chart `k`. -/
noncomputable def wInv (hi : v i ≠ 0) (hk : v k ≠ 0) : Loc k (affPt v k) := ↑(isUnit_w v hi hk).unit⁻¹

theorem wInv_mul (hi : v i ≠ 0) (hk : v k ≠ 0) : wInv v hi hk * locMap k (affPt v k) (X i) = 1 := by
  simp [wInv]

/-- `A_i → (A_k)_{𝔪}` : `X_j ↦ X_j / X_i`. -/
noncomputable def chg0 (hi : v i ≠ 0) (hk : v k ≠ 0) : MvPolynomial (Aff i) K →ₐ[K] Loc k (affPt v k) :=
  aeval fun j => wInv v hi hk * locMap k (affPt v k) (X j.1)

theorem chg0_dehom (hi : v i ≠ 0) (hk : v k ≠ 0) :
    (chg0 v hi hk).comp (dehom i) = aeval fun j => wInv v hi hk * locMap k (affPt v k) (X j) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, dehom, aeval_X, dehomVar]
  split_ifs with h
  · subst h; simp [wInv_mul]
  · simp [chg0]

theorem residue_wInv (hi : v i ≠ 0) (hk : v k ≠ 0) :
    residue k (affPt v k) (wInv v hi hk) = v k / v i := by
  have h := congrArg (residue k (affPt v k)) (wInv_mul v hi hk)
  rw [map_mul, map_one, residue_locMap v k hk (isHomogeneous_X K i)] at h
  simp only [pow_one, eval_X] at h
  field_simp at h ⊢
  linear_combination h

theorem residue_comp_chg0 (hi : v i ≠ 0) (hk : v k ≠ 0) :
    (residue k (affPt v k)).comp (chg0 v hi hk) = aeval (affPt v i) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, chg0, aeval_X, map_mul, residue_wInv,
    residue_locMap v k hk (isHomogeneous_X K j.1), pow_one, eval_X, affPt]
  field_simp

theorem isUnit_chg0 (hi : v i ≠ 0) (hk : v k ≠ 0) (y : (ptIdeal i (affPt v i)).primeCompl) : IsUnit (chg0 v hi hk y) := by
  rw [isUnit_iff_residue_ne_zero, ← AlgHom.comp_apply, residue_comp_chg0]
  have := y.2
  simp only [Ideal.primeCompl, ptIdeal, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
    SetLike.mem_coe, RingHom.mem_ker] at this
  simpa [coe_aeval_eq_eval] using this

/-- The change-of-chart homomorphism `(A_i)_{𝔪} → (A_k)_{𝔪}`. -/
noncomputable def chg (hi : v i ≠ 0) (hk : v k ≠ 0) : Loc i (affPt v i) →ₐ[K] Loc k (affPt v k) :=
  IsLocalization.liftAlgHom (M := (ptIdeal i (affPt v i)).primeCompl) (isUnit_chg0 v hi hk)

theorem chg_algebraMap (hi : v i ≠ 0) (hk : v k ≠ 0) (a : MvPolynomial (Aff i) K) :
    chg v hi hk (algebraMap _ _ a) = chg0 v hi hk a := by
  simp [chg, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

theorem chg_locMap (hi : v i ≠ 0) (hk : v k ≠ 0) {F : MvPolynomial (Fin 3) K} {m : ℕ} (hF : F.IsHomogeneous m) :
    chg v hi hk (locMap i (affPt v i) F) = wInv v hi hk ^ m * locMap k (affPt v k) F := by
  rw [locMap, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', chg_algebraMap,
    ← AlgHom.comp_apply, chg0_dehom, locMap_homog_smul k _ _ hF]

theorem chg_locMap_mul (hi : v i ≠ 0) (hk : v k ≠ 0) {F : MvPolynomial (Fin 3) K} {m : ℕ} (hF : F.IsHomogeneous m) :
    locMap k (affPt v k) (X i) ^ m * chg v hi hk (locMap i (affPt v i) F) =
      locMap k (affPt v k) F := by
  rw [chg_locMap v hi hk hF, ← mul_assoc, ← mul_pow, mul_comm _ (wInv v hi hk), wInv_mul,
    one_pow, one_mul]

theorem chg_comp_chg (hi : v i ≠ 0) (hk : v k ≠ 0) :
    (chg v hk hi).comp (chg v hi hk) = AlgHom.id K _ := by
  apply IsLocalization.algHom_ext (ptIdeal i (affPt v i)).primeCompl
  apply MvPolynomial.algHom_ext
  rintro ⟨j, hj⟩
  have key : chg v hk hi (chg v hi hk (locMap i (affPt v i) (X j))) = locMap i (affPt v i) (X j) := by
    have h1 := chg_locMap_mul v hi hk (isHomogeneous_X K j)
    have h2 := chg_locMap_mul v hk hi (isHomogeneous_X K j)
    have h3 := chg_locMap_mul v hk hi (isHomogeneous_X K i)
    rw [pow_one] at h1 h2 h3
    rw [locMap_X_self] at h3
    have h1' := congrArg (chg v hk hi) h1
    rw [map_mul] at h1'
    calc chg v hk hi (chg v hi hk (locMap i (affPt v i) (X j)))
        = (locMap i (affPt v i) (X k) * chg v hk hi (locMap k (affPt v k) (X i))) *
            chg v hk hi (chg v hi hk (locMap i (affPt v i) (X j))) := by rw [h3, one_mul]
      _ = locMap i (affPt v i) (X k) * chg v hk hi (locMap k (affPt v k) (X j)) := by
            rw [mul_assoc, h1']
      _ = locMap i (affPt v i) (X j) := h2
  rw [locMap_X_ne i _ j hj] at key
  exact key

/-- The change-of-chart isomorphism of local rings. -/
noncomputable def chgEquiv (hi : v i ≠ 0) (hk : v k ≠ 0) : Loc i (affPt v i) ≃ₐ[K] Loc k (affPt v k) :=
  AlgEquiv.ofAlgHom (chg v hi hk) (chg v hk hi) (chg_comp_chg v hk hi) (chg_comp_chg v hi hk)

end ChartChange

theorem span_pair_unit_mul {R : Type*} [CommRing R] {u u' : R} (hu : IsUnit u) (hu' : IsUnit u')
    (a b : R) : Ideal.span {u * a, u' * b} = Ideal.span {a, b} := by
  rw [Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_mul_left_unit hu,
    Ideal.span_singleton_mul_left_unit hu']

/-- **Chart independence** (in terms of a representative `v`). -/
theorem intMultAt_chart_independent (v : Fin 3 → K) {i k : Fin 3} (hi : v i ≠ 0) (hk : v k ≠ 0)
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intMultAt v i F G = intMultAt v k F G := by
  unfold intMultAt chartMult
  have e := Ideal.quotientEquivAlg
    (Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G})
    (Ideal.span {locMap k (affPt v k) F, locMap k (affPt v k) G}) (chgEquiv v hi hk) (by
      rw [Ideal.map_span, Set.image_pair]
      have hw := isUnit_w v hi hk
      show _ = Ideal.span {chg v hi hk (locMap i (affPt v i) F), chg v hi hk (locMap i (affPt v i) G)}
      rw [← span_pair_unit_mul (hw.pow m) (hw.pow n) (chg v hi hk _),
        chg_locMap_mul v hi hk hF, chg_locMap_mul v hi hk hG])
  exact e.toLinearEquiv.length_eq


/-! ## Independence of the representative and the projective definition -/

theorem affPt_smul (v : Fin 3 → K) (i : Fin 3) {c : K} (hc : c ≠ 0) :
    affPt (c • v) i = affPt v i := by
  funext j
  simp only [affPt, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

theorem intMultAt_smul (v : Fin 3 → K) (i : Fin 3) {c : K} (hc : c ≠ 0)
    (F G : MvPolynomial (Fin 3) K) : intMultAt (c • v) i F G = intMultAt v i F G := by
  simp only [intMultAt, affPt_smul v i hc]

theorem exists_ne_zero_coord {v : Fin 3 → K} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

/-- A chart index for a nonzero vector (some `i` with `v i ≠ 0`). -/
noncomputable def chartIdx (P : Projectivization K (Fin 3 → K)) : Fin 3 :=
  (exists_ne_zero_coord P.rep_nonzero).choose

theorem rep_chartIdx_ne_zero (P : Projectivization K (Fin 3 → K)) : P.rep (chartIdx P) ≠ 0 :=
  (exists_ne_zero_coord P.rep_nonzero).choose_spec

/-- **Intersection multiplicity** `I(P; F, G)` at a point `P ∈ ℙ²(K)`:
`length_K (K[X_j : j ≠ i]_{𝔪_q} ⧸ (F(X_i=1), G(X_i=1)))` for the chart `i := chartIdx P`
and `q j = v j / v i`, `v = P.rep`. -/
noncomputable def intMult (P : Projectivization K (Fin 3 → K)) (F G : MvPolynomial (Fin 3) K) : ℕ∞ :=
  intMultAt P.rep (chartIdx P) F G

/-- **Target 1: chart independence.** For homogeneous `F`, `G`, `I(P;F,G)` may be computed in
any chart `i` containing `P`, and with any representative `v` of `P`. -/
theorem intMult_chart_independent (P : Projectivization K (Fin 3 → K))
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (v : Fin 3 → K) (hv : v ≠ 0) (hP : P = Projectivization.mk K v hv) (i : Fin 3) (hi : v i ≠ 0) :
    intMult P F G = intMultAt v i F G := by
  subst hP
  obtain ⟨c', hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [Units.smul_def] at hc
  set c : K := (c' : K)
  have hc0 : c ≠ 0 := c'.ne_zero
  unfold intMult
  have hi' : (Projectivization.mk K v hv).rep i ≠ 0 := by
    rw [← hc]; simpa [hc0] using hi
  rw [intMultAt_chart_independent _ (rep_chartIdx_ne_zero _) hi' hF hG, ← hc,
    intMultAt_smul v i hc0]

/-- Special case: two charts of the canonical representative. -/
theorem intMultAt_rep_chart_independent (P : Projectivization K (Fin 3 → K))
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    {i k : Fin 3} (hi : P.rep i ≠ 0) (hk : P.rep k ≠ 0) :
    intMultAt P.rep i F G = intMultAt P.rep k F G :=
  intMultAt_chart_independent P.rep hi hk hF hG

/-! ## Target 2: support -/

theorem span_pair_eq_top_iff {R : Type*} [CommRing R] [IsLocalRing R] (a b : R) :
    Ideal.span {a, b} = ⊤ ↔ IsUnit a ∨ IsUnit b := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    have hle : Ideal.span {a, b} ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact (IsLocalRing.mem_maximalIdeal _).mpr hab.1
      · exact (IsLocalRing.mem_maximalIdeal _).mpr hab.2
    rw [h] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)
  · rintro (h | h)
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) h
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) h

theorem length_quot_eq_zero_iff {R : Type*} [CommRing R] [Algebra K R] (J : Ideal R) :
    Module.length K (R ⧸ J) = 0 ↔ J = ⊤ := by
  rw [Module.length_eq_zero_iff, ← Ideal.Quotient.subsingleton_iff]

theorem intMultAt_eq_zero_iff (v : Fin 3 → K) (i : Fin 3) (hi : v i ≠ 0)
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intMultAt v i F G = 0 ↔ eval v F ≠ 0 ∨ eval v G ≠ 0 := by
  rw [intMultAt, chartMult, length_quot_eq_zero_iff, span_pair_eq_top_iff,
    isUnit_locMap_iff v i hi hF, isUnit_locMap_iff v i hi hG]

/-- `P ∈ V(F)`, tested on the canonical representative (well defined for homogeneous `F`). -/
def OnCurve (P : Projectivization K (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) : Prop :=
  eval P.rep F = 0

theorem onCurve_mk_iff {F : MvPolynomial (Fin 3) K} {m : ℕ} (hF : F.IsHomogeneous m)
    (v : Fin 3 → K) (hv : v ≠ 0) : OnCurve (Projectivization.mk K v hv) F ↔ eval v F = 0 := by
  obtain ⟨c', hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [Units.smul_def] at hc
  set c : K := (c' : K)
  have hc0 : c ≠ 0 := c'.ne_zero
  have := aeval_mul_of_isHomogeneous hF c v
  rw [OnCurve, ← hc]
  change eval (fun j => c * v j) F = 0 ↔ _
  have h : eval (fun j => c * v j) F = c ^ m * eval v F := by
    simpa [coe_aeval_eq_eval] using this
  rw [h]
  simp [hc0]

/-- **Target 2 (support).** -/
theorem intMult_ne_zero_iff (P : Projectivization K (Fin 3 → K))
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intMult P F G ≠ 0 ↔ OnCurve P F ∧ OnCurve P G := by
  rw [intMult, Ne, intMultAt_eq_zero_iff _ _ (rep_chartIdx_ne_zero P) hF hG, OnCurve, OnCurve]
  tauto

theorem intMult_eq_zero_iff (P : Projectivization K (Fin 3 → K))
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intMult P F G = 0 ↔ ¬ OnCurve P F ∨ ¬ OnCurve P G := by
  have := intMult_ne_zero_iff P hF hG
  tauto

/-! ## Target 5: positivity -/

/-- **Target 5**, without the coprimality hypothesis (which is not needed: if `F`, `G` share a
component through `P` the multiplicity is `⊤ ≥ 1`). -/
theorem one_le_intMult (P : Projectivization K (Fin 3 → K))
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hPF : OnCurve P F) (hPG : OnCurve P G) : 1 ≤ intMult P F G := by
  rw [Order.one_le_iff_ne_zero]
  exact (intMult_ne_zero_iff P hF hG).mpr ⟨hPF, hPG⟩

/-- **Target 5**, in the form of the brief (the coprimality hypothesis is carried but unused). -/
theorem one_le_intMult_of_isRelPrime (P : Projectivization K (Fin 3 → K))
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (_hFG : IsRelPrime F G) (hPF : OnCurve P F) (hPG : OnCurve P G) : 1 ≤ intMult P F G :=
  one_le_intMult P hF hG hPF hPG

/-! ## Target 3: additivity -/

section Additivity

variable {R : Type*} [CommRing R] [Algebra K R]

/-- **Module-level lemma for target 3.** If `b` is a nonzerodivisor modulo `c`, then
`0 → R⧸(a,c) --·b--> R⧸(ab,c) → R⧸(b,c) → 0` is exact, hence lengths add. -/
theorem length_quot_mul_eq_add (a b c : R)
    (hb : ∀ z, b * z ∈ Ideal.span {c} → z ∈ Ideal.span {c}) :
    Module.length K (R ⧸ Ideal.span {a * b, c}) =
      Module.length K (R ⧸ Ideal.span {a, c}) + Module.length K (R ⧸ Ideal.span {b, c}) := by
  have h1 : Ideal.span {a, c} ≤
      Submodule.comap (LinearMap.mulLeft R b) (Ideal.span {a * b, c} : Submodule R R) := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact Ideal.mem_span_pair.mpr ⟨s, b * t, by ring⟩
  have h2 : Ideal.span {a * b, c} ≤ Ideal.span {b, c} := by
    intro x hx
    obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact Ideal.mem_span_pair.mpr ⟨s * a, t, by ring⟩
  let f := (Submodule.mapQ _ _ (LinearMap.mulLeft R b) h1).restrictScalars K
  let g := (Submodule.factor h2).restrictScalars K
  apply Module.length_eq_add_of_exact f g
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [f, LinearMap.restrictScalars_apply, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
      Submodule.Quotient.mk_eq_zero] at hx ⊢
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hx
    have hmem : b * (z - s * a) ∈ Ideal.span {c} :=
      Ideal.mem_span_singleton'.mpr ⟨t, by linear_combination hst⟩
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hb _ hmem)
    exact Ideal.mem_span_pair.mpr ⟨s, w, by linear_combination hw⟩
  · exact Submodule.factor_surjective h2
  · intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hz
      change Submodule.Quotient.mk z = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hz
      refine ⟨Submodule.Quotient.mk s, ?_⟩
      simp only [f, LinearMap.restrictScalars_apply, Submodule.mapQ_apply, LinearMap.mulLeft_apply]
      rw [Submodule.Quotient.eq]
      exact Ideal.mem_span_pair.mpr ⟨0, -t, by linear_combination -hst⟩
    · rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← hx]
      simp only [f, g, LinearMap.restrictScalars_apply, Submodule.mapQ_apply,
        LinearMap.mulLeft_apply]
      change Submodule.Quotient.mk (b * s) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_pair.mpr ⟨s, 0, by ring⟩

end Additivity

/-- **Target 3 (additivity), local form.** In the local ring of any chart, if the images of `G`
and `H` are coprime there, `I(P; F G, H) = I(P; F, H) + I(P; G, H)` (chart form). -/
theorem chartMult_mul_left (i : Fin 3) (q : Aff i → K) (F G H : MvPolynomial (Fin 3) K)
    (hGH : IsRelPrime (locMap i q G) (locMap i q H)) :
    chartMult i q (F * G) H = chartMult i q F H + chartMult i q G H := by
  unfold chartMult
  rw [map_mul]
  apply length_quot_mul_eq_add
  intro z hz
  rw [Ideal.mem_span_singleton] at hz ⊢
  exact hGH.symm.dvd_of_dvd_mul_left hz

/-- **Target 3 (additivity)** at a point `P ∈ ℙ²(K)`, under the hypothesis that `G` and `H` have
no common factor in the local ring at `P` (computed in the chart `chartIdx P`; by chart
independence any chart gives the same multiplicities). -/
theorem intMult_mul_left_of_isRelPrime (P : Projectivization K (Fin 3 → K)) (F G H : MvPolynomial (Fin 3) K)
    (hGH : IsRelPrime (locMap (chartIdx P) (affPt P.rep (chartIdx P)) G)
      (locMap (chartIdx P) (affPt P.rep (chartIdx P)) H)) :
    intMult P (F * G) H = intMult P F H + intMult P G H :=
  chartMult_mul_left _ _ F G H hGH

/-- Special case of additivity where `G(P) ≠ 0` or `H(P) ≠ 0` (local unit ⇒ coprime). -/
theorem intMult_mul_left_of_unit (P : Projectivization K (Fin 3 → K)) (F G H : MvPolynomial (Fin 3) K)
    {n : ℕ} (hH : H.IsHomogeneous n) (hPH : ¬ OnCurve P H) :
    intMult P (F * G) H = intMult P F H + intMult P G H := by
  apply intMult_mul_left_of_isRelPrime
  exact IsUnit.isRelPrime_right ((isUnit_locMap_iff _ _ (rep_chartIdx_ne_zero P) hH).mpr hPH)

/-! ## The maximal ideal of a point -/

theorem sub_C_eval_mem_span {σ : Type*} (q : σ → K) (p : MvPolynomial σ K) :
    p - C (eval q p) ∈ Ideal.span (Set.range fun j => (X j - C (q j) : MvPolynomial σ K)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    have := Ideal.add_mem _ hp hr
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have h1 := Ideal.mul_mem_right (X n) _ hp
    have h2 : C (eval q p) * (X n - C (q n)) ∈
        Ideal.span (Set.range fun j => (X j - C (q j) : MvPolynomial σ K)) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨n, rfl⟩)
    convert Ideal.add_mem _ h1 h2 using 1
    simp only [map_mul, eval_X]; ring

theorem ptIdeal_le_span (i : Fin 3) (q : Aff i → K) :
    ptIdeal i q ≤ Ideal.span (Set.range fun j => (X j - C (q j) : MvPolynomial (Aff i) K)) := by
  intro p hp
  have h := sub_C_eval_mem_span q p
  rw [ptIdeal, RingHom.mem_ker] at hp
  rwa [hp, map_zero, sub_zero] at h

theorem ker_residue (i : Fin 3) (q : Aff i → K) :
    RingHom.ker (residue i q) = IsLocalRing.maximalIdeal (Loc i q) := by
  ext x
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_residue_ne_zero, not_not]

theorem residue_surjective (i : Fin 3) (q : Aff i → K) : Function.Surjective (residue i q) :=
  fun c => ⟨algebraMap K _ c, by simp⟩

theorem length_quot_maximalIdeal (i : Fin 3) (q : Aff i → K) :
    Module.length K (Loc i q ⧸ IsLocalRing.maximalIdeal (Loc i q)) = 1 := by
  rw [← ker_residue]
  rw [(Ideal.quotientKerAlgEquivOfSurjective (residue_surjective i q)).toLinearEquiv.length_eq,
    Module.length_eq_finrank, Module.finrank_self]
  rfl

/-! ## Target 4: lines -/

/-- The linear form `∑ a_j X_j`. -/
noncomputable def linForm (a : Fin 3 → K) : MvPolynomial (Fin 3) K := ∑ j, C (a j) * X j

theorem linForm_isHomogeneous (a : Fin 3 → K) : (linForm a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem eval_linForm (a v : Fin 3 → K) : eval v (linForm a) = a ⬝ᵥ v := by
  simp [linForm, dotProduct]

theorem linForm_add_smul (α β : K) (a b : Fin 3 → K) :
    linForm (α • a + β • b) = C α * linForm a + C β * linForm b := by
  simp only [linForm, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, map_add, map_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- Linear algebra: if `a, b` are independent and both orthogonal to `v ≠ 0` (for the dot
product), every `u` orthogonal to `v` is a combination of `a` and `b`. -/
theorem mem_span_pair_of_orthogonal {v a b u : Fin 3 → K} (hv : v ≠ 0)
    (hab : LinearIndependent K ![a, b]) (ha : a ⬝ᵥ v = 0) (hb : b ⬝ᵥ v = 0) (hu : u ⬝ᵥ v = 0) :
    ∃ α β : K, α • a + β • b = u := by
  by_cases hmem : u ∈ Submodule.span K (Set.range ![a, b])
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc⟩
  · exfalso
    have hli : LinearIndependent K (Fin.snoc ![a, b] u : Fin 3 → Fin 3 → K) :=
      linearIndependent_finSnoc.mpr ⟨hab, hmem⟩
    have htop := hli.span_eq_top_of_card_eq_finrank (by simp)
    let φ : (Fin 3 → K) →ₗ[K] K := (dotProductBilin K K).flip v
    have hφ : ∀ w, φ w = w ⬝ᵥ v := fun w => rfl
    have hrange : Set.range (Fin.snoc ![a, b] u : Fin 3 → Fin 3 → K) ⊆ (LinearMap.ker φ : Set _) := by
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ]
      fin_cases k
      · simpa [Fin.snoc] using ha
      · simpa [Fin.snoc] using hb
      · simpa [Fin.snoc] using hu
    have hker : LinearMap.ker φ = ⊤ := by
      rw [eq_top_iff, ← htop, Submodule.span_le]
      exact hrange
    apply hv
    funext j
    have : φ (Pi.single j 1) = 0 := by
      rw [← LinearMap.mem_ker, hker]; trivial
    rw [hφ, single_dotProduct, one_mul] at this
    simpa using this

theorem linForm_single (j : Fin 3) : linForm (Pi.single j (1 : K)) = X j := by
  simp [linForm, Pi.single_apply]

theorem locMap_eval_eq_zero_mem_max (v : Fin 3 → K) (i : Fin 3) (hi : v i ≠ 0)
    {F : MvPolynomial (Fin 3) K} {m : ℕ} (hF : F.IsHomogeneous m) (hvF : eval v F = 0) :
    locMap i (affPt v i) F ∈ IsLocalRing.maximalIdeal (Loc i (affPt v i)) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_locMap_iff v i hi hF, not_not]
  exact hvF

/-- In the chart `i` at `v`, two independent linear forms through `v` generate the maximal
ideal of the local ring. -/
theorem span_linForm_eq_maximalIdeal (v : Fin 3 → K) (i : Fin 3) (hi : v i ≠ 0)
    {a b : Fin 3 → K} (hab : LinearIndependent K ![a, b]) (ha : a ⬝ᵥ v = 0) (hb : b ⬝ᵥ v = 0) :
    Ideal.span {locMap i (affPt v i) (linForm a), locMap i (affPt v i) (linForm b)} =
      IsLocalRing.maximalIdeal (Loc i (affPt v i)) := by
  have hv : v ≠ 0 := fun h => hi (by simp [h])
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact locMap_eval_eq_zero_mem_max v i hi (linForm_isHomogeneous a)
        (by rw [eval_linForm]; exact ha)
    · exact locMap_eval_eq_zero_mem_max v i hi (linForm_isHomogeneous b)
        (by rw [eval_linForm]; exact hb)
  · rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine le_trans (Ideal.map_mono (ptIdeal_le_span i _)) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
    -- `u = e_j - q_j e_i` is orthogonal to `v`
    set u : Fin 3 → K := (1 : K) • Pi.single j 1 + (-(v j / v i)) • Pi.single i 1 with hu_def
    have hu : u ⬝ᵥ v = 0 := by
      simp only [hu_def, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
      field_simp
      ring
    obtain ⟨α, β, hαβ⟩ := mem_span_pair_of_orthogonal hv hab ha hb hu
    have hlin := congrArg (fun w => locMap i (affPt v i) (linForm w)) hαβ
    simp only [linForm_add_smul, map_add, map_mul, linForm_single, locMap_X_self,
      locMap_X_ne i _ j hj, hu_def] at hlin
    have : (algebraMap (MvPolynomial (Aff i) K) (Loc i (affPt v i)))
        (X ⟨j, hj⟩ - C (affPt v i ⟨j, hj⟩)) =
        locMap i (affPt v i) (C α) * locMap i (affPt v i) (linForm a) +
          locMap i (affPt v i) (C β) * locMap i (affPt v i) (linForm b) := by
      rw [hlin]
      simp [affPt, locMap, dehom, sub_eq_add_neg]
    rw [SetLike.mem_coe, this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- **Target 4 (lines).** Two linear forms with independent coefficient vectors meet with
multiplicity one at their common point. -/
theorem intMult_linForm (P : Projectivization K (Fin 3 → K)) {a b : Fin 3 → K}
    (hab : LinearIndependent K ![a, b]) (hPa : OnCurve P (linForm a)) (hPb : OnCurve P (linForm b)) :
    intMult P (linForm a) (linForm b) = 1 := by
  have hi := rep_chartIdx_ne_zero P
  rw [OnCurve, eval_linForm] at hPa hPb
  rw [intMult, intMultAt, chartMult, span_linForm_eq_maximalIdeal _ _ hi hab hPa hPb,
    length_quot_maximalIdeal]

/-! ## The maximal ideal of a point is not principal (two partial derivatives) -/

section Deriv

open TrivSqZeroExt

/-- The "first-order Taylor expansion in direction `k`" `A_i → K[ε]`, `X_j ↦ q_j + δ_{jk} ε`. -/
noncomputable def taylor0 (i : Fin 3) (q : Aff i → K) (k : Aff i) :
    MvPolynomial (Aff i) K →ₐ[K] DualNumber K :=
  aeval fun j => (inl (q j) : DualNumber K) + if j = k then DualNumber.eps else 0

theorem fst_taylor0 (i : Fin 3) (q : Aff i → K) (k : Aff i) (p : MvPolynomial (Aff i) K) :
    (taylor0 i q k p).fst = eval q p := by
  have : (TrivSqZeroExt.fstHom K K K).comp (taylor0 i q k) = aeval q := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [taylor0, AlgHom.comp_apply, aeval_X, fstHom_apply, fst_add, fst_inl]
    split_ifs <;> simp
  have h := congrArg (fun φ => φ p) this
  simpa [coe_aeval_eq_eval] using h

theorem isUnit_taylor0 (i : Fin 3) (q : Aff i → K) (k : Aff i)
    (y : (ptIdeal i q).primeCompl) : IsUnit (taylor0 i q k y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_taylor0, isUnit_iff_ne_zero]
  have := y.2
  simpa [Ideal.primeCompl, ptIdeal, RingHom.mem_ker] using this

/-- The Taylor map on the local ring. -/
noncomputable def taylor (i : Fin 3) (q : Aff i → K) (k : Aff i) : Loc i q →ₐ[K] DualNumber K :=
  IsLocalization.liftAlgHom (M := (ptIdeal i q).primeCompl) (isUnit_taylor0 i q k)

theorem taylor_algebraMap (i : Fin 3) (q : Aff i → K) (k : Aff i) (p : MvPolynomial (Aff i) K) :
    taylor i q k (algebraMap _ _ p) = taylor0 i q k p := by
  simp [taylor, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

theorem fst_taylor (i : Fin 3) (q : Aff i → K) (k : Aff i) (x : Loc i q) :
    (taylor i q k x).fst = residue i q x := by
  have : (TrivSqZeroExt.fstHom K K K).comp (taylor i q k) = residue i q := by
    apply IsLocalization.algHom_ext (ptIdeal i q).primeCompl
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, fstHom_apply, Algebra.algHom]
    change (taylor i q k (algebraMap _ _ (X j))).fst = residue i q (algebraMap _ _ (X j))
    rw [taylor_algebraMap, fst_taylor0, residue_algebraMap]
  exact congrArg (fun φ => φ x) this

/-- The coordinate function `x_j - q_j` in the local ring. -/
noncomputable def coordLoc (i : Fin 3) (q : Aff i → K) (j : Aff i) : Loc i q :=
  algebraMap _ _ (X j - C (q j))

theorem snd_taylor_coordLoc (i : Fin 3) (q : Aff i → K) (j k : Aff i) :
    (taylor i q k (coordLoc i q j)).snd = if j = k then 1 else 0 := by
  rw [coordLoc, taylor_algebraMap]
  simp only [taylor0, map_sub, aeval_X, aeval_C, TrivSqZeroExt.algebraMap_eq_inl, snd_sub,
    snd_add, snd_inl, zero_add, sub_zero]
  split_ifs <;> simp

theorem residue_coordLoc (i : Fin 3) (q : Aff i → K) (j : Aff i) :
    residue i q (coordLoc i q j) = 0 := by
  simp [coordLoc, residue_algebraMap]

/-- In two variables the maximal ideal of `K[x,y]_{𝔪_q}` is not principal. -/
theorem maximalIdeal_ne_span_singleton (i : Fin 3) (q : Aff i → K) (π : Loc i q) :
    IsLocalRing.maximalIdeal (Loc i q) ≠ Ideal.span {π} := by
  intro h
  -- two distinct affine coordinates
  obtain ⟨j₁, j₂, hj⟩ : ∃ j₁ j₂ : Aff i, j₁ ≠ j₂ := by
    fin_cases i
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
  have hmem : ∀ j, coordLoc i q j ∈ IsLocalRing.maximalIdeal (Loc i q) := fun j => by
    rw [← ker_residue, RingHom.mem_ker]; exact residue_coordLoc i q j
  have hπ : residue i q π = 0 := by
    rw [← RingHom.mem_ker, ker_residue, h]; exact Ideal.subset_span rfl
  -- `D_k (a π) = a(q) D_k π`
  have key : ∀ j k, ∃ a : Loc i q, (if j = k then (1 : K) else 0) =
      residue i q a * (taylor i q k π).snd := by
    intro j k
    have hj' := hmem j
    rw [h, Ideal.mem_span_singleton'] at hj'
    obtain ⟨a, ha⟩ := hj'
    refine ⟨a, ?_⟩
    rw [← snd_taylor_coordLoc i q j k, ← ha, map_mul, DualNumber.snd_mul, fst_taylor, fst_taylor,
      hπ]
    ring
  obtain ⟨a, ha1⟩ := key j₁ j₁
  obtain ⟨_, ha2⟩ := key j₁ j₂
  obtain ⟨b, hb1⟩ := key j₂ j₁
  obtain ⟨b', hb2⟩ := key j₂ j₂
  -- reuse the same `a` for (j₁, j₂): recompute with the factor from `j₁`
  have hj₁ := hmem j₁
  rw [h, Ideal.mem_span_singleton'] at hj₁
  obtain ⟨a₀, ha₀⟩ := hj₁
  have e1 : (1 : K) = residue i q a₀ * (taylor i q j₁ π).snd := by
    have := snd_taylor_coordLoc i q j₁ j₁
    rw [if_pos rfl, ← ha₀, map_mul, DualNumber.snd_mul, fst_taylor, fst_taylor, hπ] at this
    rw [← this]; ring
  have e2 : (0 : K) = residue i q a₀ * (taylor i q j₂ π).snd := by
    have := snd_taylor_coordLoc i q j₁ j₂
    rw [if_neg hj, ← ha₀, map_mul, DualNumber.snd_mul, fst_taylor, fst_taylor, hπ] at this
    rw [← this]; ring
  rw [if_pos rfl] at hb2
  have ha0 : residue i q a₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e1; exact one_ne_zero e1
  have hd : (taylor i q j₂ π).snd = 0 := by
    rcases mul_eq_zero.mp e2.symm with h0 | h0
    · exact absurd h0 ha0
    · exact h0
  rw [hd, mul_zero] at hb2
  exact one_ne_zero hb2

end Deriv

/-! ## Target 3 without hypotheses -/

/-- For a prime element `p` of the local ring, `O ⧸ (p)` has infinite length over `K`
(else it would be an Artinian domain, so `(p)` would be the maximal ideal, which is not
principal). -/
theorem length_quot_prime_eq_top (i : Fin 3) (q : Aff i → K) {p : Loc i q} (hp : Prime p) :
    Module.length K (Loc i q ⧸ Ideal.span {p}) = ⊤ := by
  by_contra hfin
  rw [← Ne, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian] at hfin
  have h1 : IsArtinian (Loc i q) (Loc i q ⧸ Ideal.span {p}) := isArtinian_of_tower K hfin.2
  have h2 : IsArtinianRing (Loc i q ⧸ Ideal.span {p}) := isArtinian_of_tower (Loc i q) h1
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hfield := IsArtinianRing.isField_of_isDomain (Loc i q ⧸ Ideal.span {p})
  have hmax : (Ideal.span {p}).IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfield
  exact maximalIdeal_ne_span_singleton i q p (IsLocalRing.eq_maximalIdeal hmax).symm

theorem length_quot_eq_top_of_le (i : Fin 3) (q : Aff i → K) {p : Loc i q} (hp : Prime p)
    {J : Ideal (Loc i q)} (hJ : J ≤ Ideal.span {p}) : Module.length K (Loc i q ⧸ J) = ⊤ := by
  have := Module.length_le_of_surjective ((Submodule.factor hJ).restrictScalars K)
    (Submodule.factor_surjective hJ)
  rw [length_quot_prime_eq_top i q hp] at this
  exact top_le_iff.mp this

/-- **Target 3 (additivity), chart form, no hypotheses.** -/
theorem chartMult_mul_left' (i : Fin 3) (q : Aff i → K) (F G H : MvPolynomial (Fin 3) K) :
    chartMult i q (F * G) H = chartMult i q F H + chartMult i q G H := by
  by_cases hGH : IsRelPrime (locMap i q G) (locMap i q H)
  · exact chartMult_mul_left i q F G H hGH
  · -- a common prime factor `p` of `G` and `H` makes both sides `⊤`
    obtain ⟨p, hp, hpG, hpH⟩ : ∃ p : Loc i q, Prime p ∧ p ∣ locMap i q G ∧ p ∣ locMap i q H := by
      by_contra hno
      push Not at hno
      apply hGH
      intro z hzG hzH
      by_contra hz
      by_cases hz0 : z = 0
      · -- then `G = H = 0` locally; any prime factor of a coordinate divides both
        subst hz0
        obtain ⟨j, -⟩ : ∃ j : Aff i, True := by
          fin_cases i
          · exact ⟨⟨1, by decide⟩, trivial⟩
          · exact ⟨⟨0, by decide⟩, trivial⟩
          · exact ⟨⟨0, by decide⟩, trivial⟩
        have hnu : ¬ IsUnit (coordLoc i q j) := by
          rw [isUnit_iff_residue_ne_zero, residue_coordLoc]; simp
        have hne : coordLoc i q j ≠ 0 := by
          intro h0
          have := snd_taylor_coordLoc i q j j
          rw [h0, map_zero, if_pos rfl] at this
          exact zero_ne_one this
        obtain ⟨r, hr, -⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
        exact hno r hr.prime ((zero_dvd_iff.mp hzG) ▸ dvd_zero r)
          ((zero_dvd_iff.mp hzH) ▸ dvd_zero r)
      · obtain ⟨r, hr, hrz⟩ := WfDvdMonoid.exists_irreducible_factor hz hz0
        exact hno r hr.prime (hrz.trans hzG) (hrz.trans hzH)
    have hle1 : Ideal.span {locMap i q (F * G), locMap i q H} ≤ Ideal.span {p} := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr (by rw [map_mul]; exact dvd_mul_of_dvd_right hpG _)
      · exact Ideal.mem_span_singleton.mpr hpH
    have hle2 : Ideal.span {locMap i q G, locMap i q H} ≤ Ideal.span {p} := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr hpG
      · exact Ideal.mem_span_singleton.mpr hpH
    unfold chartMult
    rw [length_quot_eq_top_of_le i q hp hle1, length_quot_eq_top_of_le i q hp hle2, add_top]

/-- **Target 3 (additivity in the first argument)**, at a point `P ∈ ℙ²(K)`, no hypotheses:
`I(P; F G, H) = I(P; F, H) + I(P; G, H)` in `ℕ∞`. -/
theorem intMult_mul_left (P : Projectivization K (Fin 3 → K)) (F G H : MvPolynomial (Fin 3) K) :
    intMult P (F * G) H = intMult P F H + intMult P G H :=
  chartMult_mul_left' _ _ F G H

/-! ## Target 6 (stretch): `I(P;F,G) ≥ mult_P(F) · mult_P(G)` -/

section Stretch

/-- Triangular numbers. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

theorem two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)

theorem tri_add (m n : ℕ) : tri (m + n) = tri m + tri n + m * n := by
  have h1 := two_mul_tri m
  have h2 := two_mul_tri n
  have h3 := two_mul_tri (m + n)
  have : 2 * tri (m + n) = 2 * (tri m + tri n + m * n) := by rw [h3]; nlinarith
  omega

/-- **Fulton's estimate, abstract form.** Let `O` be a `K`-algebra with an ideal `𝔐` such that
`length_K (O ⧸ 𝔐^k) = k(k+1)/2` for all `k`. If `f ∈ 𝔐^m` and `g ∈ 𝔐^n` then
`m n ≤ length_K (O ⧸ (f, g))`. (Right-exact sequence
`O/𝔐ⁿ × O/𝔐ᵐ → O/𝔐^{m+n} → O/((f,g)+𝔐^{m+n}) → 0`, `(a,b) ↦ af + bg`.) -/
theorem mul_le_length_quot {O : Type*} [CommRing O] [Algebra K O] (𝔐 : Ideal O)
    (hlen : ∀ k, Module.length K (O ⧸ 𝔐 ^ k) = tri k) {f g : O} {m n : ℕ}
    (hf : f ∈ 𝔐 ^ m) (hg : g ∈ 𝔐 ^ n) :
    ((m * n : ℕ) : ℕ∞) ≤ Module.length K (O ⧸ Ideal.span {f, g}) := by
  set N := m + n
  have h1 : 𝔐 ^ n ≤ Submodule.comap (LinearMap.mulRight O f) (𝔐 ^ N : Submodule O O) := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mulRight_apply]
    have := Ideal.mul_mem_mul hx hf
    rwa [← pow_add, add_comm] at this
  have h2 : 𝔐 ^ m ≤ Submodule.comap (LinearMap.mulRight O g) (𝔐 ^ N : Submodule O O) := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mulRight_apply]
    have := Ideal.mul_mem_mul hx hg
    rwa [← pow_add] at this
  let ψ : (O ⧸ 𝔐 ^ n) × (O ⧸ 𝔐 ^ m) →ₗ[O] O ⧸ 𝔐 ^ N :=
    LinearMap.coprod (Submodule.mapQ _ _ (LinearMap.mulRight O f) h1)
      (Submodule.mapQ _ _ (LinearMap.mulRight O g) h2)
  have hle : 𝔐 ^ N ≤ Ideal.span {f, g} ⊔ 𝔐 ^ N := le_sup_right
  let φ := (Submodule.factor hle).restrictScalars K
  let ψK := ψ.restrictScalars K
  have hex := Module.length_eq_add_of_exact (LinearMap.ker φ).subtype φ
    (Submodule.subtype_injective _) (Submodule.factor_surjective hle)
    (LinearMap.exact_subtype_ker_map φ)
  have hker : LinearMap.ker φ ≤ LinearMap.range ψK := by
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_ker] at hy
    change Submodule.Quotient.mk x = 0 at hy
    rw [Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hu
    refine ⟨(Submodule.Quotient.mk a, Submodule.Quotient.mk b), ?_⟩
    simp only [ψK, ψ, LinearMap.restrictScalars_apply, LinearMap.coprod_apply,
      Submodule.mapQ_apply, LinearMap.mulRight_apply]
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    simpa using Submodule.neg_mem _ hz
  have hA : Module.length K (LinearMap.ker φ) ≤
      Module.length K (O ⧸ 𝔐 ^ n) + Module.length K (O ⧸ 𝔐 ^ m) := by
    rw [← Module.length_prod]
    calc Module.length K (LinearMap.ker φ)
        ≤ Module.length K (LinearMap.range ψK) :=
          Module.length_le_of_injective (Submodule.inclusion hker) (Submodule.inclusion_injective _)
      _ ≤ _ := Module.length_le_of_surjective ψK.rangeRestrict ψK.surjective_rangeRestrict
  have hT : Module.length K (O ⧸ (Ideal.span {f, g} ⊔ 𝔐 ^ N)) ≤
      Module.length K (O ⧸ Ideal.span {f, g}) := by
    have hle' : Ideal.span {f, g} ≤ Ideal.span {f, g} ⊔ 𝔐 ^ N := le_sup_left
    exact Module.length_le_of_surjective ((Submodule.factor hle').restrictScalars K)
      (Submodule.factor_surjective hle')
  refine le_trans ?_ hT
  rw [hlen, hlen] at hA
  rw [hlen] at hex
  generalize Module.length K (LinearMap.ker φ) = a at hex hA
  generalize Module.length K (O ⧸ (Ideal.span {f, g} ⊔ 𝔐 ^ N)) = t at hex ⊢
  have ht : t ≠ ⊤ := by
    intro h; rw [h, add_top] at hex; exact ENat.natCast_ne_top _ hex
  have ha : a ≠ ⊤ := by
    intro h; rw [h, top_add] at hex; exact ENat.natCast_ne_top _ hex
  lift t to ℕ using ht
  lift a to ℕ using ha
  norm_cast at hex hA ⊢
  have := tri_add m n
  have hN : tri N = tri m + tri n + m * n := this
  omega

theorem sum_range_succ_id (k : ℕ) : ∑ j ∈ Finset.range k, (j + 1) = tri k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, tri_add k 1]
    simp [tri]; ring

/-- Exponents of degree `< k`. -/
noncomputable def lowDeg (i : Fin 3) (k : ℕ) : Finset (Aff i →₀ ℕ) :=
  (Finset.range k).biUnion fun j => Finset.univ.finsuppAntidiag j

theorem mem_lowDeg (i : Fin 3) (k : ℕ) (d : Aff i →₀ ℕ) :
    d ∈ lowDeg i k ↔ d.degree < k := by
  simp [lowDeg, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem card_aff (i : Fin 3) : Fintype.card (Aff i) = 2 := by
  fin_cases i <;> rfl

theorem card_lowDeg (i : Fin 3) (k : ℕ) : (lowDeg i k).card = tri k := by
  rw [lowDeg, Finset.card_biUnion]
  · rw [← sum_range_succ_id]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, card_aff,
      show 2 + j - 1 = j + 1 by omega, Nat.choose_succ_self_right]
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d ha hb
    rw [Finset.mem_finsuppAntidiag] at ha hb
    exact hab (ha.1.symm.trans hb.1)

/-- The coefficients of the monomials of degree `< k`. -/
noncomputable def lowCoeffs (i : Fin 3) (k : ℕ) :
    MvPolynomial (Aff i) K →ₗ[K] (lowDeg i k → K) :=
  LinearMap.pi fun d => lcoeff K d.1

theorem lowCoeffs_surjective (i : Fin 3) (k : ℕ) :
    Function.Surjective (lowCoeffs (K := K) i k) := by
  intro c
  refine ⟨∑ d : lowDeg i k, monomial d.1 (c d), ?_⟩
  funext d'
  simp only [lowCoeffs, LinearMap.pi_apply, lcoeff_apply, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single d']
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ker_lowCoeffs (i : Fin 3) (k : ℕ) :
    LinearMap.ker (lowCoeffs (K := K) i k) = (idealOfVars (Aff i) K ^ k).restrictScalars K := by
  ext p
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff']
  constructor
  · intro h x hx
    have := congrFun h ⟨x, (mem_lowDeg i k x).mpr hx⟩
    simpa [lowCoeffs] using this
  · intro h
    funext d
    simpa [lowCoeffs] using h d.1 ((mem_lowDeg i k d.1).mp d.2)

theorem length_quot_idealOfVars_pow (i : Fin 3) (k : ℕ) :
    Module.length K (MvPolynomial (Aff i) K ⧸ idealOfVars (Aff i) K ^ k) = tri k := by
  have e1 := (Submodule.Quotient.restrictScalarsEquiv K (idealOfVars (Aff i) K ^ k)).symm
  have e2 := Submodule.quotEquivOfEq _ _ (ker_lowCoeffs (K := K) i k).symm
  have e3 := (lowCoeffs (K := K) i k).quotKerEquivOfSurjective (lowCoeffs_surjective i k)
  rw [(e1.trans (e2.trans e3)).length_eq, Module.length_eq_finrank,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_lowDeg]

/-- Translation `X_j ↦ X_j + q_j` (moves `q` to the origin). -/
noncomputable def transl (i : Fin 3) (q : Aff i → K) :
    MvPolynomial (Aff i) K →ₐ[K] MvPolynomial (Aff i) K :=
  aeval fun j => X j + C (q j)

theorem transl_comp_transl_neg (i : Fin 3) (q : Aff i → K) :
    (transl i q).comp (transl i (-q)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro j
  simp [transl]

theorem transl_neg_comp_transl (i : Fin 3) (q : Aff i → K) :
    (transl i (-q)).comp (transl i q) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro j
  simp [transl]

noncomputable def translEquiv (i : Fin 3) (q : Aff i → K) :
    MvPolynomial (Aff i) K ≃ₐ[K] MvPolynomial (Aff i) K :=
  AlgEquiv.ofAlgHom (transl i q) (transl i (-q)) (transl_comp_transl_neg i q)
    (transl_neg_comp_transl i q)

theorem ptIdeal_eq_span (i : Fin 3) (q : Aff i → K) :
    ptIdeal i q = Ideal.span (Set.range fun j => (X j - C (q j) : MvPolynomial (Aff i) K)) := by
  apply le_antisymm (ptIdeal_le_span i q)
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  simp [ptIdeal, RingHom.mem_ker]

theorem map_transl_ptIdeal (i : Fin 3) (q : Aff i → K) :
    Ideal.map (translEquiv i q) (ptIdeal i q) = idealOfVars (Aff i) K := by
  rw [ptIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  have : ((translEquiv i q) ∘
      fun j => (X j - C (q j) : MvPolynomial (Aff i) K)) = X := by
    funext j
    change transl i q (X j - C (q j)) = X j
    simp [transl]
  rw [this]

instance (i : Fin 3) (q : Aff i → K) : (ptIdeal i q).IsMaximal := by
  have hs : Function.Surjective (eval q : MvPolynomial (Aff i) K →+* K) :=
    fun c => ⟨C c, by simp⟩
  exact RingHom.ker_isMaximal_of_surjective _ hs

theorem length_loc_quot_maximalIdeal_pow (i : Fin 3) (q : Aff i → K) (k : ℕ) :
    Module.length K (Loc i q ⧸ IsLocalRing.maximalIdeal (Loc i q) ^ k) = tri k := by
  have e1 := ((IsLocalization.AtPrime.equivQuotMaximalIdealPow (ptIdeal i q) (Loc i q) k).restrictScalars
    K).toLinearEquiv.symm
  have e2 := (Ideal.quotientEquivAlg (ptIdeal i q ^ k) (idealOfVars (Aff i) K ^ k)
    (translEquiv i q) (by rw [Ideal.map_pow]; exact congrArg (· ^ k) (map_transl_ptIdeal i q).symm)
    ).toLinearEquiv
  rw [(e1.trans e2).length_eq, length_quot_idealOfVars_pow]

/-- Order of vanishing at the origin: the largest `k` with `p ∈ (X_j)^k`, i.e. the lowest degree of
a monomial of `p` (and `0` for `p = 0`, by the `sSup ∅`/unbounded convention of `ℕ`). -/
noncomputable def ord0 {i : Fin 3} (p : MvPolynomial (Aff i) K) : ℕ :=
  sSup {k | p ∈ idealOfVars (Aff i) K ^ k}

theorem mem_pow_ord0 {i : Fin 3} (p : MvPolynomial (Aff i) K) :
    p ∈ idealOfVars (Aff i) K ^ ord0 p := by
  by_cases hp : p = 0
  · subst hp; exact Submodule.zero_mem _
  · obtain ⟨d, hd⟩ : p.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hp
    have hbdd : BddAbove {k | p ∈ idealOfVars (Aff i) K ^ k} := by
      refine ⟨d.degree, fun k hk => ?_⟩
      exact (mem_pow_idealOfVars_iff k p).mp hk d hd
    exact Nat.sSup_mem ⟨0, by simp⟩ hbdd

/-- **Multiplicity of `F` at `P`**: in the chart `i = chartIdx P`, the lowest degree of a
monomial of the dehomogenisation `f = F(X_i = 1)` written in coordinates centred at `P`
(i.e. of `f(q + x)`). -/
noncomputable def multP (P : Projectivization K (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) : ℕ :=
  ord0 (transl (chartIdx P) (affPt P.rep (chartIdx P)) (dehom (chartIdx P) F))

theorem mem_ptIdeal_pow_of_transl (i : Fin 3) (q : Aff i → K) (k : ℕ) (p : MvPolynomial (Aff i) K)
    (hp : transl i q p ∈ idealOfVars (Aff i) K ^ k) : p ∈ ptIdeal i q ^ k := by
  rw [← map_transl_ptIdeal i q, ← Ideal.map_pow] at hp
  obtain ⟨y, hy, hyp⟩ := (Ideal.mem_map_of_equiv (translEquiv i q) _).mp hp
  have : y = p := (translEquiv i q).injective hyp
  rwa [← this]

theorem locMap_mem_maximalIdeal_pow (P : Projectivization K (Fin 3 → K))
    (F : MvPolynomial (Fin 3) K) :
    locMap (chartIdx P) (affPt P.rep (chartIdx P)) F ∈
      IsLocalRing.maximalIdeal (Loc (chartIdx P) (affPt P.rep (chartIdx P))) ^ multP P F := by
  set i := chartIdx P
  set q := affPt P.rep i
  have h := mem_ptIdeal_pow_of_transl i q _ _ (mem_pow_ord0 (transl i q (dehom i F)))
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

/-- **Target 6 (stretch).** `I(P;F,G) ≥ mult_P(F) · mult_P(G)`. -/
theorem multP_mul_multP_le_intMult (P : Projectivization K (Fin 3 → K))
    (F G : MvPolynomial (Fin 3) K) :
    ((multP P F * multP P G : ℕ) : ℕ∞) ≤ intMult P F G := by
  have h := mul_le_length_quot (K := K)
    (IsLocalRing.maximalIdeal (Loc (chartIdx P) (affPt P.rep (chartIdx P))))
    (length_loc_quot_maximalIdeal_pow _ _)
    (locMap_mem_maximalIdeal_pow P F) (locMap_mem_maximalIdeal_pow P G)
  unfold intMult intMultAt chartMult
  exact h

end Stretch

end PaperM
