import Mathlib
import PaperM.Mult
import PaperM.Defs
import PaperM.Noether

/-!
# Paper M — the `multAt` / `multP` multiplicity bridge

`PaperM.multAt v H` (`Defs.lean`) is the largest `r` with `H ∈ 𝔭_v ^ r` (`𝔭_v = pointIdeal v`, the
homogeneous prime of `[v]`); `PaperM.multP P H` (`Mult.lean`) is the order at the origin of the
dehomogenised, recentred form `f(q + x)` in the chart `chartIdx P`.  We prove that they agree for
every form `H` (including `H = 0`, where both are `0`), over any field:
`multP (Projectivization.mk K v hv) H = multAt v H`.

Proof.  Fix a chart `i` with `v i ≠ 0` and put `q = affPt v i`, `B = K[t][x_j : j ≠ i]`.
* `ξ : S → B`, `X_i ↦ v_i t`, `X_j ↦ v_j t + x_j` has the left inverse
  `η : B → S`, `t ↦ X_i / v_i`, `x_j ↦ X_j - q_j X_i`; `ξ (𝔭_v) ⊆ (x)` (constant coefficient of
  `ξ p` is `p (t v)`) and `η (x) ⊆ 𝔭_v`.  Hence `H ∈ 𝔭_v ^ r ↔ ξ H ∈ (x) ^ r`.
* For `H` homogeneous of degree `m`, with `g = transl q (dehom i H) = H(1, q + x)` and
  `τ : x_j ↦ v_i t · x_j`: `τ (ξ H) = (v_i t)^m · g`, so coefficientwise
  `(v_i t)^{|d|} · coeff_d (ξ H) = (v_i t)^m · coeff_d g`; thus `ξ H ∈ (x)^r ↔ g ∈ (x)^r`.
-/

open MvPolynomial

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-- `B = K[t][x_j : j ≠ i]`. -/
abbrev BRing (K : Type*) [Field K] (i : Fin 3) := MvPolynomial (Aff i) (Polynomial K)

/-- Membership in the ideal of variables is vanishing of the constant coefficient. -/
theorem mem_idealOfVars_iff {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    p ∈ idealOfVars σ R ↔ constantCoeff p = 0 := by
  have h := mem_pow_idealOfVars_iff' 1 p
  rw [pow_one] at h
  rw [h, show constantCoeff p = coeff 0 p from rfl]
  constructor
  · intro h0; exact h0 0 (by simp)
  · intro h0 x hx
    have : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
    rw [this]; exact h0

section Xi

variable (v : Fin 3 → K) (i : Fin 3)

/-- Images of the variables under `ξ`. -/
noncomputable def xiVar (k : Fin 3) : BRing K i :=
  if h : k = i then C (Polynomial.C (v k) * Polynomial.X)
  else C (Polynomial.C (v k) * Polynomial.X) + X ⟨k, h⟩

/-- `ξ : S → K[t][x_j]`, `X_i ↦ v_i t`, `X_j ↦ v_j t + x_j`. -/
noncomputable def xiP : S →ₐ[K] BRing K i := aeval (xiVar v i)

/-- `η : K[t][x_j] → S`, `t ↦ X_i / v_i`, `x_j ↦ X_j - q_j X_i`. -/
noncomputable def etaP : BRing K i →+* S :=
  eval₂Hom (Polynomial.eval₂RingHom C (C (v i)⁻¹ * X i)) fun j => X j.1 - C (affPt v i j) * X i

theorem etaP_xiP {i : Fin 3} (hi : v i ≠ 0) (p : S) : etaP v i (xiP v i p) = p := by
  have : (etaP v i).comp (xiP v i).toRingHom = RingHom.id S := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, RingHom.id_apply]
      rw [show (C a : S) = algebraMap K S a from rfl, AlgHom.commutes]
      simp [etaP, MvPolynomial.algebraMap_eq]
    · intro k
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, RingHom.id_apply, xiP, aeval_X, xiVar]
      split_ifs with h
      · subst h
        simp only [etaP, eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hi, C_1, one_mul]
      · simp only [etaP, map_add, eval₂Hom_C, eval₂Hom_X', Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, affPt]
        rw [div_eq_mul_inv, C_mul]; ring
  exact congrArg (fun φ => φ p) this

theorem etaP_X_mem {i : Fin 3} (hi : v i ≠ 0) (j : Aff i) :
    etaP v i (X j) ∈ pointIdeal v := by
  have hh : (X j.1 - C (affPt v i j) * X i : S).IsHomogeneous 1 :=
    (isHomogeneous_X K j.1).sub (isHomogeneous_C_mul_X _ _)
  simp only [etaP, eval₂Hom_X']
  rw [mem_pointIdeal_iff_of_isHomogeneous v hh]
  simp [affPt, div_mul_cancel₀ _ hi]

/-- The constant coefficient of `ξ p` is `p (t v) ∈ K[t]`. -/
theorem constantCoeff_xiP (p : S) :
    constantCoeff (xiP v i p) = aeval (fun k => Polynomial.C (v k) * Polynomial.X) p := by
  have : (constantCoeff : BRing K i →+* Polynomial K).comp (xiP v i).toRingHom =
      (aeval (fun k => Polynomial.C (v k) * Polynomial.X) : S →ₐ[K] Polynomial K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      rw [show (C a : S) = algebraMap K S a from rfl, AlgHom.commutes, AlgHom.commutes]
      simp
    · intro k
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, xiP, aeval_X, xiVar]
      split_ifs with h
      · subst h; simp
      · simp
  exact congrArg (fun φ => φ p) this

theorem xiP_mem_idealOfVars {p : S} (hp : p ∈ pointIdeal v) :
    xiP v i p ∈ idealOfVars (Aff i) (Polynomial K) := by
  rw [mem_idealOfVars_iff, constantCoeff_xiP]
  exact hp

theorem map_xiP_pointIdeal_pow_le (r : ℕ) :
    (pointIdeal v ^ r).map (xiP v i).toRingHom ≤ idealOfVars (Aff i) (Polynomial K) ^ r := by
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  exact xiP_mem_idealOfVars v i hp

theorem map_etaP_idealOfVars_pow_le {i : Fin 3} (hi : v i ≠ 0) (r : ℕ) :
    (idealOfVars (Aff i) (Polynomial K) ^ r).map (etaP v i) ≤ pointIdeal v ^ r := by
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact etaP_X_mem v hi j

/-- `H ∈ 𝔭_v ^ r ↔ ξ H ∈ (x) ^ r`. -/
theorem mem_pointIdeal_pow_iff_xiP {i : Fin 3} (hi : v i ≠ 0) (p : S) (r : ℕ) :
    p ∈ pointIdeal v ^ r ↔ xiP v i p ∈ idealOfVars (Aff i) (Polynomial K) ^ r := by
  constructor
  · intro hp
    exact map_xiP_pointIdeal_pow_le v i r (Ideal.mem_map_of_mem _ hp)
  · intro hp
    have := map_etaP_idealOfVars_pow_le v hi r (Ideal.mem_map_of_mem (etaP v i) hp)
    rwa [etaP_xiP v hi] at this

end Xi

/-! ## Scaling the affine variables -/

section Tau

variable {i : Fin 3}

/-- `τ_c : x_j ↦ c · x_j` on `K[t][x_j]`. -/
noncomputable def tauP (c : Polynomial K) : BRing K i →ₐ[Polynomial K] BRing K i :=
  aeval fun j => C c * X j

theorem coeff_tauP (c : Polynomial K) (p : BRing K i) (d : Aff i →₀ ℕ) :
    coeff d (tauP c p) = c ^ d.degree * coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have hm : tauP c (monomial e a) = monomial e (c ^ e.degree * a) := by
      rw [tauP, aeval_monomial]
      simp only [mul_pow, Finsupp.prod_mul]
      have h1 : (e.prod fun _ k => (C c : BRing K i) ^ k) = C (c ^ e.degree) := by
        rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, map_pow]
      have h2 : (e.prod fun j k => (X j : BRing K i) ^ k) = monomial e 1 := by
        rw [monomial_eq, C_1, one_mul]
      rw [h1, h2, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, C_mul_monomial, mul_one,
        mul_comm]
    rw [hm, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p p' hp hp' => rw [map_add, coeff_add, coeff_add, hp, hp', mul_add]

end Tau

/-! ## `τ ∘ ξ` on forms -/

section Rel

variable (v : Fin 3 → K) {i : Fin 3} (hi : v i ≠ 0)

/-- `c = v_i t`. -/
noncomputable def cP (v : Fin 3 → K) (i : Fin 3) : Polynomial K := Polynomial.C (v i) * Polynomial.X

/-- `g ↦ g` with coefficients pushed into `K[t]`. -/
noncomputable def mapC (i : Fin 3) : MvPolynomial (Aff i) K →+* BRing K i := map Polynomial.C

include hi in
theorem tauP_xiP_X (k : Fin 3) :
    tauP (cP v i) (xiP v i (X k)) =
      C (cP v i) * mapC i (transl i (affPt v i) (dehom i (X k))) := by
  simp only [xiP, aeval_X, xiVar, dehom, dehomVar, mapC]
  split_ifs with h
  · subst h; simp [tauP, cP]
  · simp only [tauP, map_add, aeval_X, transl, MvPolynomial.algebraMap_eq, aeval_C]
    simp only [cP, affPt, map_X, map_C, mul_add]
    rw [← C_mul, mul_comm (Polynomial.C (v i)), mul_assoc, ← Polynomial.C_mul,
      mul_div_cancel₀ _ hi, mul_comm Polynomial.X, add_comm, mul_comm (Polynomial.C (v k))]

include hi in
theorem tauP_xiP_homog {H : S} {m : ℕ} (hH : H.IsHomogeneous m) :
    tauP (cP v i) (xiP v i H) =
      C (cP v i ^ m) * mapC i (transl i (affPt v i) (dehom i H)) := by
  set y : Fin 3 → BRing K i := fun k => mapC i (transl i (affPt v i) (dehom i (X k)))
  have h1 : ((tauP (cP v i)).restrictScalars K).comp (xiP v i) =
      aeval fun k => C (cP v i) * y k := by
    apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, aeval_X, y]
    exact tauP_xiP_X v hi k
  have h2 : (aeval y : S →ₐ[K] BRing K i).toRingHom =
      (mapC i).comp ((transl i (affPt v i)).comp (dehom i)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_comp,
        Function.comp_apply, aeval_C, AlgHom.comp_apply]
      rw [show (C a : S) = algebraMap K S a from rfl, AlgHom.commutes, AlgHom.commutes]
      simp [mapC, MvPolynomial.algebraMap_eq]
    · intro k; simp [y]
  have e1 := congrArg (fun φ => φ H) h1
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at e1
  rw [e1, aeval_mul_of_isHomogeneous hH, map_pow]
  have e2 := congrArg (fun φ => φ H) h2
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_comp,
    Function.comp_apply, AlgHom.comp_apply] at e2
  rw [e2]

end Rel

/-! ## The comparison of orders -/

section Main

variable (v : Fin 3 → K) {i : Fin 3} (hi : v i ≠ 0)

include hi in
theorem coeff_xiP_eq_zero_iff {H : S} {m : ℕ} (hH : H.IsHomogeneous m) (d : Aff i →₀ ℕ) :
    coeff d (xiP v i H) = 0 ↔ coeff d (transl i (affPt v i) (dehom i H)) = 0 := by
  have hc : cP v i ≠ 0 := by
    rw [cP]; exact mul_ne_zero (by simpa using hi) Polynomial.X_ne_zero
  have e := congrArg (coeff d) (tauP_xiP_homog v hi hH)
  rw [coeff_tauP, coeff_C_mul, mapC, coeff_map] at e
  constructor
  · intro h0
    rw [h0, mul_zero] at e
    have := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hc)
    exact Polynomial.C_eq_zero.mp this
  · intro h0
    rw [h0, Polynomial.C_0, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hc)

include hi in
/-- **Key lemma.** For a form `H`, `H ∈ 𝔭_v ^ r` iff the recentred dehomogenisation
`H(1, q + x)` (chart `i`, `q = affPt v i`) lies in `(x) ^ r`. -/
theorem mem_pointIdeal_pow_iff_transl {H : S} {m : ℕ} (hH : H.IsHomogeneous m) (r : ℕ) :
    H ∈ pointIdeal v ^ r ↔
      transl i (affPt v i) (dehom i H) ∈ idealOfVars (Aff i) K ^ r := by
  rw [mem_pointIdeal_pow_iff_xiP v hi, mem_pow_idealOfVars_iff', mem_pow_idealOfVars_iff']
  exact forall_congr' fun d => imp_congr_right fun _ => coeff_xiP_eq_zero_iff v hi hH d

include hi in
/-- `multAt v H` is the order at the origin of `H(1, q + x)` in any chart `i` with `v i ≠ 0`. -/
theorem multAt_eq_ord0 {H : S} {m : ℕ} (hH : H.IsHomogeneous m) :
    multAt v H = ord0 (transl i (affPt v i) (dehom i H)) := by
  rw [multAt, ord0]
  congr 1
  ext r
  exact mem_pointIdeal_pow_iff_transl v hi hH r

end Main

/-- **Bridge `multP = multAt`.** For a form `H` (any degree, `H = 0` allowed) and `v ≠ 0`,
the chart multiplicity of `Mult.lean` equals the order of vanishing of `Defs.lean`.  Any field. -/
theorem multP_mk_eq_multAt (v : Fin 3 → K) (hv : v ≠ 0) {H : S} {m : ℕ}
    (hH : H.IsHomogeneous m) : multP (Projectivization.mk K v hv) H = multAt v H := by
  set P := Projectivization.mk K v hv
  obtain ⟨c', hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [Units.smul_def] at hc
  have hc0 : (c' : K) ≠ 0 := c'.ne_zero
  have h0 := rep_chartIdx_ne_zero P
  have hvi : v (chartIdx P) ≠ 0 := by
    intro h; apply h0; rw [← hc]; simp [h]
  rw [multP, multAt_eq_ord0 v hvi hH, ← hc, affPt_smul v _ hc0]

/-- Canonical-representative form: `multP P H = multAt P.rep H`. -/
theorem multP_eq_multAt_rep (P : Projectivization K (Fin 3 → K)) {H : S} {m : ℕ}
    (hH : H.IsHomogeneous m) : multP P H = multAt P.rep H := by
  rw [← multP_mk_eq_multAt P.rep P.rep_nonzero hH, Projectivization.mk_rep]

/-! ## Cheap corollaries -/

/-- For `H ≠ 0` the set `{r | H ∈ 𝔭_v ^ r}` is bounded (Krull intersection theorem). -/
theorem bddAbove_pointIdeal_pow (v : Fin 3 → K) {H : S} (hH0 : H ≠ 0) :
    BddAbove {r : ℕ | H ∈ pointIdeal v ^ r} := by
  have hne : pointIdeal v ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have h := Ideal.iInf_pow_eq_bot_of_isDomain (I := pointIdeal v) hne
  obtain ⟨r, hr⟩ : ∃ r : ℕ, H ∉ pointIdeal v ^ r := by
    by_contra hall
    push Not at hall
    apply hH0
    have : H ∈ ⨅ r : ℕ, pointIdeal v ^ r := Ideal.mem_iInf.mpr hall
    rwa [h, Ideal.mem_bot] at this
  refine ⟨r, fun k hk => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hr (Ideal.pow_le_pow_right hlt.le hk)

theorem le_multAt_iff (v : Fin 3 → K) {H : S} (hH0 : H ≠ 0) (r : ℕ) :
    r ≤ multAt v H ↔ H ∈ pointIdeal v ^ r := by
  refine ⟨mem_pointIdeal_pow_of_le_multAt v H, fun h => ?_⟩
  exact le_csSup (bddAbove_pointIdeal_pow v hH0) h

/-- `mult_P(H) > 0` iff `P ∈ V(H)` (for a nonzero form `H`). -/
theorem multAt_pos_iff (v : Fin 3 → K) {H : S} {m : ℕ} (hH : H.IsHomogeneous m) (hH0 : H ≠ 0) :
    0 < multAt v H ↔ eval v H = 0 := by
  rw [← Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm, le_multAt_iff v hH0, pow_one,
    mem_pointIdeal_iff_of_isHomogeneous v hH]

/-- `mult_P(H) = 0` iff `H(P) ≠ 0` (for a nonzero form `H`). -/
theorem multAt_eq_zero_iff (v : Fin 3 → K) {H : S} {m : ℕ} (hH : H.IsHomogeneous m)
    (hH0 : H ≠ 0) : multAt v H = 0 ↔ eval v H ≠ 0 := by
  rw [Ne, ← multAt_pos_iff v hH hH0, Nat.pos_iff_ne_zero, not_not]

/-- `multP` version of the positivity criterion. -/
theorem multP_pos_iff (v : Fin 3 → K) (hv : v ≠ 0) {H : S} {m : ℕ} (hH : H.IsHomogeneous m)
    (hH0 : H ≠ 0) : 0 < multP (Projectivization.mk K v hv) H ↔ eval v H = 0 := by
  rw [multP_mk_eq_multAt v hv hH, multAt_pos_iff v hH hH0]

/-! ## The chain to `intMult` -/

/-- **Chain (inequality).** For a nonzero form `L` through `P = [v]` (e.g. a line with `L(v) = 0`),
`mult_P(H) ≤ I(P; L, H)`, from Fulton's estimate `multP_mul_multP_le_intMult`.  (With `L(v) ≠ 0`,
as literally asked in the brief, `I(P; L, H) = 0` by `intMult_eq_zero_iff`, so no equality with
`mult_P(H)` can hold when `P ∈ V(H)`; the equality for a line through `P` outside the tangent cone
is not proved here, see `REPORT_MULT_BRIDGE.md`.) -/
theorem multAt_le_intMult (v : Fin 3 → K) (hv : v ≠ 0) {L H : S} {a m : ℕ}
    (hL : L.IsHomogeneous a) (hL0 : L ≠ 0) (hLv : eval v L = 0) (hH : H.IsHomogeneous m) :
    (multAt v H : ℕ∞) ≤ intMult (Projectivization.mk K v hv) L H := by
  have h := multP_mul_multP_le_intMult (Projectivization.mk K v hv) L H
  rw [multP_mk_eq_multAt v hv hL, multP_mk_eq_multAt v hv hH] at h
  have h1 : 1 ≤ multAt v L := (multAt_pos_iff v hL hL0).mpr hLv
  refine le_trans ?_ h
  exact_mod_cast Nat.le_mul_of_pos_left _ h1

/-- `multAt_le_intMult` for the linear form `∑ a_j X_j` with `a ≠ 0`, `a ⬝ v = 0`. -/
theorem multAt_le_intMult_linForm (v : Fin 3 → K) (hv : v ≠ 0) {a : Fin 3 → K} (ha : a ≠ 0)
    (hav : a ⬝ᵥ v = 0) {H : S} {m : ℕ} (hH : H.IsHomogeneous m) :
    (multAt v H : ℕ∞) ≤ intMult (Projectivization.mk K v hv) (linForm a) H := by
  refine multAt_le_intMult v hv (linForm_isHomogeneous a) ?_ (by rw [eval_linForm]; exact hav) hH
  intro h0
  apply ha
  funext j
  have := congrArg (coeff (Finsupp.single j 1)) h0
  simpa [linForm, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using this

/-- With `L(v) ≠ 0` the intersection number vanishes: the brief's literal chain is false. -/
theorem intMult_eq_zero_of_eval_ne_zero (v : Fin 3 → K) (hv : v ≠ 0) {L H : S} {a m : ℕ}
    (hL : L.IsHomogeneous a) (hH : H.IsHomogeneous m) (hLv : eval v L ≠ 0) :
    intMult (Projectivization.mk K v hv) L H = 0 := by
  rw [intMult_eq_zero_iff _ hL hH, onCurve_mk_iff hL]
  exact Or.inl hLv

end PaperM
