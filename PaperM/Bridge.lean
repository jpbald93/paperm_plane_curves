import Mathlib
import PaperM.Mult
import PaperM.Graded

/-!
# Paper M, job M3 — the local–global bridge (Bézout for plane curves)

`S = K[X₀,X₁,X₂]`.  For a linear form `L` we use the affine coordinate ring of the open set
`{L ≠ 0}` of the curve intersection, `AffQ F G L = S ⧸ (F, G, L - 1)`.

* Part A (any field): `AffQ` is finite dimensional of dimension `≤ m n` (via M2's graded count).
* Part B (any field): the localisation of `AffQ` at the point `x` (`F x = G x = 0`, `L x = 1`)
  is `K`-isomorphic to the local ring `O_P ⧸ (f, g)` used in `intMult`; hence its dimension is
  `intMult P F G`.  Consequences: `intMult P F G ≤ m n` (Target 0), finiteness of `V(F) ∩ V(G)`.
* Part C (`K` algebraically closed): for `L` missing the intersection, `dim AffQ = m n`, and the
  Artinian decomposition of `AffQ` gives `Σ_P I(P;F,G) = m n` (Targets 2–4).
-/

open MvPolynomial Module

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-! ## Part A: the affine ring `S ⧸ (F, G, L - 1)` -/

section PartA

/-- The ideal `(F, G, L - 1)`. -/
noncomputable def affIdeal (F G L : S) : Ideal S := Ideal.span {F, G, L - 1}

/-- The affine coordinate ring `S ⧸ (F, G, L - 1)` of `V(F) ∩ V(G) ∩ {L ≠ 0}`. -/
abbrev AffQ (F G L : S) := S ⧸ affIdeal F G L

theorem F_mem_affIdeal (F G L : S) : F ∈ affIdeal F G L := Ideal.subset_span (by simp)
theorem G_mem_affIdeal (F G L : S) : G ∈ affIdeal F G L := Ideal.subset_span (by simp)
theorem L_sub_one_mem_affIdeal (F G L : S) : L - 1 ∈ affIdeal F G L :=
  Ideal.subset_span (by simp)

theorem span_pair_le_affIdeal (F G L : S) : Ideal.span {F, G} ≤ affIdeal F G L := by
  rw [Ideal.span_le]
  intro x hx
  rcases hx with hx | hx <;> rw [hx]
  · exact F_mem_affIdeal F G L
  · exact G_mem_affIdeal F G L

/-- The image of `S_d` in `AffQ`. -/
noncomputable def affPiece (F G L : S) (d : ℕ) : Submodule K (AffQ F G L) :=
  (homogeneousSubmodule (Fin 3) K d).map (Ideal.Quotient.mkₐ K (affIdeal F G L)).toLinearMap

instance (F G L : S) (d : ℕ) : FiniteDimensional K (affPiece F G L d) := by
  unfold affPiece; infer_instance

theorem mk_mul_L {F G L : S} (p : S) :
    Ideal.Quotient.mk (affIdeal F G L) (L * p) = Ideal.Quotient.mk (affIdeal F G L) p := by
  rw [Ideal.Quotient.eq, show L * p - p = (L - 1) * p by ring]
  exact Ideal.mul_mem_right _ _ (L_sub_one_mem_affIdeal F G L)

theorem mk_L {F G L : S} : Ideal.Quotient.mk (affIdeal F G L) L = 1 := by
  simpa using mk_mul_L (F := F) (G := G) (L := L) 1

theorem affPiece_le_succ {F G L : S} (hL : L.IsHomogeneous 1) (d : ℕ) :
    affPiece F G L d ≤ affPiece F G L (d + 1) := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨L * p, ?_, ?_⟩
  · have := hL.mul (mem_homogeneousSubmodule _ _ |>.mp hp)
    rw [add_comm] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  · simp [mk_mul_L]

theorem affPiece_mono {F G L : S} (hL : L.IsHomogeneous 1) : Monotone (affPiece F G L) :=
  monotone_nat_of_le_succ (affPiece_le_succ hL)

theorem mk_mem_affPiece {F G L : S} (hL : L.IsHomogeneous 1) (p : S) :
    Ideal.Quotient.mk (affIdeal F G L) p ∈ affPiece F G L p.totalDegree := by
  have e := congrArg (Ideal.Quotient.mk (affIdeal F G L)) (sum_homogeneousComponent p)
  rw [← e, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine affPiece_mono hL hi' ⟨homogeneousComponent i p, ?_, rfl⟩
  exact (mem_homogeneousSubmodule _ _).mpr (homogeneousComponent_isHomogeneous _ _)

theorem affPiece_eq_map (F G L : S) (d : ℕ) :
    affPiece F G L d = (quotPiece (Ideal.span {F, G}) d).map
      (Ideal.Quotient.factorₐ K (span_pair_le_affIdeal F G L)).toLinearMap := by
  rw [affPiece, quotPiece, ← Submodule.map_comp]
  rfl

theorem finrank_affPiece_le_quotPiece (F G L : S) (d : ℕ) :
    finrank K (affPiece F G L d) ≤ finrank K (quotPiece (Ideal.span {F, G}) d) := by
  rw [affPiece_eq_map]
  have : FiniteDimensional K (quotPiece (Ideal.span {F, G}) d) := by
    unfold quotPiece; infer_instance
  exact Submodule.finrank_map_le _ _

/-- A monotone bounded sequence of naturals is eventually constant. -/
theorem nat_stabilizes {f : ℕ → ℕ} (hf : Monotone f) (B : ℕ) (hB : ∀ k, f k ≤ B) :
    ∃ n, ∀ k ≥ n, f k = f n := by
  by_contra h
  push Not at h
  have key : ∀ j, ∃ n, j ≤ f n := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk, hne⟩ := h n
      exact ⟨k, by have := hf hk; omega⟩
  obtain ⟨n, hn⟩ := key (B + 1)
  have := hB n
  omega

variable {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hF : F.IsHomogeneous m)
  (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) {L : MvPolynomial (Fin 3) K} (hL : L.IsHomogeneous 1)
include hF0 hG0 hF hG hFG hL

/-- Eventually `affPiece d` is everything. -/
theorem exists_affPiece_eq_top : ∃ d₁ : ℕ, ∀ d ≥ d₁, affPiece F G L d = (⊤ : Submodule K (AffQ F G L)) := by
  set D₀ := m + n - 2
  have hb : ∀ k, finrank K (affPiece F G L (D₀ + k)) ≤ m * n := fun k =>
    (finrank_affPiece_le_quotPiece F G L _).trans_eq
      (graded_finrank_large_sharp hF0 hG0 hF hG hFG (by omega))
  have hmono : Monotone fun k => finrank K (affPiece F G L (D₀ + k)) := fun a b hab =>
    Submodule.finrank_mono (affPiece_mono hL (by omega))
  obtain ⟨n₀, hn₀⟩ := nat_stabilizes hmono _ hb
  have hstab : ∀ d ≥ D₀ + n₀, affPiece F G L d = affPiece F G L (D₀ + n₀) := by
    intro d hd
    obtain ⟨k, rfl⟩ : ∃ k, d = D₀ + (n₀ + k) := ⟨d - D₀ - n₀, by omega⟩
    symm
    apply Submodule.eq_of_le_of_finrank_le (affPiece_mono hL (by omega))
    have := hn₀ (n₀ + k) (by omega)
    omega
  refine ⟨D₀ + n₀, fun d hd => ?_⟩
  rw [hstab d hd, eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h1 := mk_mem_affPiece (F := F) (G := G) hL p
  have h2 := affPiece_mono (F := F) (G := G) hL (le_max_left p.totalDegree (D₀ + n₀)) h1
  rwa [hstab _ (le_max_right _ _)] at h2

theorem finiteDimensional_affQ : FiniteDimensional K (AffQ F G L) := by
  obtain ⟨d₁, hd₁⟩ := exists_affPiece_eq_top hF0 hG0 hF hG hFG hL
  have h := hd₁ d₁ le_rfl
  have : Module.Finite K (⊤ : Submodule K (AffQ F G L)) := by rw [← h]; infer_instance
  exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)

theorem finrank_affQ_le : finrank K (AffQ F G L) ≤ m * n := by
  obtain ⟨d₁, hd₁⟩ := exists_affPiece_eq_top hF0 hG0 hF hG hFG hL
  have h := hd₁ (max d₁ (m + n - 2)) (le_max_left _ _)
  rw [← finrank_top K (AffQ F G L), ← h]
  exact (finrank_affPiece_le_quotPiece F G L _).trans_eq
    (graded_finrank_large_sharp hF0 hG0 hF hG hFG (by omega))

end PartA

/-! ## Part B: the local ring of `AffQ` at a point is `O_P ⧸ (f, g)` -/

section PartB

variable {F G L : MvPolynomial (Fin 3) K} {x : Fin 3 → K}
  (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1)

include hFx hGx hLx in
theorem aeval_x_affIdeal : ∀ a ∈ affIdeal F G L, aeval x a = 0 := by
  have : affIdeal F G L ≤ RingHom.ker (aeval x : S →ₐ[K] K) := by
    rw [affIdeal, Ideal.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy | hy <;> rw [hy] <;>
      simp [hFx, hGx, hLx]
  exact fun a ha => this ha

/-- Evaluation at `x` on `AffQ`. -/
noncomputable def evA : AffQ F G L →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) (aeval_x_affIdeal hFx hGx hLx)

theorem evA_mk (p : S) : evA hFx hGx hLx (Ideal.Quotient.mk _ p) = eval x p := by
  simp [evA, Ideal.Quotient.liftₐ_apply, coe_aeval_eq_eval]

/-- The maximal ideal of the point `x` in `AffQ`. -/
noncomputable def ptA : Ideal (AffQ F G L) := RingHom.ker (evA hFx hGx hLx)

instance : (ptA hFx hGx hLx).IsPrime := RingHom.ker_isPrime _

/-- The local ring of `AffQ` at `x`. -/
abbrev LocA := Localization.AtPrime (ptA hFx hGx hLx)

/-- Residue map of `LocA`. -/
noncomputable def resA : LocA hFx hGx hLx →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (ptA hFx hGx hLx).primeCompl) (f := evA hFx hGx hLx)
    (fun y => isUnit_iff_ne_zero.mpr y.2)

theorem resA_algebraMap (a : AffQ F G L) :
    resA hFx hGx hLx (algebraMap _ _ a) = evA hFx hGx hLx a := by
  simp [resA, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

theorem isUnit_iff_resA_ne_zero (z : LocA hFx hGx hLx) :
    IsUnit z ↔ resA hFx hGx hLx z ≠ 0 := by
  constructor
  · intro hz; exact (hz.map (resA hFx hGx hLx)).ne_zero
  · intro hz
    by_contra hu
    have hx : z ∈ IsLocalRing.maximalIdeal (LocA hFx hGx hLx) :=
      (IsLocalRing.mem_maximalIdeal z).mpr hu
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at hx
    have : Ideal.map (algebraMap _ (LocA hFx hGx hLx)) (ptA hFx hGx hLx) ≤
        RingHom.ker (resA hFx hGx hLx) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [resA_algebraMap]
      exact ha
    exact hz (this hx)

end PartB

section LocalIso

variable {F G L : MvPolynomial (Fin 3) K} {x : Fin 3 → K}
  (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1)
  {i : Fin 3} (hi : x i ≠ 0) {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
  (hL : L.IsHomogeneous 1)

/-- The target local ring `O_P ⧸ (f, g)` from M1. -/
abbrev Tq (i : Fin 3) (x : Fin 3 → K) (F G : MvPolynomial (Fin 3) K) :=
  Loc i (affPt x i) ⧸ Ideal.span {locMap i (affPt x i) F, locMap i (affPt x i) G}

include hLx hi hL in
theorem isUnit_uL : IsUnit (locMap i (affPt x i) L) := by
  rw [isUnit_locMap_iff x i hi hL, hLx]; exact one_ne_zero

/-- `L⁻¹` in the chart. -/
noncomputable def uInv : Loc i (affPt x i) := ↑(isUnit_uL hLx hi hL).unit⁻¹

theorem uInv_mul : uInv hLx hi hL * locMap i (affPt x i) L = 1 := by
  simp [uInv]

theorem residue_uInv : residue i (affPt x i) (uInv hLx hi hL) = x i := by
  have h := congrArg (residue i (affPt x i)) (uInv_mul hLx hi hL)
  rw [map_mul, map_one, residue_locMap x i hi hL, hLx, pow_one, mul_one] at h
  field_simp at h
  exact h

/-- `S → O_P`, `X_j ↦ X_j / L` (dehomogenised). -/
noncomputable def psi0 : S →ₐ[K] Loc i (affPt x i) :=
  aeval fun j => uInv hLx hi hL * locMap i (affPt x i) (X j)

theorem psi0_homog {H : S} {k : ℕ} (hH : H.IsHomogeneous k) :
    psi0 hLx hi hL H = uInv hLx hi hL ^ k * locMap i (affPt x i) H :=
  locMap_homog_smul i _ _ hH

theorem psi0_L : psi0 hLx hi hL L = 1 := by
  rw [psi0_homog hLx hi hL hL, pow_one, uInv_mul]

theorem residue_comp_psi0 : (residue i (affPt x i)).comp (psi0 hLx hi hL) = aeval x := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, psi0, aeval_X, map_mul, residue_uInv,
    residue_locMap x i hi (isHomogeneous_X K j), pow_one, eval_X]
  field_simp

include hF hG in
theorem affIdeal_le_ker_psi1 :
    affIdeal F G L ≤ RingHom.ker ((Ideal.Quotient.mkₐ K (Ideal.span
      {locMap i (affPt x i) F, locMap i (affPt x i) G})).comp (psi0 hLx hi hL)) := by
  rw [affIdeal, Ideal.span_le]
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rcases hy with rfl | rfl | rfl
  · rw [psi0_homog hLx hi hL hF]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [psi0_homog hLx hi hL hG]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [map_sub, psi0_L, map_one, sub_self]
    exact Ideal.zero_mem _

/-- `AffQ → O_P ⧸ (f, g)`. -/
noncomputable def psi1 : AffQ F G L →ₐ[K] Tq i x F G :=
  Ideal.Quotient.liftₐ _ _ fun _ ha => affIdeal_le_ker_psi1 hLx hi hF hG hL ha

theorem psi1_mk (p : S) :
    psi1 hLx hi hF hG hL (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (psi0 hLx hi hL p) := by
  rfl

theorem isUnit_psi1 (y : (ptA hFx hGx hLx).primeCompl) :
    IsUnit (psi1 hLx hi hF hG hL (y : AffQ F G L)) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [psi1_mk]
  apply IsUnit.map
  rw [isUnit_iff_residue_ne_zero, ← AlgHom.comp_apply, residue_comp_psi0]
  have : evA hFx hGx hLx (Ideal.Quotient.mk _ p) ≠ 0 := hy
  rwa [evA_mk, ← coe_aeval_eq_eval] at this

/-- `AffQ_x → O_P ⧸ (f, g)`. -/
noncomputable def psi : LocA hFx hGx hLx →ₐ[K] Tq i x F G :=
  IsLocalization.liftAlgHom (A := K) (R := AffQ F G L) (P := Tq i x F G)
    (M := (ptA hFx hGx hLx).primeCompl)
    (f := psi1 hLx hi hF hG hL) (isUnit_psi1 hFx hGx hLx hi hF hG hL)

end LocalIso

section LocalInv

variable {F G L : MvPolynomial (Fin 3) K} {x : Fin 3 → K}
  (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1)
  {i : Fin 3} (hi : x i ≠ 0) {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
  (hL : L.IsHomogeneous 1)

/-- `S → AffQ_x`. -/
noncomputable def toLocA : S →ₐ[K] LocA hFx hGx hLx :=
  (IsScalarTower.toAlgHom K (AffQ F G L) (LocA hFx hGx hLx)).comp (Ideal.Quotient.mkₐ K _)

theorem resA_toLocA (p : S) : resA hFx hGx hLx (toLocA hFx hGx hLx p) = eval x p := by
  simp [toLocA, resA_algebraMap, evA_mk]

include hi in
theorem isUnit_toLocA_Xi : IsUnit (toLocA hFx hGx hLx (X i)) := by
  rw [isUnit_iff_resA_ne_zero, resA_toLocA]; simpa using hi

/-- `1 / X_i` in `AffQ_x`. -/
noncomputable def wA : LocA hFx hGx hLx := ↑(isUnit_toLocA_Xi hFx hGx hLx hi).unit⁻¹

theorem wA_mul : wA hFx hGx hLx hi * toLocA hFx hGx hLx (X i) = 1 := by
  simp [wA]

theorem resA_wA : resA hFx hGx hLx (wA hFx hGx hLx hi) = (x i)⁻¹ := by
  have h := congrArg (resA hFx hGx hLx) (wA_mul hFx hGx hLx hi)
  rw [map_mul, map_one, resA_toLocA, eval_X] at h
  exact eq_inv_of_mul_eq_one_left h

/-- `A_i → AffQ_x`, `X_j ↦ X_j / X_i`. -/
noncomputable def phi0 : MvPolynomial (Aff i) K →ₐ[K] LocA hFx hGx hLx :=
  aeval fun j => wA hFx hGx hLx hi * toLocA hFx hGx hLx (X j.1)

theorem phi0_dehom :
    (phi0 hFx hGx hLx hi).comp (dehom i) =
      aeval fun j => wA hFx hGx hLx hi * toLocA hFx hGx hLx (X j) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, dehom, aeval_X, dehomVar]
  split_ifs with h
  · subst h; simp [wA_mul]
  · simp [phi0]

theorem toLocA_eq_aeval : toLocA hFx hGx hLx = aeval fun j => toLocA hFx hGx hLx (X j) :=
  aeval_unique _

theorem phi0_dehom_homog {H : S} {k : ℕ} (hH : H.IsHomogeneous k) :
    phi0 hFx hGx hLx hi (dehom i H) = wA hFx hGx hLx hi ^ k * toLocA hFx hGx hLx H := by
  rw [← AlgHom.comp_apply, phi0_dehom]
  have h := aeval_mul_of_isHomogeneous (B := LocA hFx hGx hLx) hH (wA hFx hGx hLx hi)
    (fun j => toLocA hFx hGx hLx (X j))
  refine h.trans ?_
  congr 1
  exact (congrArg (fun φ : S →ₐ[K] LocA hFx hGx hLx => φ H) (toLocA_eq_aeval hFx hGx hLx)).symm

theorem resA_comp_phi0 : (resA hFx hGx hLx).comp (phi0 hFx hGx hLx hi) = aeval (affPt x i) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, phi0, aeval_X, map_mul, resA_wA, resA_toLocA, eval_X, affPt]
  field_simp

theorem isUnit_phi0 (y : (ptIdeal i (affPt x i)).primeCompl) :
    IsUnit (phi0 hFx hGx hLx hi y) := by
  rw [isUnit_iff_resA_ne_zero, ← AlgHom.comp_apply, resA_comp_phi0]
  have := y.2
  simp only [Ideal.primeCompl, ptIdeal, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
    SetLike.mem_coe, RingHom.mem_ker] at this
  simpa [coe_aeval_eq_eval] using this

/-- `O_P → AffQ_x`. -/
noncomputable def phi1 : Loc i (affPt x i) →ₐ[K] LocA hFx hGx hLx :=
  IsLocalization.liftAlgHom (A := K) (P := LocA hFx hGx hLx)
    (M := (ptIdeal i (affPt x i)).primeCompl) (f := phi0 hFx hGx hLx hi) (isUnit_phi0 hFx hGx hLx hi)

theorem phi1_algebraMap (a : MvPolynomial (Aff i) K) :
    phi1 hFx hGx hLx hi (algebraMap _ _ a) = phi0 hFx hGx hLx hi a := by
  simp [phi1, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

theorem phi1_locMap_homog {H : S} {k : ℕ} (hH : H.IsHomogeneous k) :
    phi1 hFx hGx hLx hi (locMap i (affPt x i) H) = wA hFx hGx hLx hi ^ k * toLocA hFx hGx hLx H := by
  rw [locMap, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', phi1_algebraMap,
    phi0_dehom_homog hFx hGx hLx hi hH]

theorem toLocA_F : toLocA hFx hGx hLx F = 0 := by
  simp [toLocA, Ideal.Quotient.eq_zero_iff_mem.mpr (F_mem_affIdeal F G L)]

theorem toLocA_G : toLocA hFx hGx hLx G = 0 := by
  simp [toLocA, Ideal.Quotient.eq_zero_iff_mem.mpr (G_mem_affIdeal F G L)]

theorem toLocA_L : toLocA hFx hGx hLx L = 1 := by
  have : Ideal.Quotient.mk (affIdeal F G L) L = 1 := mk_L
  simp [toLocA, this]

include hF hG in
theorem phi1_span_le : ∀ a ∈ Ideal.span {locMap i (affPt x i) F, locMap i (affPt x i) G},
    phi1 hFx hGx hLx hi a = 0 := by
  have : Ideal.span {locMap i (affPt x i) F, locMap i (affPt x i) G} ≤
      RingHom.ker (phi1 hFx hGx hLx hi) := by
    rw [Ideal.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · simp [phi1_locMap_homog hFx hGx hLx hi hF, toLocA_F]
    · simp [phi1_locMap_homog hFx hGx hLx hi hG, toLocA_G]
  exact fun a ha => this ha

/-- `O_P ⧸ (f, g) → AffQ_x`. -/
noncomputable def phi : Tq i x F G →ₐ[K] LocA hFx hGx hLx :=
  Ideal.Quotient.liftₐ _ (phi1 hFx hGx hLx hi) (phi1_span_le hFx hGx hLx hi hF hG)

theorem phi_mk (z : Loc i (affPt x i)) :
    phi hFx hGx hLx hi hF hG (Ideal.Quotient.mk _ z) = phi1 hFx hGx hLx hi z := rfl

end LocalInv

section LocalEquiv

variable {F G L : MvPolynomial (Fin 3) K} {x : Fin 3 → K}
  (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1)
  {i : Fin 3} (hi : x i ≠ 0) {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
  (hL : L.IsHomogeneous 1)

theorem psi_toLocA (p : S) :
    psi hFx hGx hLx hi hF hG hL (toLocA hFx hGx hLx p) = Ideal.Quotient.mk _ (psi0 hLx hi hL p) := by
  simp only [psi, toLocA, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact psi1_mk hLx hi hF hG hL p

theorem psi_wA : psi hFx hGx hLx hi hF hG hL (wA hFx hGx hLx hi) =
    Ideal.Quotient.mk _ (locMap i (affPt x i) L) := by
  have h := congrArg (psi hFx hGx hLx hi hF hG hL) (wA_mul hFx hGx hLx hi)
  rw [map_mul, map_one, psi_toLocA, psi0_homog hLx hi hL (isHomogeneous_X K i), locMap_X_self,
    pow_one, mul_one] at h
  have hu := congrArg (Ideal.Quotient.mk (Ideal.span {locMap i (affPt x i) F,
    locMap i (affPt x i) G})) (uInv_mul hLx hi hL)
  rw [map_mul, map_one] at hu
  calc psi hFx hGx hLx hi hF hG hL (wA hFx hGx hLx hi)
      = psi hFx hGx hLx hi hF hG hL (wA hFx hGx hLx hi) *
          (Ideal.Quotient.mk _ (uInv hLx hi hL) * Ideal.Quotient.mk _ (locMap i (affPt x i) L)) := by
        rw [hu, mul_one]
    _ = Ideal.Quotient.mk _ (locMap i (affPt x i) L) := by rw [← mul_assoc, h, one_mul]

theorem phi1_uInv_mul_wA : phi1 hFx hGx hLx hi (uInv hLx hi hL) * wA hFx hGx hLx hi = 1 := by
  have h := congrArg (phi1 hFx hGx hLx hi) (uInv_mul hLx hi hL)
  rw [map_mul, map_one, phi1_locMap_homog hFx hGx hLx hi hL, toLocA_L, pow_one, mul_one] at h
  exact h

theorem psi_comp_phi :
    (psi hFx hGx hLx hi hF hG hL).comp (phi hFx hGx hLx hi hF hG) = AlgHom.id K _ := by
  apply Ideal.Quotient.algHom_ext
  apply IsLocalization.algHom_ext (ptIdeal i (affPt x i)).primeCompl
  apply MvPolynomial.algHom_ext
  intro j
  change psi hFx hGx hLx hi hF hG hL (phi1 hFx hGx hLx hi (algebraMap _ _ (X j))) =
    Ideal.Quotient.mk _ (algebraMap _ _ (X j))
  rw [phi1_algebraMap]
  simp only [phi0, aeval_X, map_mul, psi_wA, psi_toLocA]
  rw [psi0_homog hLx hi hL (isHomogeneous_X K j.1), pow_one, ← map_mul, ← mul_assoc,
    mul_comm (locMap i (affPt x i) L), uInv_mul, one_mul, locMap_X_ne i _ j.1 j.2]

theorem phi_comp_psi :
    (phi hFx hGx hLx hi hF hG).comp (psi hFx hGx hLx hi hF hG hL) = AlgHom.id K _ := by
  apply IsLocalization.algHom_ext (ptA hFx hGx hLx).primeCompl
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  change phi hFx hGx hLx hi hF hG (psi hFx hGx hLx hi hF hG hL (toLocA hFx hGx hLx (X j))) =
    toLocA hFx hGx hLx (X j)
  rw [psi_toLocA, phi_mk, psi0_homog hLx hi hL (isHomogeneous_X K j), pow_one, map_mul,
    phi1_locMap_homog hFx hGx hLx hi (isHomogeneous_X K j), pow_one, ← mul_assoc,
    phi1_uInv_mul_wA, one_mul]

/-- **Local identification.** The local ring of `S ⧸ (F, G, L - 1)` at the point `x` is
`K`-isomorphic to `O_P ⧸ (f, g)`, the ring whose length is `I(P; F, G)`. -/
noncomputable def locAEquiv : LocA hFx hGx hLx ≃ₐ[K] Tq i x F G :=
  AlgEquiv.ofAlgHom (psi hFx hGx hLx hi hF hG hL) (phi hFx hGx hLx hi hF hG)
    (psi_comp_phi hFx hGx hLx hi hF hG hL) (phi_comp_psi hFx hGx hLx hi hF hG hL)

include hi hF hG hL in
theorem length_locA :
    Module.length K (LocA hFx hGx hLx) = intMultAt x i F G :=
  (locAEquiv hFx hGx hLx hi hF hG hL).toLinearEquiv.length_eq

end LocalEquiv

/-! ## Target 0: finiteness of the local intersection multiplicity -/

section Target0

theorem isHomogeneous_scaledX (c : K) (i : Fin 3) : (C c * X i : S).IsHomogeneous 1 := by
  simpa using (isHomogeneous_C (Fin 3) c).mul (isHomogeneous_X K i)

variable {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
  (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
include hF0 hG0 hF hG hFG

/-- `length (AffQ)_x ≤ m n`. -/
theorem length_locA_le {L : MvPolynomial (Fin 3) K} (hL : L.IsHomogeneous 1) {x : Fin 3 → K}
    (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1) :
    Module.length K (LocA hFx hGx hLx) ≤ (m * n : ℕ) := by
  have : FiniteDimensional K (AffQ F G L) := finiteDimensional_affQ hF0 hG0 hF hG hFG hL
  have : IsArtinianRing (AffQ F G L) := IsArtinianRing.of_finite K (AffQ F G L)
  have hs := IsArtinianRing.localization_surjective (ptA hFx hGx hLx).primeCompl
    (LocA hFx hGx hLx)
  let f : AffQ F G L →ₗ[K] LocA hFx hGx hLx :=
    (IsScalarTower.toAlgHom K (AffQ F G L) (LocA hFx hGx hLx)).toLinearMap
  have hfs : Function.Surjective f := hs
  have : Module.Finite K (LocA hFx hGx hLx) := Module.Finite.of_surjective f hfs
  rw [Module.length_eq_finrank]
  exact_mod_cast (LinearMap.finrank_le_finrank_of_surjective hfs).trans
    (finrank_affQ_le hF0 hG0 hF hG hFG hL)

/-- `I_x(F, G) ≤ m n` in any chart `i` with `x i ≠ 0` (for `x` on both curves). -/
theorem intMultAt_le_of_mem {x : Fin 3 → K} {i : Fin 3} (hi : x i ≠ 0)
    (hFx : eval x F = 0) (hGx : eval x G = 0) : intMultAt x i F G ≤ (m * n : ℕ) := by
  have hL := isHomogeneous_scaledX (K := K) (x i)⁻¹ i
  have hLx : eval x (C (x i)⁻¹ * X i) = 1 := by simp [hi]
  rw [← length_locA hFx hGx hLx hi hF hG hL]
  exact length_locA_le hF0 hG0 hF hG hFG hL hFx hGx hLx

/-- **Target 0 (quantitative).** For coprime forms `F`, `G` of degrees `m`, `n` over an arbitrary
field, `I(P; F, G) ≤ m n` at every point `P`. -/
theorem intMult_le_mul (P : Projectivization K (Fin 3 → K)) : intMult P F G ≤ (m * n : ℕ) := by
  by_cases h : OnCurve P F ∧ OnCurve P G
  · exact intMultAt_le_of_mem hF0 hG0 hF hG hFG (rep_chartIdx_ne_zero P) h.1 h.2
  · have : intMult P F G = 0 := by
      by_contra h'
      exact h ((intMult_ne_zero_iff P hF hG).mp h')
    rw [this]; exact zero_le

/-- **Target 0.** `I(P; F, G) ≠ ⊤` for coprime forms (any field, any point). -/
theorem intMult_ne_top (P : Projectivization K (Fin 3 → K)) : intMult P F G ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (intMult_le_mul hF0 hG0 hF hG hFG P)

theorem intMult_lt_top (P : Projectivization K (Fin 3 → K)) : intMult P F G < ⊤ :=
  lt_top_iff_ne_top.mpr (intMult_ne_top hF0 hG0 hF hG hFG P)

end Target0

/-! ## Part C1: points of `AffQ` and finiteness of the intersection (any field) -/

section Points

theorem eval_smul_of_isHomogeneous {H : S} {k : ℕ} (hH : H.IsHomogeneous k) (c : K)
    (v : Fin 3 → K) : eval (c • v) H = c ^ k * eval v H := by
  have := aeval_mul_of_isHomogeneous hH c v
  have e : (c • v) = fun j => c * v j := rfl
  rw [e, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact this

variable {F G L : MvPolynomial (Fin 3) K}

/-- The affine points of `V(F) ∩ V(G) ∩ {L = 1}`. -/
def affPts (F G L : MvPolynomial (Fin 3) K) : Set (Fin 3 → K) :=
  {x | eval x F = 0 ∧ eval x G = 0 ∧ eval x L = 1}

theorem ptA_injective {x y : Fin 3 → K} (hFx : eval x F = 0) (hGx : eval x G = 0)
    (hLx : eval x L = 1) (hFy : eval y F = 0) (hGy : eval y G = 0) (hLy : eval y L = 1)
    (h : ptA hFx hGx hLx = ptA hFy hGy hLy) : x = y := by
  funext j
  have hx : Ideal.Quotient.mk (affIdeal F G L) (X j - C (x j)) ∈ ptA hFx hGx hLx := by
    simp [ptA, RingHom.mem_ker, evA_mk]
  rw [h] at hx
  simp only [ptA, RingHom.mem_ker, evA_mk, map_sub, eval_X, eval_C] at hx
  exact (sub_eq_zero.mp hx).symm

/-- The prime ideal of `AffQ` attached to a point of `affPts`. -/
noncomputable def ptSpec (x : affPts F G L) : PrimeSpectrum (AffQ F G L) :=
  ⟨ptA x.2.1 x.2.2.1 x.2.2.2, inferInstance⟩

theorem ptSpec_injective : Function.Injective (ptSpec (F := F) (G := G) (L := L)) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  have := congrArg PrimeSpectrum.asIdeal h
  exact Subtype.ext (ptA_injective _ _ _ _ _ _ this)

variable {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hF : F.IsHomogeneous m)
  (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) (hL : L.IsHomogeneous 1)
include hF0 hG0 hF hG hFG hL

theorem finite_affPts : (affPts F G L).Finite := by
  have : FiniteDimensional K (AffQ F G L) := finiteDimensional_affQ hF0 hG0 hF hG hFG hL
  have : IsArtinianRing (AffQ F G L) := IsArtinianRing.of_finite K (AffQ F G L)
  have : Finite (affPts F G L) := Finite.of_injective _ ptSpec_injective
  exact Set.toFinite _

end Points

/-- The set of intersection points `V(F) ∩ V(G) ⊆ ℙ²(K)`. -/
def isectSet (F G : MvPolynomial (Fin 3) K) : Set (Projectivization K (Fin 3 → K)) :=
  {P | OnCurve P F ∧ OnCurve P G}

section Finiteness

variable {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
  (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
include hF0 hG0 hF hG hFG

/-- **Finiteness of the intersection** (any field): coprime plane curves meet in finitely many
points of `ℙ²(K)`. -/
theorem isectSet_finite : (isectSet F G).Finite := by
  have hcover : isectSet F G ⊆ ⋃ i : Fin 3, {P | P ∈ isectSet F G ∧ P.rep i ≠ 0} := by
    intro P hP
    obtain ⟨i, hi⟩ := exists_ne_zero_coord P.rep_nonzero
    exact Set.mem_iUnion.mpr ⟨i, hP, hi⟩
  refine Set.Finite.subset (Set.finite_iUnion fun i => ?_) hcover
  set f : Projectivization K (Fin 3 → K) → (Fin 3 → K) := fun P => (P.rep i)⁻¹ • P.rep
  refine Set.Finite.of_finite_image (f := f) ((finite_affPts hF0 hG0 hF hG hFG
    (L := X i) (isHomogeneous_X K i)).subset ?_) ?_
  · rintro _ ⟨P, ⟨⟨hPF, hPG⟩, hi⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [f, eval_smul_of_isHomogeneous hF]; rw [show eval P.rep F = 0 from hPF, mul_zero]
    · simp only [f, eval_smul_of_isHomogeneous hG]; rw [show eval P.rep G = 0 from hPG, mul_zero]
    · simp [f, hi]
  · rintro P ⟨-, hP⟩ Q ⟨-, hQ⟩ h
    simp only [f] at h
    rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q,
      Projectivization.mk_eq_mk_iff' K]
    refine ⟨Units.mk0 ((Q.rep i)⁻¹ * P.rep i) (by simp [hP, hQ]), ?_⟩
    change ((Q.rep i)⁻¹ * P.rep i) • Q.rep = P.rep
    rw [mul_comm, mul_smul, ← h, smul_smul, mul_inv_cancel₀ hP, one_smul]

end Finiteness

/-! ## Part C2: `S_d ∩ (F, G, L - 1) = S_d ∩ (F, G)` in large degree -/

section Saturation

variable {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)

include hF hG in
/-- `(F, G)` is a homogeneous ideal. -/
theorem homogeneousComponent_mem_span_pair {c : S} (hc : c ∈ Ideal.span {F, G}) (e : ℕ) :
    homogeneousComponent e c ∈ Ideal.span {F, G} := by
  have h := (span_pair_inf hF hG e).symm ▸
    (show homogeneousComponent e c ∈ dvdPart F e ⊔ dvdPart G e from by
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hc
      rw [map_add, mul_comm a, mul_comm b]
      exact Submodule.add_mem_sup (homogeneousComponent_mul_mem_dvdPart hF a e)
        (homogeneousComponent_mul_mem_dvdPart hG b e))
  exact h.1

variable {L : MvPolynomial (Fin 3) K} (hL : L.IsHomogeneous 1)

include hF hG hL in
/-- The recursion: if a form `p` of degree `d ≥ 1` satisfies `p ≡ c (L - 1) mod (F, G)`, then
`L^k p ∈ (F, G)` for some `k`. -/
theorem exists_L_pow_mul_mem {p c : S} {d : ℕ} (hd : 1 ≤ d) (hp : p.IsHomogeneous d)
    (hpc : p - c * (L - 1) ∈ Ideal.span {F, G}) : ∃ k, L ^ k * p ∈ Ideal.span {F, G} := by
  set I := Ideal.span {F, G}
  have comp : ∀ e, homogeneousComponent e p - homogeneousComponent e (L * c) +
      homogeneousComponent e c ∈ I := by
    intro e
    have := homogeneousComponent_mem_span_pair hF hG hpc e
    rw [show p - c * (L - 1) = p - L * c + c by ring, map_add, map_sub] at this
    exact this
  have hLc : ∀ e, homogeneousComponent (e + 1) (L * c) = L * homogeneousComponent e c := by
    intro e
    rw [homogeneousComponent_mul_of_isHomogeneous hL, if_pos (by omega), Nat.add_sub_cancel]
  have hp_ne : ∀ e, e ≠ d → homogeneousComponent e p = 0 := fun e he =>
    homogeneousComponent_of_mem hp |>.trans (if_neg he)
  have hp_eq : homogeneousComponent d p = p := homogeneousComponent_eq_self hp
  -- components below `d` lie in `I`
  have low : ∀ e, e < d → homogeneousComponent e c ∈ I := by
    intro e
    induction e with
    | zero =>
      intro h0
      have := comp 0
      rw [hp_ne 0 (by omega), homogeneousComponent_mul_of_isHomogeneous hL, if_neg (by omega)]
        at this
      simpa using this
    | succ e ih =>
      intro he
      have := comp (e + 1)
      rw [hp_ne (e + 1) (by omega), hLc, zero_sub] at this
      have h2 := I.mul_mem_left L (ih (by omega))
      have := I.add_mem this h2
      simpa using this
  have top : ∀ k, homogeneousComponent (d + k) c + L ^ k * p ∈ I := by
    intro k
    induction k with
    | zero =>
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have := comp (d' + 1)
      rw [hp_eq, hLc] at this
      have h2 := I.mul_mem_left L (low d' (by omega))
      have := I.add_mem this h2
      convert this using 1
      ring
    | succ k ih =>
      have := comp (d + k + 1)
      rw [hp_ne _ (by omega), hLc, zero_sub] at this
      have h2 := I.mul_mem_left L ih
      have := I.add_mem this h2
      rw [← add_assoc]
      convert this using 1
      ring
  refine ⟨c.totalDegree + 1, ?_⟩
  have := top (c.totalDegree + 1)
  rwa [homogeneousComponent_eq_zero _ _ (by omega), zero_add] at this

end Saturation

/-! ## Part C3 (algebraically closed): `L` a nonzerodivisor on `(S ⧸ (F,G))_e`, `e ≫ 0` -/

section Nullstellensatz

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem homog_mem_idealOfVars_pow {p : S} {e : ℕ} (hp : p.IsHomogeneous e) :
    p ∈ idealOfVars (Fin 3) K ^ e := by
  rw [mem_pow_idealOfVars_iff]
  intro x hx
  have := hp (mem_support_iff.mp hx)
  rw [Finsupp.degree_eq_weight_one]
  exact this.ge

variable {F G L : MvPolynomial (Fin 3) K}

/-- If `F`, `G`, `L` have no common nontrivial zero, `(F, G, L)` contains a power of the
irrelevant ideal. -/
theorem exists_idealOfVars_pow_le
    (hmiss : ∀ v : Fin 3 → K, eval v F = 0 → eval v G = 0 → eval v L = 0 → v = 0) :
    ∃ N, idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, L} := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Ideal.fg_of_isNoetherianRing _)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  rw [idealOfVars, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
  intro v hv
  have h0 : v = 0 := hmiss v
    (by simpa [coe_aeval_eq_eval] using hv F (Ideal.subset_span (by simp)))
    (by simpa [coe_aeval_eq_eval] using hv G (Ideal.subset_span (by simp)))
    (by simpa [coe_aeval_eq_eval] using hv L (Ideal.subset_span (by simp)))
  simp [h0]

end Nullstellensatz

instance finiteDimensional_quotPiece (I : Ideal S) (d : ℕ) :
    FiniteDimensional K (quotPiece I d) := by
  unfold quotPiece; infer_instance

section MulL

variable {F G L : MvPolynomial (Fin 3) K} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
  (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
  (hL : L.IsHomogeneous 1)

include hL in
theorem mulL_maps (e : ℕ) : ∀ z ∈ quotPiece (Ideal.span {F, G}) e,
    LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {F, G}) L) z ∈
      quotPiece (Ideal.span {F, G}) (e + 1) := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨L * p, ?_, ?_⟩
  · have := hL.mul (mem_homogeneousSubmodule _ _ |>.mp hp)
    rw [add_comm] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  · simp

/-- Multiplication by `L : (S ⧸ (F,G))_e → (S ⧸ (F,G))_{e+1}`. -/
noncomputable def mulL (e : ℕ) :
    quotPiece (Ideal.span {F, G}) e →ₗ[K] quotPiece (Ideal.span {F, G}) (e + 1) :=
  (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {F, G}) L)).restrict (mulL_maps hL e)

include hF hG hL in
theorem mulL_surjective {N : ℕ} (hN : idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, L})
    {e : ℕ} (he : N ≤ e + 1) : Function.Surjective (mulL (F := F) (G := G) hL e) := by
  rintro ⟨_, ⟨q, hq, rfl⟩⟩
  have hq' : q.IsHomogeneous (e + 1) := (mem_homogeneousSubmodule _ _).mp hq
  have hqI : q ∈ Ideal.span {F, G, L} :=
    hN (Ideal.pow_le_pow_right he (homog_mem_idealOfVars_pow hq'))
  obtain ⟨a, r, hr, hq_eq⟩ := Ideal.mem_span_insert.mp hqI
  obtain ⟨b, c, hr_eq⟩ : ∃ b c : S, r = b * G + c * L := by
    obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hr
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨b, c, rfl⟩
  have hcomp := congrArg (homogeneousComponent (e + 1)) hq_eq
  rw [homogeneousComponent_eq_self hq', hr_eq, ← add_assoc, map_add, mul_comm c L,
    homogeneousComponent_mul_of_isHomogeneous hL, if_pos (by omega), Nat.add_sub_cancel] at hcomp
  have hmem : homogeneousComponent (e + 1) (a * F + b * G) ∈ Ideal.span {F, G} :=
    homogeneousComponent_mem_span_pair hF hG
      (Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩) _
  refine ⟨⟨Ideal.Quotient.mk _ (homogeneousComponent e c),
    homogeneousComponent e c, (mem_homogeneousSubmodule _ _).mpr
      (homogeneousComponent_isHomogeneous _ _), rfl⟩, ?_⟩
  apply Subtype.ext
  simp only [mulL, LinearMap.restrict_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [← map_mul, Ideal.Quotient.eq, hcomp, show L * homogeneousComponent e c -
    (homogeneousComponent (e + 1) (a * F + b * G) + L * homogeneousComponent e c) =
    -homogeneousComponent (e + 1) (a * F + b * G) by ring]
  exact neg_mem hmem

include hF0 hG0 hF hG hFG hL in
theorem mulL_injective {N : ℕ} (hN : idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, L})
    {e : ℕ} (he : N ≤ e + 1) (he' : m + n ≤ e + 2) :
    Function.Injective (mulL (F := F) (G := G) hL e) := by
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact mulL_surjective hF hG hL hN he
  · rw [graded_finrank_large_sharp hF0 hG0 hF hG hFG he',
      graded_finrank_large_sharp hF0 hG0 hF hG hFG (by omega)]

include hF0 hG0 hF hG hFG hL in
theorem mem_of_L_mul_mem {N : ℕ} (hN : idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, L})
    {e : ℕ} (he : N ≤ e + 1) (he' : m + n ≤ e + 2) {p : S} (hp : p.IsHomogeneous e)
    (hLp : L * p ∈ Ideal.span {F, G}) : p ∈ Ideal.span {F, G} := by
  have hinj := mulL_injective hF0 hG0 hF hG hFG hL hN he he'
  have : (⟨Ideal.Quotient.mk _ p, p, (mem_homogeneousSubmodule _ _).mpr hp, rfl⟩ :
      quotPiece (Ideal.span {F, G}) e) = 0 := by
    apply hinj
    rw [map_zero]
    apply Subtype.ext
    simp only [mulL, LinearMap.restrict_apply, LinearMap.mulLeft_apply, ZeroMemClass.coe_zero]
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hLp
  have h2 := congrArg Subtype.val this
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2

include hF0 hG0 hF hG hFG hL in
theorem mem_of_L_pow_mul_mem {N : ℕ} (hN : idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, L})
    {e : ℕ} (he : N ≤ e + 1) (he' : m + n ≤ e + 2) {p : S} (hp : p.IsHomogeneous e) (k : ℕ)
    (hLp : L ^ k * p ∈ Ideal.span {F, G}) : p ∈ Ideal.span {F, G} := by
  induction k generalizing e p with
  | zero => simpa using hLp
  | succ k ih =>
    have hLp' : L ^ k * (L * p) ∈ Ideal.span {F, G} := by
      rw [← mul_assoc, ← pow_succ]; exact hLp
    have h1 : (L * p).IsHomogeneous (e + 1) := by
      have := hL.mul hp; rwa [add_comm] at this
    have := ih (e := e + 1) (by omega) (by omega) h1 hLp'
    exact mem_of_L_mul_mem hF0 hG0 hF hG hFG hL hN he he' hp this

end MulL

/-! ## Part C4: Artinian decomposition and `dim AffQ = m n` -/

section Artinian

variable {A : Type*} [CommRing A] [Algebra K A] [FiniteDimensional K A]

instance finite_localization_of_fd (p : Ideal A) [p.IsPrime] :
    Module.Finite K (Localization.AtPrime p) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hs := IsArtinianRing.localization_surjective p.primeCompl (Localization.AtPrime p)
  exact Module.Finite.of_surjective
    (IsScalarTower.toAlgHom K A (Localization.AtPrime p)).toLinearMap hs

/-- A finite-dimensional commutative `K`-algebra is the product of its localisations at primes:
`dim A = Σ_𝔭 dim A_𝔭`. -/
theorem finrank_eq_sum_localization [Fintype (PrimeSpectrum A)] :
    finrank K A = ∑ p : PrimeSpectrum A, finrank K (Localization.AtPrime p.asIdeal) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  let e := (PrimeSpectrum.toPiLocalizationEquiv A).restrictScalars K
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]

end Artinian

section DimAffQ

variable [IsAlgClosed K]
variable {F G L : MvPolynomial (Fin 3) K} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
  (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
  (hL : L.IsHomogeneous 1)
  (hmiss : ∀ v : Fin 3 → K, eval v F = 0 → eval v G = 0 → eval v L = 0 → v = 0)
include hF0 hG0 hF hG hFG hL hmiss

/-- In large degree, forms in `(F, G, L - 1)` are already in `(F, G)`. -/
theorem exists_saturation : ∃ D, ∀ d ≥ D, ∀ p : S, p.IsHomogeneous d →
    p ∈ affIdeal F G L → p ∈ Ideal.span {F, G} := by
  obtain ⟨N, hN⟩ := exists_idealOfVars_pow_le hmiss
  refine ⟨N + m + n + 1, fun d hd p hp hpJ => ?_⟩
  obtain ⟨a, r, hr, hpa⟩ := Ideal.mem_span_insert.mp hpJ
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hr
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hpc : p - c * (L - 1) ∈ Ideal.span {F, G} := by
    rw [hpa, show a * F + (b * G + c * (L - 1)) - c * (L - 1) = a * F + b * G by ring]
    exact Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩
  obtain ⟨k, hk⟩ := exists_L_pow_mul_mem hF hG hL (by omega) hp hpc
  exact mem_of_L_pow_mul_mem hF0 hG0 hF hG hFG hL hN (by omega) (by omega) hp k hk

theorem finrank_affPiece_eq : ∃ D, ∀ d ≥ D, finrank K (affPiece F G L d) = m * n := by
  obtain ⟨D, hD⟩ := exists_saturation hF0 hG0 hF hG hFG hL hmiss
  refine ⟨max D (m + n), fun d hd => ?_⟩
  rw [affPiece_eq_map, ← graded_finrank_large_sharp hF0 hG0 hF hG hFG (d := d) (by omega)]
  set f := (Ideal.Quotient.factorₐ K (span_pair_le_affIdeal F G L)).toLinearMap ∘ₗ
    (quotPiece (Ideal.span {F, G}) d).subtype
  have hrange : LinearMap.range f = (quotPiece (Ideal.span {F, G}) d).map
      (Ideal.Quotient.factorₐ K (span_pair_le_affIdeal F G L)).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, ⟨p, hp, rfl⟩⟩ h0
    have hp' : p.IsHomogeneous d := (mem_homogeneousSubmodule _ _).mp hp
    have h1 : Ideal.Quotient.mk (affIdeal F G L) p = 0 := h0
    have h2 := hD d (le_of_max_le_left hd) p hp' (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

theorem finrank_affQ_eq : finrank K (AffQ F G L) = m * n := by
  obtain ⟨D, hD⟩ := finrank_affPiece_eq hF0 hG0 hF hG hFG hL hmiss
  obtain ⟨d₁, hd₁⟩ := exists_affPiece_eq_top hF0 hG0 hF hG hFG hL
  rw [← finrank_top K (AffQ F G L), ← hd₁ (max D d₁) (le_max_right _ _),
    hD _ (le_max_left _ _)]

end DimAffQ

/-! ## Part C5: primes of `AffQ` are points; `dim AffQ = Σ_x I_x` -/

section SumPoints

variable [IsAlgClosed K] {F G L : MvPolynomial (Fin 3) K}

omit [IsAlgClosed K] in
theorem comap_ptA' (x : affPts F G L) :
    Ideal.comap (Ideal.Quotient.mk (affIdeal F G L)) (ptA x.2.1 x.2.2.1 x.2.2.2) =
      vanishingIdeal K {x.1} := by
  ext p
  simp [ptA, RingHom.mem_ker, evA_mk]

theorem ptSpec_surjective [IsArtinianRing (AffQ F G L)] :
    Function.Surjective (ptSpec (F := F) (G := G) (L := L)) := by
  intro 𝔭
  have h𝔭 : 𝔭.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  have hc : (Ideal.comap (Ideal.Quotient.mk (affIdeal F G L)) 𝔭.asIdeal).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hc
  have hJ : ∀ q ∈ affIdeal F G L, eval x q = 0 := by
    intro q hq
    have : q ∈ Ideal.comap (Ideal.Quotient.mk (affIdeal F G L)) 𝔭.asIdeal := by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
    rw [hx, mem_vanishingIdeal_singleton_iff] at this
    simpa [coe_aeval_eq_eval] using this
  have hxF := hJ F (F_mem_affIdeal F G L)
  have hxG := hJ G (G_mem_affIdeal F G L)
  have hxL : eval x L = 1 := by
    have := hJ _ (L_sub_one_mem_affIdeal F G L)
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  refine ⟨⟨x, hxF, hxG, hxL⟩, ?_⟩
  apply PrimeSpectrum.ext
  apply Ideal.comap_injective_of_surjective _ (Ideal.Quotient.mk_surjective (I := affIdeal F G L))
  rw [hx]
  exact comap_ptA' ⟨x, hxF, hxG, hxL⟩

end SumPoints

section SumPoints2

variable {F G L : MvPolynomial (Fin 3) K}

theorem finrank_affQ_eq_sum [IsAlgClosed K] [FiniteDimensional K (AffQ F G L)]
    [Fintype (affPts F G L)] :
    finrank K (AffQ F G L) =
      ∑ x : affPts F G L, finrank K (LocA x.2.1 x.2.2.1 x.2.2.2) := by
  have : IsArtinianRing (AffQ F G L) := IsArtinianRing.of_finite K (AffQ F G L)
  have : Fintype (PrimeSpectrum (AffQ F G L)) := Fintype.ofFinite _
  rw [finrank_eq_sum_localization]
  symm
  exact Fintype.sum_bijective _ ⟨ptSpec_injective, ptSpec_surjective⟩ _ _ fun x => rfl

/-- The local dimension at an affine point is the intersection multiplicity. -/
theorem finrank_locA_eq {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hL : L.IsHomogeneous 1) [FiniteDimensional K (AffQ F G L)] {x : Fin 3 → K}
    (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1) {i : Fin 3} (hi : x i ≠ 0) :
    (finrank K (LocA hFx hGx hLx) : ℕ∞) = intMultAt x i F G := by
  rw [← length_locA hFx hGx hLx hi hF hG hL, Module.length_eq_finrank]

end SumPoints2

/-! ## Part C6: choosing a line missing the intersection; the bijection with `Z` -/

section ChooseLine

theorem exists_t_ne_zero (Z : Finset (Projectivization K (Fin 3 → K))) [Infinite K] :
    ∃ t : K, ∀ P ∈ Z, P.rep 0 + t * P.rep 1 + t ^ 2 * P.rep 2 ≠ 0 := by
  classical
  let q : Projectivization K (Fin 3 → K) → Polynomial K := fun P =>
    Polynomial.C (P.rep 0) + Polynomial.C (P.rep 1) * Polynomial.X +
      Polynomial.C (P.rep 2) * Polynomial.X ^ 2
  have hq : ∀ P, q P ≠ 0 := by
    intro P h
    apply P.rep_nonzero
    funext j
    have h0 := congrArg (fun r => Polynomial.coeff r 0) h
    have h1 := congrArg (fun r => Polynomial.coeff r 1) h
    have h2 := congrArg (fun r => Polynomial.coeff r 2) h
    simp [q, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
    fin_cases j <;> simp [h0, h1, h2]
  have hfin : (⋃ P ∈ Z, {t : K | (q P).IsRoot t}).Finite :=
    Set.Finite.biUnion Z.finite_toSet fun P _ => Polynomial.finite_setOfPred_isRoot (hq P)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t, fun P hP h0 => ht (Set.mem_biUnion hP ?_)⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  rw [← h0]; ring

/-- The linear form `X₀ + t X₁ + t² X₂`. -/
noncomputable def lineT (t : K) : S := X 0 + C t * X 1 + C (t ^ 2) * X 2

theorem lineT_isHomogeneous (t : K) : (lineT t).IsHomogeneous 1 := by
  unfold lineT
  exact ((isHomogeneous_X K 0).add (isHomogeneous_scaledX t 1)).add
    (isHomogeneous_scaledX (t ^ 2) 2)

theorem eval_lineT (t : K) (v : Fin 3 → K) :
    eval v (lineT t) = v 0 + t * v 1 + t ^ 2 * v 2 := by
  simp [lineT]

end ChooseLine

section Bijection

variable {F G L : MvPolynomial (Fin 3) K} {m n : ℕ}
  (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hL : L.IsHomogeneous 1)

include hF in
theorem onCurve_iff_eval_rep (P : Projectivization K (Fin 3 → K)) (c : K) :
    eval (c • P.rep) F = c ^ m * eval P.rep F := eval_smul_of_isHomogeneous hF c P.rep

include hL in
theorem ne_zero_of_eval_eq_one {x : Fin 3 → K} (hLx : eval x L = 1) : x ≠ 0 := by
  rintro rfl
  have : eval (0 : Fin 3 → K) L = 0 := by
    have := eval_smul_of_isHomogeneous hL 0 (0 : Fin 3 → K)
    simpa using this
  rw [hLx] at this; exact one_ne_zero this

include hF hG hL in
theorem mk_mem_isectSet (x : affPts F G L) :
    Projectivization.mk K x.1 (ne_zero_of_eval_eq_one hL x.2.2.2) ∈ isectSet F G :=
  ⟨(onCurve_mk_iff hF _ _).mpr x.2.1, (onCurve_mk_iff hG _ _).mpr x.2.2.1⟩

include hL in
theorem mk_injective_affPts {x y : affPts F G L}
    (h : Projectivization.mk K x.1 (ne_zero_of_eval_eq_one hL x.2.2.2) =
      Projectivization.mk K y.1 (ne_zero_of_eval_eq_one hL y.2.2.2)) : x = y := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  have h1 := eval_smul_of_isHomogeneous hL (c : K) y.1
  rw [hc, x.2.2.2, y.2.2.2, pow_one, mul_one] at h1
  apply Subtype.ext
  rw [← hc, ← h1, one_smul]

include hF hG hL in
theorem exists_affPts_of_mem (P : Projectivization K (Fin 3 → K)) (hP : P ∈ isectSet F G)
    (hLP : eval P.rep L ≠ 0) : ∃ x : affPts F G L,
      Projectivization.mk K x.1 (ne_zero_of_eval_eq_one hL x.2.2.2) = P := by
  set c := (eval P.rep L)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hLP
  refine ⟨⟨c • P.rep, ?_, ?_, ?_⟩, ?_⟩
  · rw [eval_smul_of_isHomogeneous hF, show eval P.rep F = 0 from hP.1, mul_zero]
  · rw [eval_smul_of_isHomogeneous hG, show eval P.rep G = 0 from hP.2, mul_zero]
  · rw [eval_smul_of_isHomogeneous hL, pow_one, inv_mul_cancel₀ hLP]
  · conv_rhs => rw [← Projectivization.mk_rep P]
    rw [Projectivization.mk_eq_mk_iff' K]
    exact ⟨Units.mk0 c hc, rfl⟩

include hF hG hL in
theorem intMult_mk_affPts [FiniteDimensional K (AffQ F G L)] (x : affPts F G L) :
    (intMult (Projectivization.mk K x.1 (ne_zero_of_eval_eq_one hL x.2.2.2)) F G).toNat =
      finrank K (LocA x.2.1 x.2.2.1 x.2.2.2) := by
  obtain ⟨i, hi⟩ := exists_ne_zero_coord (ne_zero_of_eval_eq_one hL x.2.2.2)
  rw [intMult_chart_independent _ hF hG x.1 _ rfl i hi,
    ← finrank_locA_eq hF hG hL x.2.1 x.2.2.1 x.2.2.2 hi, ENat.toNat_natCast]

end Bijection

/-! ## Targets 1–4 -/

section Bezout

variable [IsAlgClosed K] {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
  (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
include hF0 hG0 hF hG hFG

/-- **Sum over the intersection.** For a linear form `L` with no zero on `V(F) ∩ V(G)`, the
dimension of `S ⧸ (F, G, L - 1)` is `Σ_{P ∈ Z} I(P; F, G)`. -/
theorem finrank_affQ_eq_sum_intMult {L : MvPolynomial (Fin 3) K} (hL : L.IsHomogeneous 1)
    (hLZ : ∀ P ∈ isectSet F G, eval P.rep L ≠ 0) :
    finrank K (AffQ F G L) =
      ∑ P ∈ (isectSet_finite hF0 hG0 hF hG hFG).toFinset, (intMult P F G).toNat := by
  have : FiniteDimensional K (AffQ F G L) := finiteDimensional_affQ hF0 hG0 hF hG hFG hL
  have : IsArtinianRing (AffQ F G L) := IsArtinianRing.of_finite K (AffQ F G L)
  have : Finite (affPts F G L) := Finite.of_injective _ ptSpec_injective
  have : Fintype (affPts F G L) := Fintype.ofFinite _
  rw [finrank_affQ_eq_sum, ← Finset.sum_coe_sort (isectSet_finite hF0 hG0 hF hG hFG).toFinset]
  refine Fintype.sum_bijective (fun x => ⟨Projectivization.mk K x.1
      (ne_zero_of_eval_eq_one hL x.2.2.2), (Set.Finite.mem_toFinset _).mpr
      (mk_mem_isectSet hF hG hL x)⟩) ⟨?_, ?_⟩ _ _ ?_
  · intro x y h
    exact mk_injective_affPts hL (congrArg Subtype.val h)
  · rintro ⟨P, hP⟩
    rw [Set.Finite.mem_toFinset] at hP
    obtain ⟨x, hx⟩ := exists_affPts_of_mem hF hG hL P hP (hLZ P hP)
    exact ⟨x, Subtype.ext hx⟩
  · intro x
    exact (intMult_mk_affPts hF hG hL x).symm

/-- A linear form `L` with no zero on the (finite) intersection. -/
theorem exists_line_missing : ∃ L : MvPolynomial (Fin 3) K, L.IsHomogeneous 1 ∧
    (∀ P ∈ isectSet F G, eval P.rep L ≠ 0) ∧
    (∀ v : Fin 3 → K, eval v F = 0 → eval v G = 0 → eval v L = 0 → v = 0) := by
  obtain ⟨t, ht⟩ := exists_t_ne_zero (isectSet_finite hF0 hG0 hF hG hFG).toFinset
  have hZ : ∀ P ∈ isectSet F G, eval P.rep (lineT t) ≠ 0 := fun P hP => by
    rw [eval_lineT]; exact ht P ((Set.Finite.mem_toFinset _).mpr hP)
  refine ⟨lineT t, lineT_isHomogeneous t, hZ, fun v hvF hvG hvL => ?_⟩
  by_contra hv
  have hP : Projectivization.mk K v hv ∈ isectSet F G :=
    ⟨(onCurve_mk_iff hF v hv).mpr hvF, (onCurve_mk_iff hG v hv).mpr hvG⟩
  apply hZ _ hP
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← hc, Units.smul_def, eval_smul_of_isHomogeneous (lineT_isHomogeneous t), hvL, mul_zero]

/-- **Target 3 (`bezout_plane`).** Over an algebraically closed field, two coprime plane curves
of degrees `m`, `n` meet in exactly `m n` points counted with intersection multiplicity:
`Σ_{P ∈ V(F) ∩ V(G)} I(P; F, G) = m n`. -/
theorem bezout_plane :
    ∑ P ∈ (isectSet_finite hF0 hG0 hF hG hFG).toFinset, (intMult P F G).toNat = m * n := by
  obtain ⟨L, hL, hLZ, hmiss⟩ := exists_line_missing hF0 hG0 hF hG hFG
  rw [← finrank_affQ_eq_sum_intMult hF0 hG0 hF hG hFG hL hLZ,
    finrank_affQ_eq hF0 hG0 hF hG hFG hL hmiss]

/-- **Target 2 (`cone_additivity`).** For every `d ≥ m + n - 2`,
`dim (S ⧸ (F, G))_d = Σ_{P ∈ Z} I(P; F, G)`. -/
theorem cone_additivity {d : ℕ} (hd : m + n ≤ d + 2) :
    finrank K (quotPiece (Ideal.span {F, G}) d) =
      ∑ P ∈ (isectSet_finite hF0 hG0 hF hG hFG).toFinset, (intMult P F G).toNat := by
  rw [bezout_plane hF0 hG0 hF hG hFG, graded_finrank_large_sharp hF0 hG0 hF hG hFG hd]

/-- `cone_additivity`, `∃ D` form. -/
theorem cone_additivity' : ∃ D, ∀ d ≥ D, finrank K (quotPiece (Ideal.span {F, G}) d) =
      ∑ P ∈ (isectSet_finite hF0 hG0 hF hG hFG).toFinset, (intMult P F G).toNat :=
  ⟨m + n - 2, fun _ hd => cone_additivity hF0 hG0 hF hG hFG (by omega)⟩

/-- Bézout in `ℕ∞` (no `toNat`), using Target 0. -/
theorem bezout_plane_enat :
    ∑ P ∈ (isectSet_finite hF0 hG0 hF hG hFG).toFinset, intMult P F G = (m * n : ℕ) := by
  rw [← bezout_plane hF0 hG0 hF hG hFG, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  exact (ENat.natCast_toNat (intMult_ne_top hF0 hG0 hF hG hFG P)).symm

/-- **Target 4 (`bezout_plane_distinct`).** All intersections are transversal (`I = 1` at each
point of `Z`) iff `Z` has exactly `m n` points. -/
theorem bezout_plane_distinct :
    (∀ P ∈ isectSet F G, intMult P F G = 1) ↔
      (isectSet_finite hF0 hG0 hF hG hFG).toFinset.card = m * n := by
  set Z := (isectSet_finite hF0 hG0 hF hG hFG).toFinset
  have hB := bezout_plane hF0 hG0 hF hG hFG
  have hpos : ∀ P ∈ Z, 1 ≤ (intMult P F G).toNat := by
    intro P hP
    rw [Set.Finite.mem_toFinset] at hP
    have h1 := one_le_intMult P hF hG hP.1 hP.2
    have h2 := intMult_ne_top hF0 hG0 hF hG hFG P
    have : (1 : ℕ∞) ≤ ((intMult P F G).toNat : ℕ∞) := by rwa [ENat.natCast_toNat h2]
    exact_mod_cast this
  constructor
  · intro h
    rw [← hB, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [h P ((Set.Finite.mem_toFinset _).mp hP)]; rfl
  · intro hcard P hP
    have hPZ : P ∈ Z := (Set.Finite.mem_toFinset _).mpr hP
    have hsum : ∑ Q ∈ Z, ((intMult Q F G).toNat - 1) = 0 := by
      have e := Finset.sum_tsub_distrib (s := Z) (f := fun Q => (intMult Q F G).toNat)
        (g := fun _ => 1) (fun Q hQ => hpos Q hQ)
      rw [e, hB, ← Finset.card_eq_sum_ones, hcard, Nat.sub_self]
    have h0 := (Finset.sum_eq_zero_iff.mp hsum) P hPZ
    have h1 : (intMult P F G).toNat = 1 := by have := hpos P hPZ; omega
    have h2 := intMult_ne_top hF0 hG0 hF hG hFG P
    rw [← ENat.natCast_toNat h2, h1]; rfl

end Bezout

/-! ## Target 1, packaged -/

section Target1

/-- **Target 1 (local piece = local multiplicity).** Let `P = [v]` be a rational point on both
curves and `L` any linear form with `L(v) ≠ 0`; normalise `x = v / L(v)`.  The localisation of
`S ⧸ (F, G, L - 1)` (the `{L ≠ 0}`-chart of the intersection) at `x` is `K`-isomorphic to the
local ring `O_P ⧸ (f, g)` of M1, and its `K`-length is `I(P; F, G)`.  No hypothesis on `K`. -/
theorem local_piece_eq_intMult {F G L : MvPolynomial (Fin 3) K} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hL : L.IsHomogeneous 1)
    (P : Projectivization K (Fin 3 → K)) {x : Fin 3 → K} (hx : x ≠ 0)
    (hP : P = Projectivization.mk K x hx)
    (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1) :
    Module.length K (LocA hFx hGx hLx) = intMult P F G := by
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hx
  rw [length_locA hFx hGx hLx hi hF hG hL, intMult_chart_independent P hF hG x hx hP i hi]

/-- Target 1, `finrank` form (for coprime `F`, `G`, any field). -/
theorem finrank_local_piece_eq_intMult {F G L : MvPolynomial (Fin 3) K} {m n : ℕ}
    (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hFG : IsRelPrime F G) (hL : L.IsHomogeneous 1)
    (P : Projectivization K (Fin 3 → K)) {x : Fin 3 → K} (hx : x ≠ 0)
    (hP : P = Projectivization.mk K x hx)
    (hFx : eval x F = 0) (hGx : eval x G = 0) (hLx : eval x L = 1) :
    (finrank K (LocA hFx hGx hLx) : ℕ∞) = intMult P F G := by
  have : FiniteDimensional K (AffQ F G L) := finiteDimensional_affQ hF0 hG0 hF hG hFG hL
  rw [← local_piece_eq_intMult hF hG hL P hx hP hFx hGx hLx, Module.length_eq_finrank]

/-- Target 1, splitting: over an algebraically closed field, for `L` missing `Z`, the affine ring
`S ⧸ (F,G,L-1)` (≅ `(S ⧸ (F,G))_d` for `d ≫ 0`, see `finrank_affPiece_eq`) is the product of its
local pieces, one for each point of `Z`. -/
theorem affQ_splits [IsAlgClosed K] {F G L : MvPolynomial (Fin 3) K}
    [FiniteDimensional K (AffQ F G L)] [Fintype (affPts F G L)] :
    finrank K (AffQ F G L) = ∑ x : affPts F G L, finrank K (LocA x.2.1 x.2.2.1 x.2.2.2) :=
  finrank_affQ_eq_sum

end Target1

end PaperM
