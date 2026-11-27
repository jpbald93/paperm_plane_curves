import Mathlib

/-!
# The graded count behind Bézout (Paper M, job M2)

`S = K[x₀,x₁,x₂]` (`MvPolynomial (Fin 3) K`), graded by total degree; `S_d` is
`homogeneousSubmodule (Fin 3) K d`.  For an ideal `I` the degree-`d` part of `S ⧸ I` is the concrete
`K`-subspace `quotPiece I d := image of S_d in S ⧸ I` (≅ `S_d ⧸ (I ∩ S_d)`).

Hypotheses on the forms: `F ≠ 0`, `G ≠ 0`, `F.IsHomogeneous m`, `G.IsHomogeneous n`, and
`IsRelPrime F G` ("every common divisor is a unit" = no common factor).  Note that Mathlib's
`IsCoprime F G` (`∃ a b, a F + b G = 1`) is *never* true for forms of positive degree
(`not_isCoprime_of_isHomogeneous`), so it is not the right hypothesis.

Binomial convention: we write `(d + 2 - m).choose 2` (truncated subtraction); this is the paper's
`(d-m+2 choose 2)` with value `0` whenever `d - m + 2 < 2`.
-/

open MvPolynomial Module

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

instance finiteDimensional_homogeneousSubmodule (d : ℕ) :
    FiniteDimensional K (homogeneousSubmodule (Fin 3) K d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) K d)

/-! ## Target 1: `dim S_d = (d+2 choose 2)` -/

theorem finrank_homogeneousSubmodule (d : ℕ) :
    finrank K (homogeneousSubmodule (Fin 3) K d) = (d + 2).choose 2 := by
  classical
  have hs : {x : Fin 3 →₀ ℕ | x.degree = d} =
      (((Finset.univ : Finset (Fin 3)).finsuppAntidiag d : Finset (Fin 3 →₀ ℕ)) :
        Set (Fin 3 →₀ ℕ)) := by
    ext x; simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, hs, Module.finrank_finsupp_self,
]
  simp only [Finset.coe_sort_coe, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  rw [show 3 + d - 1 = d + 2 by omega]
  exact Nat.choose_symm_add

/-! ## Graded multiplication -/

section graded
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coe_decompose_eq (a : S) (i : ℕ) :
    ((DirectSum.decompose (homogeneousSubmodule (Fin 3) K) a i : S)) = homogeneousComponent i a :=
  decomposition.decompose'_apply a i

/-- The degree-`d` component of `H * a`, for `H` a form of degree `k`. -/
theorem homogeneousComponent_mul_of_isHomogeneous {H : S} {k : ℕ} (hH : H.IsHomogeneous k)
    (a : S) (d : ℕ) :
    homogeneousComponent d (H * a) = if k ≤ d then H * homogeneousComponent (d - k) a else 0 := by
  have := DirectSum.coe_decompose_mul_of_left_mem (𝒜 := homogeneousSubmodule (Fin 3) K)
    (a := H) (b := a) d (i := k) hH
  rw [coe_decompose_eq, coe_decompose_eq] at this
  exact this

end graded

/-- `IsCoprime` is the wrong hypothesis: it fails for forms of positive degree. -/
theorem not_isCoprime_of_isHomogeneous {F G : S} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) : ¬ IsCoprime F G := by
  rintro ⟨a, b, h⟩
  have h0 := congrArg (homogeneousComponent 0) h
  rw [map_add, mul_comm a, mul_comm b, homogeneousComponent_mul_of_isHomogeneous hF,
    homogeneousComponent_mul_of_isHomogeneous hG, if_neg (by omega), if_neg (by omega),
    homogeneousComponent_eq_self (isHomogeneous_one _ _), add_zero] at h0
  exact zero_ne_one h0

/-! ## Forms divisible by `H` -/

/-- `(H) ∩ S_d`: the degree-`d` forms divisible by `H`. -/
noncomputable def dvdPart (H : S) (d : ℕ) : Submodule K S :=
  (Ideal.span {H}).restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d

theorem mem_dvdPart {H p : S} {d : ℕ} : p ∈ dvdPart H d ↔ H ∣ p ∧ p.IsHomogeneous d := by
  simp [dvdPart, Ideal.mem_span_singleton]

instance (H : S) (d : ℕ) : FiniteDimensional K (dvdPart H d) :=
  Submodule.finiteDimensional_of_le inf_le_right

theorem homogeneousComponent_mul_mem_dvdPart {H : S} {k : ℕ} (hH : H.IsHomogeneous k)
    (a : S) (d : ℕ) : homogeneousComponent d (H * a) ∈ dvdPart H d := by
  refine mem_dvdPart.mpr ⟨?_, homogeneousComponent_isHomogeneous _ _⟩
  rw [homogeneousComponent_mul_of_isHomogeneous hH]
  split_ifs
  · exact dvd_mul_right _ _
  · exact dvd_zero _

/-- Target 2 (first half): multiplication by a nonzero `F` is injective on `S`. -/
theorem mul_left_injective_of_ne_zero {F : S} (hF : F ≠ 0) : Function.Injective (F * ·) :=
  fun _ _ h => mul_left_cancel₀ hF h

/-- `(H) ∩ S_d = H · S_{d-k}` for `k ≤ d`. -/
theorem dvdPart_eq_map {H : S} {k d : ℕ} (hH : H.IsHomogeneous k) (hkd : k ≤ d) :
    dvdPart H d = (homogeneousSubmodule (Fin 3) K (d - k)).map (LinearMap.mulLeft K H) := by
  ext p
  simp only [mem_dvdPart, Submodule.mem_map, LinearMap.mulLeft_apply, mem_homogeneousSubmodule]
  constructor
  · rintro ⟨⟨c, rfl⟩, hp⟩
    refine ⟨homogeneousComponent (d - k) c, homogeneousComponent_isHomogeneous _ _, ?_⟩
    have := homogeneousComponent_mul_of_isHomogeneous hH c d
    rw [if_pos hkd, homogeneousComponent_eq_self hp] at this
    exact this.symm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨dvd_mul_right H a, (show k + (d - k) = d by omega) ▸ hH.mul ha⟩

theorem dvdPart_eq_bot {H : S} {k d : ℕ} (hH : H.IsHomogeneous k) (hdk : d < k) :
    dvdPart H d = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  obtain ⟨⟨c, rfl⟩, hp⟩ := mem_dvdPart.mp hp
  have := homogeneousComponent_mul_of_isHomogeneous hH c d
  rw [if_neg (by omega), homogeneousComponent_eq_self hp] at this
  simp [this]

theorem finrank_dvdPart {H : S} {k : ℕ} (hH0 : H ≠ 0) (hH : H.IsHomogeneous k) (d : ℕ) :
    finrank K (dvdPart H d) = (d + 2 - k).choose 2 := by
  by_cases hkd : k ≤ d
  · rw [dvdPart_eq_map hH hkd, ← (Submodule.equivMapOfInjective (LinearMap.mulLeft K H)
      (mul_left_injective_of_ne_zero hH0) _).finrank_eq, finrank_homogeneousSubmodule]
    congr 1; omega
  · rw [dvdPart_eq_bot hH (by omega), finrank_bot, Nat.choose_eq_zero_of_lt (by omega)]

/-! ## Target 3: the coprimality step -/

/-- If `F` and `G` have no common factor and `G h ∈ (F)`, then `h ∈ (F)`. -/
theorem mem_span_of_mul_mem {F G : S} (hFG : IsRelPrime F G) {h : S}
    (hGh : G * h ∈ Ideal.span {F}) : h ∈ Ideal.span {F} := by
  rw [Ideal.mem_span_singleton] at hGh ⊢
  exact hFG.dvd_of_dvd_mul_left hGh

/-- `G` is a nonzerodivisor on `S ⧸ (F)`. -/
theorem mul_injective_quotient {F G : S} (hFG : IsRelPrime F G) :
    Function.Injective (fun x : S ⧸ Ideal.span {F} => Ideal.Quotient.mk _ G * x) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [← map_mul] at hxy
  rw [Ideal.Quotient.eq] at hxy ⊢
  exact mem_span_of_mul_mem hFG (by rw [mul_sub]; exact hxy)

theorem dvdPart_inf {F G : S} (hFG : IsRelPrime F G) (d : ℕ) :
    dvdPart F d ⊓ dvdPart G d = dvdPart (F * G) d := by
  ext p
  simp only [Submodule.mem_inf, mem_dvdPart]
  constructor
  · rintro ⟨⟨h1, hp⟩, h2, -⟩
    exact ⟨hFG.mul_dvd h1 h2, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨dvd_trans (dvd_mul_right F G) h, hp⟩, dvd_trans (dvd_mul_left G F) h, hp⟩

/-- `(F, G) ∩ S_d = (F) ∩ S_d + (G) ∩ S_d` for forms `F`, `G`. -/
theorem span_pair_inf {F G : S} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (d : ℕ) :
    (Ideal.span {F, G}).restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d =
      dvdPart F d ⊔ dvdPart G d := by
  apply le_antisymm
  · rintro p ⟨hpI, hp⟩
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hpI
    rw [← homogeneousComponent_eq_self (show (a * F + b * G).IsHomogeneous d from hp), map_add,
      mul_comm a, mul_comm b]
    exact Submodule.add_mem_sup (homogeneousComponent_mul_mem_dvdPart hF a d)
      (homogeneousComponent_mul_mem_dvdPart hG b d)
  · apply sup_le
    · intro p hp
      obtain ⟨⟨c, rfl⟩, hp⟩ := mem_dvdPart.mp hp
      exact ⟨Ideal.mul_mem_right c _ (Ideal.subset_span (by simp)), hp⟩
    · intro p hp
      obtain ⟨⟨c, rfl⟩, hp⟩ := mem_dvdPart.mp hp
      exact ⟨Ideal.mul_mem_right c _ (Ideal.subset_span (by simp)), hp⟩

/-! ## Degree-`d` part of a quotient -/

/-- The degree-`d` part `(S ⧸ I)_d`: the image of `S_d` in `S ⧸ I`. -/
noncomputable def quotPiece (I : Ideal S) (d : ℕ) : Submodule K (S ⧸ I) :=
  (homogeneousSubmodule (Fin 3) K d).map (Ideal.Quotient.mkₐ K I).toLinearMap

theorem finrank_quotPiece_add (I : Ideal S) (d : ℕ) :
    finrank K (quotPiece I d) +
      finrank K ↥(I.restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d) = (d + 2).choose 2 := by
  set f := (Ideal.Quotient.mkₐ K I).toLinearMap ∘ₗ (homogeneousSubmodule (Fin 3) K d).subtype
  have h1 : LinearMap.range f = quotPiece I d := by
    simp [f, LinearMap.range_comp, quotPiece]
  have h2 : LinearMap.ker f = (I.restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d).comap
      (homogeneousSubmodule (Fin 3) K d).subtype := by
    ext x
    simp [f, Ideal.Quotient.eq_zero_iff_mem]
  rw [← finrank_homogeneousSubmodule (K := K) d, ← LinearMap.finrank_range_add_finrank_ker f, h1,
    h2, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq]

/-! ## Target 2 (second half): `S_d / F·S_{d-m}` -/

theorem finrank_quotPiece_span_singleton_add {F : S} {m : ℕ} (hF0 : F ≠ 0)
    (hF : F.IsHomogeneous m) (d : ℕ) :
    finrank K (quotPiece (Ideal.span {F}) d) + (d + 2 - m).choose 2 = (d + 2).choose 2 := by
  rw [← finrank_dvdPart hF0 hF d]
  exact finrank_quotPiece_add _ d

theorem finrank_quotPiece_span_singleton {F : S} {m : ℕ} (hF0 : F ≠ 0)
    (hF : F.IsHomogeneous m) {d : ℕ} (hd : m ≤ d) :
    finrank K (quotPiece (Ideal.span {F}) d) = (d + 2).choose 2 - (d - m + 2).choose 2 := by
  have := finrank_quotPiece_span_singleton_add hF0 hF d
  rw [show d - m + 2 = d + 2 - m by omega]
  omega

/-- Target 2, literally: `dim (S_d ⧸ F·S_{d-m}) = C(d+2,2) - C(d-m+2,2)` for `d ≥ m`. -/
theorem finrank_homogeneous_quot_mul {F : S} {m : ℕ} (hF0 : F ≠ 0)
    (hF : F.IsHomogeneous m) {d : ℕ} (hd : m ≤ d) :
    finrank K (homogeneousSubmodule (Fin 3) K d ⧸
      ((homogeneousSubmodule (Fin 3) K (d - m)).map (LinearMap.mulLeft K F)).comap
        (homogeneousSubmodule (Fin 3) K d).subtype) =
      (d + 2).choose 2 - (d - m + 2).choose 2 := by
  have hle : (homogeneousSubmodule (Fin 3) K (d - m)).map (LinearMap.mulLeft K F) ≤
      homogeneousSubmodule (Fin 3) K d := dvdPart_eq_map hF hd ▸ inf_le_right
  have h := Submodule.finrank_quotient_add_finrank
    (((homogeneousSubmodule (Fin 3) K (d - m)).map (LinearMap.mulLeft K F)).comap
      (homogeneousSubmodule (Fin 3) K d).subtype)
  have h2 : finrank K ((homogeneousSubmodule (Fin 3) K (d - m)).map (LinearMap.mulLeft K F)) =
      (d + 2 - m).choose 2 := by
    rw [← dvdPart_eq_map hF hd, finrank_dvdPart hF0 hF]
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, h2, finrank_homogeneousSubmodule] at h
  rw [show d - m + 2 = d + 2 - m by omega]
  omega

/-! ## Target 4: the Hilbert function of `S ⧸ (F, G)` -/

/-- Additive (subtraction-free) form of the count. -/
theorem graded_finrank_add {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) (d : ℕ) :
    finrank K (quotPiece (Ideal.span {F, G}) d) + (d + 2 - m).choose 2 + (d + 2 - n).choose 2 =
      (d + 2).choose 2 + (d + 2 - m - n).choose 2 := by
  have h1 := finrank_quotPiece_add (Ideal.span {F, G}) d
  rw [span_pair_inf hF hG] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (dvdPart F d) (dvdPart G d)
  rw [dvdPart_inf hFG, finrank_dvdPart hF0 hF, finrank_dvdPart hG0 hG,
    finrank_dvdPart (mul_ne_zero hF0 hG0) (hF.mul hG)] at h2
  rw [show d + 2 - m - n = d + 2 - (m + n) by omega]
  omega

/-- Target 4: `dim (S ⧸ (F,G))_d = C(d+2,2) - C(d-m+2,2) - C(d-n+2,2) + C(d-m-n+2,2)` (over `ℤ`). -/
theorem graded_finrank {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) (d : ℕ) :
    (finrank K (quotPiece (Ideal.span {F, G}) d) : ℤ) =
      (d + 2).choose 2 - (d + 2 - m).choose 2 - (d + 2 - n).choose 2 +
        (d + 2 - m - n).choose 2 := by
  have := graded_finrank_add hF0 hG0 hF hG hFG d
  omega

/-- Target 4, stated in `ℕ` (the order of operations avoids truncation). -/
theorem graded_finrank_nat {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) (d : ℕ) :
    finrank K (quotPiece (Ideal.span {F, G}) d) =
      (d + 2).choose 2 + (d + 2 - m - n).choose 2 - (d + 2 - m).choose 2 -
        (d + 2 - n).choose 2 := by
  have := graded_finrank_add hF0 hG0 hF hG hFG d
  omega

/-! ## Target 5: Bézout number -/

theorem choose_two_identity (t m n : ℕ) :
    (t + m + n).choose 2 + t.choose 2 = (t + n).choose 2 + (t + m).choose 2 + m * n := by
  have h : (((t + m + n).choose 2 + t.choose 2 : ℕ) : ℚ) =
      (((t + n).choose 2 + (t + m).choose 2 + m * n : ℕ) : ℚ) := by
    push_cast
    simp only [Nat.cast_choose_two]
    push_cast
    ring
  exact_mod_cast h

/-- Sharp form: `dim (S ⧸ (F,G))_d = m n` as soon as `d ≥ m + n - 2`. -/
theorem graded_finrank_large_sharp {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) {d : ℕ}
    (hd : m + n ≤ d + 2) :
    finrank K (quotPiece (Ideal.span {F, G}) d) = m * n := by
  have h := graded_finrank_add hF0 hG0 hF hG hFG d
  obtain ⟨t, ht⟩ : ∃ t, d + 2 = t + m + n := ⟨d + 2 - m - n, by omega⟩
  have e3 : d + 2 - m - n = t := by omega
  have e1 : d + 2 - m = t + n := by omega
  have e2 : d + 2 - n = t + m := by omega
  rw [e3, e1, e2, ht, choose_two_identity] at h
  omega

/-- Target 5 (as stated in the brief): for `d ≥ m + n - 1`, `dim (S ⧸ (F,G))_d = m n`. -/
theorem graded_finrank_large {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) {d : ℕ}
    (hd : m + n ≤ d + 1) :
    finrank K (quotPiece (Ideal.span {F, G}) d) = m * n :=
  graded_finrank_large_sharp hF0 hG0 hF hG hFG (by omega)

/-- The bound `d ≥ m + n - 2` is sharp: at `d = m + n - 3` the dimension is `m n - 1`. -/
theorem graded_finrank_boundary {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {d : ℕ} (hd : d + 3 = m + n) :
    finrank K (quotPiece (Ideal.span {F, G}) d) + 1 = m * n := by
  have h := graded_finrank_add hF0 hG0 hF hG hFG d
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have e3 : d + 2 - (a + 1) - (b + 1) = 0 := by omega
  have e1 : d + 2 - (a + 1) = b := by omega
  have e2 : d + 2 - (b + 1) = a := by omega
  have ht : d + 2 = a + (b + 1) := by omega
  rw [e3, e1, e2, ht] at h
  have hc := choose_two_identity 0 a (b + 1)
  have hb : (b + 1).choose 2 = b.choose 2 + b := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  simp only [zero_add, Nat.choose_zero_succ, add_zero] at hc h
  nlinarith [hc, hb, h]

/-! ## Target 6: the form the paper quotes -/

/-- **Bézout count.** For coprime plane forms `F`, `G` of degrees `m`, `n`, the Hilbert function of
`S ⧸ (F, G)` is eventually the Bézout number `m * n` (from `D = m + n - 2` on). -/
theorem bezout_number {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) :
    ∃ D, ∀ d ≥ D, finrank K (quotPiece (Ideal.span {F, G}) d) = m * n :=
  ⟨m + n - 2, fun _ hd => graded_finrank_large_sharp hF0 hG0 hF hG hFG (by omega)⟩

end PaperM
