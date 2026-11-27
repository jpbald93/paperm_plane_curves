import Mathlib
import PaperM.Mult
import PaperM.Graded
import PaperM.Defs
import PaperM.Bridge
import PaperM.Noether

/-!
# Paper M, job M4R — the reduced case: `I_Γ = (F, G)`, separators, Cayley–Bacharach

`S = K[X₀,X₁,X₂]`.  `F`, `G` coprime forms of degrees `m`, `n` meeting in `m n` distinct points
`Γ = {P i}` (`MeetInDistinctPoints`).  M4's `afbg_reduced_statement` gives `I_Γ = (F, G)`.

* Target 1 (`mem_of_linear_mul_mem_red`, `isSMulRegular_mk_linear`): a linear form not vanishing at any
  `P i` is a nonzerodivisor on `S ⧸ (F, G)` (`avoiding_line_exists` provides one).
* Target 2 (`vanishingIdeal_eq_span`): `I_Γ(d) = (F, G)_d` for every `d`.
* Target 4 (`cayleyBacharach_distinct`): derived **without** the socle lemma (D4).  The key step is
  the elementary Koszul lemma `mem_span_of_two_linear_mul_mem`: if `M₁`, `M₂` are non-proportional
  linear forms, `M₁ Y, M₂ Y ∈ (F, G)` and `deg Y ≤ m + n - 3`, then `Y ∈ (F, G)`.  Take `M₁`, `M₂`
  through `P j`; `M_k Y` vanishes on `Γ`, so lies in `(F, G)`, so `Y ∈ (F, G)`, so `Y(P j) = 0`.
* Target 3 (`exists_separator`, `not_isSeparator`): separators exist in degree `m + n - 2`
  (dimension count), not in degree `≤ m + n - 3` (Target 4).
-/

open MvPolynomial Module

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-! ## Target 1: a line avoiding the intersection is a nonzerodivisor on `S ⧸ (F, G)` -/

section NZD

/-- A linear form not vanishing at any of finitely many given points (`K` infinite). -/
theorem avoiding_line_exists [Infinite K] {N : ℕ} (P : Fin N → Fin 3 → K) (hP : ∀ i, P i ≠ 0) :
    ∃ L : S, L.IsHomogeneous 1 ∧ ∀ i, eval (P i) L ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := exists_t_ne_zero (Finset.univ.image fun i => Projectivization.mk K (P i) (hP i))
  refine ⟨lineT t, lineT_isHomogeneous t, fun i h0 => ?_⟩
  have h := ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [← eval_lineT] at h
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (P i) (hP i)
  rw [← ha, Units.smul_def, eval_smul_of_isHomogeneous (lineT_isHomogeneous t), h0, mul_zero] at h
  exact h rfl

variable [IsAlgClosed K]

/-- **Target 1, general form.** `F`, `G` coprime forms; `L` a form (of any degree) with no zero on
`V(F) ∩ V(G)`.  Then `L` is a nonzerodivisor modulo `(F, G)`: `L p ∈ (F, G) ⇒ p ∈ (F, G)`, for
every polynomial `p`.  (Via AF+BG: each homogeneous component of `p` satisfies Noether's
conditions with `C = L`.)  No reducedness needed. -/
theorem mem_of_homog_mul_mem {F G L p : S} {m n k : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hL : L.IsHomogeneous k) (hLv : ∀ v, IsCommonZero F G v → eval v L ≠ 0)
    (hp : L * p ∈ Ideal.span {F, G}) : p ∈ Ideal.span {F, G} := by
  rw [← sum_homogeneousComponent p]
  refine Ideal.sum_mem _ fun e _ => ?_
  apply mem_span_of_noether hF0 hG0 hF hG hFG
  intro v hv
  refine ⟨L, k, hL, hLv v hv, ?_⟩
  have := homogeneousComponent_mem_span_pair hF hG hp (k + e)
  rwa [homogeneousComponent_mul_of_isHomogeneous hL, if_pos (by omega),
    Nat.add_sub_cancel_left] at this

/-- A common zero of `F`, `G` is a multiple of one of the `m n` distinct points. -/
theorem commonZero_eq_smul {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) {v : Fin 3 → K}
    (hv : IsCommonZero F G v) : ∃ i, ∃ a : K, a ≠ 0 ∧ v = a • P i := by
  obtain ⟨-, hall⟩ := meetInDistinct_spec hF0 hG0 hF hG hFG hP
  obtain ⟨i, hi⟩ := hall _ ⟨(onCurve_mk_iff hF v hv.1).mpr hv.2.1,
    (onCurve_mk_iff hG v hv.1).mpr hv.2.2⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hi
  refine ⟨i, a, ?_, ha.symm⟩
  rintro rfl
  rw [zero_smul] at ha
  exact hv.1 ha.symm

/-- **Target 1, reduced setting.** If `F`, `G` meet in the `m n` distinct points `P i` and the
form `L` vanishes at none of them, `L` is a nonzerodivisor modulo `(F, G)`. -/
theorem mem_of_linear_mul_mem_red {F G L p : S} {m n k : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P)
    (hL : L.IsHomogeneous k) (hLP : ∀ i, eval (P i) L ≠ 0)
    (hp : L * p ∈ Ideal.span {F, G}) : p ∈ Ideal.span {F, G} := by
  refine mem_of_homog_mul_mem hF0 hG0 hF hG hFG hL (fun v hv => ?_) hp
  obtain ⟨i, a, ha, rfl⟩ := commonZero_eq_smul hF0 hG0 hF hG hFG hP hv
  rw [eval_smul_of_isHomogeneous hL]
  exact mul_ne_zero (pow_ne_zero _ ha) (hLP i)

/-- Target 1 as a statement about the ring `A = S ⧸ (F, G)`: the class of `L` is a
nonzerodivisor. -/
theorem mk_mem_nonZeroDivisors {F G L : S} {m n k : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P)
    (hL : L.IsHomogeneous k) (hLP : ∀ i, eval (P i) L ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {F, G}) L ∈ nonZeroDivisors (S ⧸ Ideal.span {F, G}) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact mem_of_linear_mul_mem_red hF0 hG0 hF hG hFG hP hL hLP hx

/-- A nonzerodivisor line exists. -/
theorem exists_nonZeroDivisor_line {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) :
    ∃ L : S, L.IsHomogeneous 1 ∧ (∀ i, eval (P i) L ≠ 0) ∧
      Ideal.Quotient.mk (Ideal.span {F, G}) L ∈ nonZeroDivisors (S ⧸ Ideal.span {F, G}) := by
  obtain ⟨L, hL, hLP⟩ := avoiding_line_exists P hP.1.1
  exact ⟨L, hL, hLP, mk_mem_nonZeroDivisors hF0 hG0 hF hG hFG hP hL hLP⟩

end NZD

/-! ## Target 2: the vanishing ideal of `Γ` is `(F, G)`, degree by degree -/

section Vanishing

theorem eval_eq_zero_of_mem_span_red {F G : S} {v : Fin 3 → K} (hF : eval v F = 0)
    (hG : eval v G = 0) {H : S} (hH : H ∈ Ideal.span {F, G}) : eval v H = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hH
  simp [hF, hG]

variable [IsAlgClosed K]

/-- **Target 2 (`vanishingIdeal_eq_span`, D8).** In every degree `d`, the forms vanishing on
`Γ = {P i}` are exactly the degree-`d` part of `(F, G)`. -/
theorem vanishingIdeal_eq_span {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (d : ℕ) :
    formsThrough (Set.range P) d =
      (Ideal.span {F, G}).restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d := by
  ext H
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, mem_homogeneousSubmodule]
  constructor
  · rintro ⟨hH, hvan⟩
    exact ⟨afbg_reduced_statement F G H m n d P hF0 hG0 hF hG hFG hP hH
      (fun i => hvan _ ⟨i, rfl⟩), hH⟩
  · rintro ⟨hmem, hH⟩
    refine ⟨hH, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact eval_eq_zero_of_mem_span_red (hP.2 i).1 (hP.2 i).2 hmem

/-- Hilbert function of `Γ`: `dim I_Γ(d) + dim (S ⧸ (F, G))_d = C(d+2, 2)`. -/
theorem finrank_formsThrough_add {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (d : ℕ) :
    finrank K (formsThrough (Set.range P) d) +
      finrank K (quotPiece (Ideal.span {F, G}) d) = (d + 2).choose 2 := by
  rw [vanishingIdeal_eq_span hF0 hG0 hF hG hFG hP d, add_comm]
  exact finrank_quotPiece_add _ d

end Vanishing

/-! ## The Koszul lemma (replaces the socle lemma D4) -/

section Koszul

/-- A nonzero linear form is prime in `S`. -/
theorem prime_of_isHomogeneous_one {M : S} (hM : M.IsHomogeneous 1) (hM0 : M ≠ 0) : Prime M := by
  apply Irreducible.prime
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨r, hr, hMr⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
    have := hM.inj_right (hMr ▸ isHomogeneous_C (Fin 3) r) hM0
    omega
  · have ha0 : a ≠ 0 := by rintro rfl; exact hM0 (by simp [hab])
    have hb0 : b ≠ 0 := by rintro rfl; exact hM0 (by simp [hab])
    have hdeg := totalDegree_mul_of_isDomain ha0 hb0
    rw [← hab, hM.totalDegree hM0] at hdeg
    have unit_of : ∀ c : S, c ≠ 0 → c.totalDegree = 0 → IsUnit c := fun c hc0 hc => by
      rw [totalDegree_eq_zero_iff_eq_C] at hc
      rw [hc] at hc0 ⊢
      exact (Ne.isUnit (by rintro h; rw [h, map_zero] at hc0; exact hc0 rfl)).map C
    rcases Nat.eq_zero_or_pos a.totalDegree with h | h
    · exact Or.inl (unit_of a ha0 h)
    · exact Or.inr (unit_of b hb0 (by omega))

/-- A form of degree `< n` divisible by a nonzero form of degree `n` is zero. -/
theorem eq_zero_of_dvd_of_lt_red {G Q : S} {n e : ℕ} (hG : G.IsHomogeneous n) (hG0 : G ≠ 0)
    (hQ : Q.IsHomogeneous e) (he : e < n) (hdvd : G ∣ Q) : Q = 0 := by
  by_contra hQ0
  obtain ⟨h, rfl⟩ := hdvd
  have hh0 : h ≠ 0 := by rintro rfl; exact hQ0 (mul_zero _)
  have := totalDegree_mul_of_isDomain hG0 hh0
  rw [hQ.totalDegree hQ0, hG.totalDegree hG0] at this
  omega

/-- Homogeneous cofactors, with the product `M * A` homogeneous of degree `l + 1 - m` whatever
the truncation. -/
theorem isHomogeneous_mul_cofactor {M A : S} {m l : ℕ} (hM : M.IsHomogeneous 1)
    (hA : A.IsHomogeneous (l - m)) (hA0 : l < m → A = 0) :
    (M * A).IsHomogeneous (l + 1 - m) := by
  by_cases hl : l < m
  · rw [hA0 hl, mul_zero]; exact isHomogeneous_zero _ _ _
  · have := hM.mul hA
    rwa [show 1 + (l - m) = l + 1 - m by omega] at this

/-- **Koszul lemma.** `F`, `G` coprime forms of degrees `m`, `n`; `M₁`, `M₂` linear forms with
`M₁ ∤ M₂`; `Y` a form of degree `s` with `s + 3 ≤ m + n`.  If `M₁ Y` and `M₂ Y` lie in `(F, G)`,
then so does `Y`.  (Any field.) -/
theorem mem_span_of_two_linear_mul_mem {F G M₁ M₂ Y : S} {m n s : ℕ}
    (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hM₁ : M₁.IsHomogeneous 1) (hM₂ : M₂.IsHomogeneous 1) (hM₁0 : M₁ ≠ 0) (h12 : ¬ M₁ ∣ M₂)
    (hY : Y.IsHomogeneous s) (hs : s + 3 ≤ m + n)
    (h1 : M₁ * Y ∈ Ideal.span {F, G}) (h2 : M₂ * Y ∈ Ideal.span {F, G}) :
    Y ∈ Ideal.span {F, G} := by
  by_cases hn : n = 0
  · -- `G` is a nonzero constant
    subst hn
    have hGc : G = C (coeff 0 G) := by
      rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_zero_iff_isHomogeneous]; exact hG
    have hc : coeff 0 G ≠ 0 := by intro h; rw [h, map_zero] at hGc; exact hG0 hGc
    have : Y = (C (coeff 0 G)⁻¹ * Y) * G := by
      rw [hGc, coeff_C, if_pos rfl, mul_assoc, mul_comm Y, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hc, map_one, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := exists_homog_cofactors hF hG (hM₁.mul hY) h1
  obtain ⟨c, d, hc, hd, hc0, hd0, hcd⟩ := exists_homog_cofactors hF hG (hM₂.mul hY) h2
  have hrel : (M₂ * a - M₁ * c) * F = (M₁ * d - M₂ * b) * G := by
    linear_combination M₁ * hcd - M₂ * hab
  have hQ : (M₂ * a - M₁ * c).IsHomogeneous (1 + s + 1 - m) :=
    (isHomogeneous_mul_cofactor hM₂ ha ha0).sub (isHomogeneous_mul_cofactor hM₁ hc hc0)
  have hdvd : G ∣ (M₂ * a - M₁ * c) :=
    hFG.symm.dvd_of_dvd_mul_right ⟨_, by rw [hrel, mul_comm]⟩
  have hQ0 := eq_zero_of_dvd_of_lt_red hG hG0 hQ (by omega) hdvd
  have hR0 : M₁ * d - M₂ * b = 0 := by
    rw [hQ0, zero_mul] at hrel
    exact (mul_eq_zero.mp hrel.symm).resolve_right hG0
  have hp := prime_of_isHomogeneous_one hM₁ hM₁0
  have hda : M₁ ∣ a := by
    refine (hp.dvd_or_dvd ⟨c, by linear_combination hQ0⟩).resolve_left h12
  have hdb : M₁ ∣ b := by
    refine (hp.dvd_or_dvd ⟨d, by linear_combination -hR0⟩).resolve_left h12
  obtain ⟨a', rfl⟩ := hda
  obtain ⟨b', rfl⟩ := hdb
  have : M₁ * Y = M₁ * (a' * F + b' * G) := by rw [hab]; ring
  rw [mul_left_cancel₀ hM₁0 this]
  exact Ideal.mem_span_pair.mpr ⟨a', b', rfl⟩

end Koszul

/-! ## Target 4: Cayley–Bacharach for `m n` distinct points -/

section CB

/-- Two linear forms through `v` with `M₁ ∤ M₂`, from coordinates `i`, `k₁`, `k₂` pairwise distinct
with `v i ≠ 0`. -/
theorem exists_two_lines_aux (v : Fin 3 → K) {i k₁ k₂ : Fin 3} (hi : v i ≠ 0) (h1 : i ≠ k₁)
    (h2 : i ≠ k₂) (h12 : k₁ ≠ k₂) :
    ∃ M₁ M₂ : S, M₁.IsHomogeneous 1 ∧ M₂.IsHomogeneous 1 ∧ M₁ ≠ 0 ∧ ¬ M₁ ∣ M₂ ∧
      eval v M₁ = 0 ∧ eval v M₂ = 0 := by
  set M : Fin 3 → S := fun k => C (v i) * X k - C (v k) * X i
  have hM : ∀ k, (M k).IsHomogeneous 1 := fun k =>
    (isHomogeneous_scaledX (v i) k).sub (isHomogeneous_scaledX (v k) i)
  have hMv : ∀ k, eval v (M k) = 0 := fun k => by simp [M]; ring
  have e1 : eval (Pi.single k₁ 1) (M k₁) = v i := by
    simp [M, h1]
  have e2 : eval (Pi.single k₂ 1) (M k₁) = 0 := by
    simp [M, h2, h12]
  have e3 : eval (Pi.single k₂ 1) (M k₂) = v i := by
    simp [M, h2]
  refine ⟨M k₁, M k₂, hM k₁, hM k₂, fun h0 => ?_, fun ⟨h, hh⟩ => ?_, hMv k₁, hMv k₂⟩
  · rw [h0, map_zero] at e1; exact hi e1.symm
  · have := congrArg (eval (Pi.single k₂ 1)) hh
    rw [map_mul, e2, zero_mul, e3] at this
    exact hi this

theorem exists_two_lines (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ M₁ M₂ : S, M₁.IsHomogeneous 1 ∧ M₂.IsHomogeneous 1 ∧ M₁ ≠ 0 ∧ ¬ M₁ ∣ M₂ ∧
      eval v M₁ = 0 ∧ eval v M₂ = 0 := by
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
  fin_cases i
  · exact exists_two_lines_aux v (k₁ := 1) (k₂ := 2) hi (by decide) (by decide) (by decide)
  · exact exists_two_lines_aux v (k₁ := 0) (k₂ := 2) hi (by decide) (by decide) (by decide)
  · exact exists_two_lines_aux v (k₁ := 0) (k₂ := 1) hi (by decide) (by decide) (by decide)

variable [IsAlgClosed K]

/-- **Cayley–Bacharach, membership form.** A form of degree `s ≤ m + n - 3` vanishing at all
`P i`, `i ≠ j`, lies in `(F, G)`. -/
theorem mem_span_of_vanishes_off_one {F G E : S} {m n s : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (hE : E.IsHomogeneous s) (hs : s + 3 ≤ m + n) (hvan : ∀ i, i ≠ j → eval (P i) E = 0) :
    E ∈ Ideal.span {F, G} := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hM₁0, h12, hv₁, hv₂⟩ := exists_two_lines (P j) (hP.1.1 j)
  have key : ∀ M : S, M.IsHomogeneous 1 → eval (P j) M = 0 → M * E ∈ Ideal.span {F, G} :=
    fun M hM hMv => afbg_reduced_statement F G (M * E) m n (1 + s) P hF0 hG0 hF hG hFG hP
      (hM.mul hE) fun i => by
        by_cases hij : i = j
        · subst hij; rw [map_mul, hMv, zero_mul]
        · rw [map_mul, hvan i hij, mul_zero]
  exact mem_span_of_two_linear_mul_mem hG0 hF hG hFG hM₁ hM₂ hM₁0 h12 hE hs
    (key M₁ hM₁ hv₁) (key M₂ hM₂ hv₂)

/-- **Target 4 (`cayleyBacharach_distinct`).** `K` algebraically closed, `F`, `G` coprime forms of
degrees `m`, `n` meeting in `m n` distinct points `P i`.  A form `E` of degree `s ≤ m + n - 3`
vanishing at every `P i` with `i ≠ j` vanishes at `P j`.  No independence hypothesis; no socle
lemma. -/
theorem cayleyBacharach_distinct {F G E : S} {m n s : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (hE : E.IsHomogeneous s) (hs : s + 3 ≤ m + n) (hvan : ∀ i, i ≠ j → eval (P i) E = 0) :
    eval (P j) E = 0 :=
  eval_eq_zero_of_mem_span_red (hP.2 j).1 (hP.2 j).2
    (mem_span_of_vanishes_off_one hF0 hG0 hF hG hFG hP j hE hs hvan)

/-- John's `CayleyBacharach_Statement` (DESIGN §2.1) holds. -/
theorem cayleyBacharach_statement_red : CayleyBacharach_Statement K := by
  intro F G E m n s P j hF0 hG0 hF hG hFG hP hE hs hvan
  exact cayleyBacharach_distinct hF0 hG0 hF hG hFG hP j hE hs hvan

end CB

/-! ## Target 3: separators -/

section Separators

theorem formsThrough_le_homogeneousSubmodule (Γ : Set (Fin 3 → K)) (d : ℕ) :
    formsThrough Γ d ≤ homogeneousSubmodule (Fin 3) K d := fun _ hH => hH.1

instance finiteDimensional_formsThrough (Γ : Set (Fin 3 → K)) (d : ℕ) :
    FiniteDimensional K (formsThrough Γ d) :=
  Submodule.finiteDimensional_of_le (formsThrough_le_homogeneousSubmodule Γ d)

/-- Any finite family of points imposes at most `#ι` conditions:
`dim I_Q(d) + #ι ≥ C(d+2, 2)`.  Any field. -/
theorem choose_le_finrank_formsThrough_add {ι : Type*} [Fintype ι] (Q : ι → Fin 3 → K) (d : ℕ) :
    (d + 2).choose 2 ≤ finrank K (formsThrough (Set.range Q) d) + Fintype.card ι := by
  set W := homogeneousSubmodule (Fin 3) K d
  let f : W →ₗ[K] (ι → K) :=
    (LinearMap.pi fun i => (aeval (Q i)).toLinearMap) ∘ₗ W.subtype
  have hker : LinearMap.ker f = (formsThrough (Set.range Q) d).comap W.subtype := by
    ext ⟨H, hH⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h
      refine ⟨hH, ?_⟩
      rintro _ ⟨i, rfl⟩
      have := congrFun h i
      simpa [f, coe_aeval_eq_eval] using this
    · rintro ⟨-, h⟩
      funext i
      simpa [f, coe_aeval_eq_eval] using h _ ⟨i, rfl⟩
  have hle : formsThrough (Set.range Q) d ≤ W := fun H hH => hH.1
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_homogeneousSubmodule] at h1
  have h2 : finrank K (LinearMap.range f) ≤ Fintype.card ι := by
    have := Submodule.finrank_le (LinearMap.range f)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

variable [IsAlgClosed K]

/-- **Target 3a (`exists_separator`).** For each `j` there is a form of degree `m + n - 2`
vanishing at every `P i`, `i ≠ j`, but not at `P j`. -/
theorem exists_separator {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n)) :
    ∃ Y : S, IsSeparator P j (m + n - 2) Y := by
  classical
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (fun h => by rw [h] at j; exact j.elim0)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hmn)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hmn)
  set d := m + n - 2
  set Q : {i // i ≠ j} → Fin 3 → K := fun i => P i.1
  have hΓ := finrank_formsThrough_add hF0 hG0 hF hG hFG hP d
  rw [graded_finrank_large_sharp hF0 hG0 hF hG hFG (by omega)] at hΓ
  have hΓ' := choose_le_finrank_formsThrough_add Q d
  have hcard : Fintype.card {i // i ≠ j} = m * n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard] at hΓ'
  have hlt : finrank K (formsThrough (Set.range P) d) <
      finrank K (formsThrough (Set.range Q) d) := by omega
  have hnle : ¬ formsThrough (Set.range Q) d ≤ formsThrough (Set.range P) d :=
    fun h => absurd (Submodule.finrank_mono h) (not_le.mpr hlt)
  obtain ⟨Y, hYQ, hYP⟩ := Set.not_subset.mp hnle
  refine ⟨Y, hYQ.1, fun i hij => hYQ.2 _ ⟨⟨i, hij⟩, rfl⟩, fun hj => hYP ⟨hYQ.1, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  by_cases hij : i = j
  · subst hij; exact hj
  · exact hYQ.2 _ ⟨⟨i, hij⟩, rfl⟩

/-- **Target 3b.** There is no separator of degree `s ≤ m + n - 3` (exactness of the CB bound). -/
theorem not_isSeparator {F G Y : S} {m n s : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (hs : s + 3 ≤ m + n) : ¬ IsSeparator P j s Y :=
  fun ⟨hY, hvan, hj⟩ => hj (cayleyBacharach_distinct hF0 hG0 hF hG hFG hP j hY hs hvan)

/-- DESIGN §2.2 corollary: `Γ ∖ {P j}` imposes independent conditions on forms of degree
`m + n - 3` (here `3 ≤ m + n`). -/
theorem imposesIndependentConditions_off_one {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (h3 : 3 ≤ m + n) :
    ImposesIndependentConditions (fun i : {i // i ≠ j} => P i.1) (m + n - 3) := by
  classical
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (fun h => by rw [h] at j; exact j.elim0)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hmn)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hmn)
  set d := m + n - 3
  have heq : formsThrough (Set.range fun i : {i // i ≠ j} => P i.1) d =
      formsThrough (Set.range P) d := by
    ext H
    constructor
    · rintro ⟨hH, hvan⟩
      refine ⟨hH, ?_⟩
      have hv : ∀ i, i ≠ j → eval (P i) H = 0 := fun i hij => hvan _ ⟨⟨i, hij⟩, rfl⟩
      rintro _ ⟨i, rfl⟩
      by_cases hij : i = j
      · subst hij; exact cayleyBacharach_distinct hF0 hG0 hF hG hFG hP i hH (by omega) hv
      · exact hv i hij
    · rintro ⟨hH, hvan⟩
      exact ⟨hH, by rintro _ ⟨i, rfl⟩; exact hvan _ ⟨i.1, rfl⟩⟩
  unfold ImposesIndependentConditions
  rw [heq]
  have hΓ := finrank_formsThrough_add hF0 hG0 hF hG hFG hP d
  have hb := graded_finrank_boundary hF0 hG0 hF hG hFG hm hn (d := d) (by omega)
  have hcard : Fintype.card {i // i ≠ j} = m * n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard]
  omega

end Separators

end PaperM
