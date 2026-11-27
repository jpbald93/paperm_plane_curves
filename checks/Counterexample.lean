import PaperM

/-!
# The Paper M §2 counterexample: vanishing on `V(F) ∩ V(G)` does not give `H ∈ (F, G)`

`F = X1 X2 - X0²` (`yz - x²`), `G = X1 (X1 - X2)` (`y(y - z)`), `H = (X0 + X1)(X0 - X2)`
(`(x + y)(x - z)`).  The common zeros are `[0:0:1]`, `[1:1:1]`, `[-1:1:1]`; `H` vanishes at all of
them, but `H ∉ (F, G)`.

Non-membership proof: the `K`-algebra map `φ : K[X0,X1,X2] → K[ε]/(ε²)`, `X0 ↦ ε, X1 ↦ 0, X2 ↦ 1`
(the tangent direction of the length-2 point `[0:0:1]`) kills `F` (`0·1 - ε² = 0`) and `G`
(`0·(0-1) = 0`), hence all of `(F, G)`, but `φ H = ε (ε - 1) = -ε ≠ 0`.
-/

open MvPolynomial DualNumber

namespace PaperM
namespace CE

variable {K : Type*} [Field K]

/-- `F = X1 X2 - X0²` (the paper's `yz - x²`). -/
noncomputable def F : MvPolynomial (Fin 3) K := X 1 * X 2 - X 0 ^ 2
/-- `G = X1 (X1 - X2)` (the paper's `y(y - z)`). -/
noncomputable def G : MvPolynomial (Fin 3) K := X 1 * (X 1 - X 2)
/-- `H = (X0 + X1)(X0 - X2)` (the paper's `(x + y)(x - z)`). -/
noncomputable def H : MvPolynomial (Fin 3) K := (X 0 + X 1) * (X 0 - X 2)

/-- The three points `[0:0:1]`, `[1:1:1]`, `[-1:1:1]`. -/
def p0 : Fin 3 → K := ![0, 0, 1]
def p1 : Fin 3 → K := ![1, 1, 1]
def p2 : Fin 3 → K := ![-1, 1, 1]
/-- The three points as a family indexed by `Fin 3`. -/
def P : Fin 3 → Fin 3 → K := ![p0, p1, p2]

/-! ## 1. Homogeneity and nonvanishing -/

theorem F_isHomogeneous : (F : MvPolynomial (Fin 3) K).IsHomogeneous 2 := by
  unfold F
  refine IsHomogeneous.sub ?_ ?_
  · simpa using (isHomogeneous_X K (1 : Fin 3)).mul (isHomogeneous_X K (2 : Fin 3))
  · simpa using isHomogeneous_X_pow (R := K) (0 : Fin 3) 2

theorem G_isHomogeneous : (G : MvPolynomial (Fin 3) K).IsHomogeneous 2 := by
  unfold G
  simpa using (isHomogeneous_X K (1 : Fin 3)).mul
    ((isHomogeneous_X K (1 : Fin 3)).sub (isHomogeneous_X K (2 : Fin 3)))

theorem H_isHomogeneous : (H : MvPolynomial (Fin 3) K).IsHomogeneous 2 := by
  unfold H
  simpa using ((isHomogeneous_X K (0 : Fin 3)).add (isHomogeneous_X K (1 : Fin 3))).mul
    ((isHomogeneous_X K (0 : Fin 3)).sub (isHomogeneous_X K (2 : Fin 3)))

/-- Nonvanishing via evaluation at explicit vectors. -/
theorem F_ne_zero : (F : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have := congrArg (eval (![1, 0, 0] : Fin 3 → K)) h
  simp [F] at this

theorem G_ne_zero : (G : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have := congrArg (eval (![0, 1, 0] : Fin 3 → K)) h
  simp [G] at this

theorem H_ne_zero : (H : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have := congrArg (eval (![1, 0, 0] : Fin 3 → K)) h
  simp [H] at this

/-! ## 2. The three points are distinct points of `ℙ²` (needs `2 ≠ 0`) -/

theorem P_distinct (h2 : (2 : K) ≠ 0) : DistinctProjPoints (P : Fin 3 → Fin 3 → K) := by
  have h11 : (1 : K) ≠ -1 := by
    intro h
    apply h2
    have : (1 : K) + 1 = -1 + 1 := by rw [← h]
    rw [neg_add_cancel] at this
    rw [← one_add_one_eq_two]; exact this
  refine ⟨?_, ?_⟩
  · intro i h
    have := congrFun h 2
    fin_cases i <;> simp [P, p0, p1, p2] at this
  · intro i j hij ⟨c, hc0, hc⟩
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    have e2 := congrFun hc 2
    fin_cases i <;> fin_cases j <;> simp [P, p0, p1, p2] at hij e0 e1 e2 ⊢
    all_goals subst e2
    all_goals first
      | exact one_ne_zero e1.symm | exact one_ne_zero e1 | exact one_ne_zero e0
      | exact h11 e0 | exact h11 e0.symm

/-! ## 3. `F`, `G`, `H` vanish at the three points -/

theorem F_vanishes : ∀ i : Fin 3, eval (P i) (F : MvPolynomial (Fin 3) K) = 0 := by
  intro i; fin_cases i <;> simp [P, p0, p1, p2, F]

theorem G_vanishes : ∀ i : Fin 3, eval (P i) (G : MvPolynomial (Fin 3) K) = 0 := by
  intro i; fin_cases i <;> simp [P, p0, p1, p2, G]

theorem H_vanishes : ∀ i : Fin 3, eval (P i) (H : MvPolynomial (Fin 3) K) = 0 := by
  intro i; fin_cases i <;> simp [P, p0, p1, p2, H]

/-! ## 4. `H ∉ (F, G)` (any field) -/

/-- `X0 ↦ ε`, `X1 ↦ 0`, `X2 ↦ 1` into the dual numbers `K[ε]/(ε²)`. -/
noncomputable def φ : MvPolynomial (Fin 3) K →ₐ[K] DualNumber K :=
  aeval ![ε, 0, 1]

theorem φ_F : φ (F : MvPolynomial (Fin 3) K) = 0 := by
  simp [φ, F, pow_two, eps_mul_eps]

theorem φ_G : φ (G : MvPolynomial (Fin 3) K) = 0 := by
  simp [φ, G]

theorem snd_φ_H : TrivSqZeroExt.snd (φ (H : MvPolynomial (Fin 3) K)) = -1 := by
  simp [φ, H]

theorem H_not_mem : (H : MvPolynomial (Fin 3) K) ∉ Ideal.span {F, G} := by
  intro hmem
  have hle : Ideal.span ({F, G} : Set (MvPolynomial (Fin 3) K)) ≤ RingHom.ker (φ (K := K) : MvPolynomial (Fin 3) K →+* DualNumber K) := by
    rw [Ideal.span_le]
    rintro q (rfl | rfl)
    · exact φ_F
    · exact φ_G
  have h0 : φ (H : MvPolynomial (Fin 3) K) = 0 := hle hmem
  have := snd_φ_H (K := K)
  rw [h0] at this
  simp at this

/-! ## Common zeros: exactly the three points (elementary, no Bézout needed) -/

/-- Every common zero of `F` and `G` is (projectively) one of `p0`, `p1`, `p2`. -/
theorem commonZero_cases (v : Fin 3 → K) (hv : IsCommonZero (F : MvPolynomial (Fin 3) K) G v) :
    ∃ i, SameProjPoint (P i) v := by
  obtain ⟨hv0, hF, hG⟩ := hv
  simp only [F, G, map_sub, map_mul, map_pow, eval_X] at hF hG
  have hv' : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rcases mul_eq_zero.mp hG with hy | hyz
  · -- `y = 0`, then `x = 0`, and `z ≠ 0`
    rw [hy, zero_mul, zero_sub, neg_eq_zero] at hF
    have hx : v 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hF
    have hz : v 2 ≠ 0 := by
      intro hz; apply hv0; rw [hv', hx, hy, hz]; ext i; fin_cases i <;> rfl
    refine ⟨0, v 2, hz, ?_⟩
    rw [hv']; ext i; fin_cases i <;> simp [P, p0, hx, hy]
  · -- `y = z`, then `x = ± y`, and `y ≠ 0`
    have hyz' : v 2 = v 1 := (sub_eq_zero.mp hyz).symm
    rw [hyz'] at hF
    have hy : v 1 ≠ 0 := by
      intro hy
      rw [hy, mul_zero, zero_sub, neg_eq_zero] at hF
      have hx : v 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hF
      apply hv0; rw [hv', hx, hyz', hy]; ext i; fin_cases i <;> rfl
    have hsq : (v 1 - v 0) * (v 1 + v 0) = 0 := by rw [← hF]; ring
    rcases mul_eq_zero.mp hsq with h | h
    · have hx : v 0 = v 1 := (sub_eq_zero.mp h).symm
      refine ⟨1, v 1, hy, ?_⟩
      rw [hv']; ext i; fin_cases i <;> simp [P, p1, hx, hyz']
    · have hx : v 0 = -v 1 := by linear_combination h
      refine ⟨2, v 1, hy, ?_⟩
      rw [hv']; ext i; fin_cases i <;> simp [P, p2, hx, hyz']

/-- `V(F) ∩ V(G) = {[0:0:1], [1:1:1], [-1:1:1]}` (any field; the three are distinct iff `2 ≠ 0`). -/
theorem exactlyMeetIn : ExactlyMeetIn (F : MvPolynomial (Fin 3) K) G P := by
  refine ⟨fun i => ⟨?_, F_vanishes i, G_vanishes i⟩, commonZero_cases⟩
  intro h
  have := congrFun h 2
  fin_cases i <;> simp [P, p0, p1, p2] at this

/-- `H` vanishes at every common zero of `F` and `G` (library vocabulary). -/
theorem vanishesOnIntersection : VanishesOnIntersection (F : MvPolynomial (Fin 3) K) G H := by
  intro v hv
  obtain ⟨i, c, -, rfl⟩ := commonZero_cases v hv
  -- homogeneity: `H (c • w) = c ^ 2 * H w`
  have : eval (c • P i) (H : MvPolynomial (Fin 3) K) = c ^ 2 * eval (P i) H := by
    simp only [H, map_mul, map_add, map_sub, eval_X, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, H_vanishes i, mul_zero]


/-! ## Stretch: the local lengths `2, 1, 1`

Computed with the library's `intMult` (Fulton's `dim_K 𝒪_P/(F_*, G_*)`), using only library lemmas:
additivity `intMult_mul_left`, two independent lines meet with multiplicity one (`intMult_linForm`),
and `intMult_eq_zero_iff`; plus invariance of `intMult` under change of generators of `(F, G)`
(`intMult_congr`, proved here).  Transported to `intersectionMult` by
`intersectionMult_eq_intMult_of_homog`.

* at `p0`: `I(F, G) = I(X1, F) + I(X1 - X2, F) = I(X0², X1) + 0 = 2·I(X0, X1) = 2`
  (since `(F, X1) = (X0², X1)`);
* at `p1`, `p2`: `I(X1 - X2, F) = I(X1 - X0, X1 - X2) + I(X1 + X0, X1 - X2)` (since
  `F ≡ (X1 - X0)(X1 + X0) mod (X1 - X2)`), exactly one summand is a pair of independent lines
  through the point, the other line misses the point when `2 ≠ 0`.
-/

section Lengths

local notation "S" => MvPolynomial (Fin 3) K

theorem intMult_congr (P : Projectivization K (Fin 3 → K)) {F G F' G' : S}
    (h : Ideal.span {F, G} = Ideal.span {F', G'}) : intMult P F G = intMult P F' G' := by
  unfold intMult intMultAt chartMult
  have e : ∀ A B : S,
      Ideal.span {locMap (chartIdx P) (affPt P.rep (chartIdx P)) A,
        locMap (chartIdx P) (affPt P.rep (chartIdx P)) B} =
      (Ideal.span {A, B}).map (locMap (chartIdx P) (affPt P.rep (chartIdx P))) := by
    intro A B
    rw [Ideal.map_span, Set.image_pair]
  rw [e, e, h]

theorem intMult_comm (P : Projectivization K (Fin 3 → K)) (F G : S) :
    intMult P F G = intMult P G F :=
  intMult_congr P (by rw [Set.pair_comm])

theorem span_pair_neg_right (a b : S) : Ideal.span {a, -b} = Ideal.span {a, b} := by
  rw [Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_neg]

theorem lin_indep (a b : Fin 3 → K) (h : ∀ s t : K, (∀ i, s * a i + t * b i = 0) → s = 0 ∧ t = 0) :
    LinearIndependent K ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  exact h s t fun i => by simpa using congrFun hst i

theorem p0_ne : (p0 : Fin 3 → K) ≠ 0 := fun h => by simpa [p0] using congrFun h 2
theorem p1_ne : (p1 : Fin 3 → K) ≠ 0 := fun h => by simpa [p1] using congrFun h 2
theorem p2_ne : (p2 : Fin 3 → K) ≠ 0 := fun h => by simpa [p2] using congrFun h 2

theorem lX0 : (X 0 : S) = linForm ![1, 0, 0] := by simp [linForm, Fin.sum_univ_three]
theorem lX1 : (X 1 : S) = linForm ![0, 1, 0] := by simp [linForm, Fin.sum_univ_three]
theorem lL : (X 1 - X 2 : S) = linForm ![0, 1, -1] := by
  simp [linForm, Fin.sum_univ_three, sub_eq_add_neg]
theorem lM : (X 1 - X 0 : S) = linForm ![-1, 1, 0] := by
  simp [linForm, Fin.sum_univ_three, sub_eq_add_neg, add_comm]
theorem lN : (X 1 + X 0 : S) = linForm ![1, 1, 0] := by
  simp [linForm, Fin.sum_univ_three, add_comm]

theorem hlin (a b : S) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) :
    (a * b).IsHomogeneous 2 := ha.mul hb

theorem homX (j : Fin 3) : (X j : S).IsHomogeneous 1 := isHomogeneous_X K j

/-- Reduce `I(P; F, G)` to `I(P; X1, F) + I(P; X1 - X2, F)`. -/
theorem split (P : Projectivization K (Fin 3 → K)) :
    intMult P (F : S) G = intMult P (X 1) F + intMult P (X 1 - X 2) F := by
  rw [intMult_comm, G, intMult_mul_left]

theorem I_p0 : intMult (Projectivization.mk K p0 p0_ne) (F : S) G = 2 := by
  rw [split]
  have h2 : intMult (Projectivization.mk K p0 p0_ne) (X 1 - X 2 : S) F = 0 := by
    rw [intMult_eq_zero_iff _ ((homX 1).sub (homX 2)) (F_isHomogeneous), onCurve_mk_iff ((homX 1).sub (homX 2))]
    left; simp [p0]
  have h1 : intMult (Projectivization.mk K p0 p0_ne) (X 1 : S) F =
      intMult (Projectivization.mk K p0 p0_ne) (X 0 * X 0) (X 1) := by
    rw [intMult_comm]
    apply intMult_congr
    have : (F : S) = -(X 0 * X 0) + X 2 * X 1 := by rw [F]; ring
    rw [this, Ideal.span_pair_add_mul_right, Set.pair_comm, span_pair_neg_right, Set.pair_comm]
  have hl : intMult (Projectivization.mk K p0 p0_ne) (X 0 : S) (X 1) = 1 := by
    rw [lX0, lX1]
    refine intMult_linForm _ ?_ ?_ ?_
    · exact lin_indep _ _ fun s t h => by
        have h0 := h 0; have h1 := h 1; simp at h0 h1; exact ⟨h0, h1⟩
    · rw [onCurve_mk_iff (linForm_isHomogeneous _)]; simp [eval_linForm, p0]
    · rw [onCurve_mk_iff (linForm_isHomogeneous _)]; simp [eval_linForm, p0]
  rw [h2, h1, intMult_mul_left, hl]; rfl

/-- `I(P; X1 - X2, F) = I(P; X1 - X0, X1 - X2) + I(P; X1 + X0, X1 - X2)` at every point. -/
theorem split2 (P : Projectivization K (Fin 3 → K)) :
    intMult P (X 1 - X 2 : S) F = intMult P (X 1 - X 0) (X 1 - X 2) + intMult P (X 1 + X 0) (X 1 - X 2) := by
  have : (F : S) = (X 1 - X 0) * (X 1 + X 0) + (-X 1) * (X 1 - X 2) := by rw [F]; ring
  rw [this, intMult_congr P (Ideal.span_pair_add_mul_left _ _ _), intMult_comm, intMult_mul_left]

theorem two_ne_neg (h2 : (2 : K) ≠ 0) : (1 : K) + 1 ≠ 0 := by rwa [one_add_one_eq_two]

theorem I_p1 (h2 : (2 : K) ≠ 0) : intMult (Projectivization.mk K p1 p1_ne) (F : S) G = 1 := by
  rw [split, split2]
  have hA : intMult (Projectivization.mk K p1 p1_ne) (X 1 : S) F = 0 := by
    rw [intMult_eq_zero_iff _ (homX 1) F_isHomogeneous, onCurve_mk_iff (homX 1)]
    left; simp [p1]
  have hB : intMult (Projectivization.mk K p1 p1_ne) (X 1 + X 0 : S) (X 1 - X 2) = 0 := by
    rw [intMult_eq_zero_iff _ ((homX 1).add (homX 0)) ((homX 1).sub (homX 2)),
      onCurve_mk_iff ((homX 1).add (homX 0))]
    left; simpa [p1] using two_ne_neg h2
  have hC : intMult (Projectivization.mk K p1 p1_ne) (X 1 - X 0 : S) (X 1 - X 2) = 1 := by
    rw [lM, lL]
    refine intMult_linForm _ ?_ ?_ ?_
    · exact lin_indep _ _ fun s t h => by
        have h0 := h 0; have h2 := h 2; simp at h0 h2; exact ⟨h0, h2⟩
    · rw [onCurve_mk_iff (linForm_isHomogeneous _)]; simp [eval_linForm, p1]
    · rw [onCurve_mk_iff (linForm_isHomogeneous _)]; simp [eval_linForm, p1]
  rw [hA, hB, hC]; rfl

theorem I_p2 (h2 : (2 : K) ≠ 0) : intMult (Projectivization.mk K p2 p2_ne) (F : S) G = 1 := by
  rw [split, split2]
  have hA : intMult (Projectivization.mk K p2 p2_ne) (X 1 : S) F = 0 := by
    rw [intMult_eq_zero_iff _ (homX 1) F_isHomogeneous, onCurve_mk_iff (homX 1)]
    left; simp [p2]
  have hB : intMult (Projectivization.mk K p2 p2_ne) (X 1 - X 0 : S) (X 1 - X 2) = 0 := by
    rw [intMult_eq_zero_iff _ ((homX 1).sub (homX 0)) ((homX 1).sub (homX 2)),
      onCurve_mk_iff ((homX 1).sub (homX 0))]
    left; simpa [p2] using two_ne_neg h2
  have hC : intMult (Projectivization.mk K p2 p2_ne) (X 1 + X 0 : S) (X 1 - X 2) = 1 := by
    rw [lN, lL]
    refine intMult_linForm _ ?_ ?_ ?_
    · exact lin_indep _ _ fun s t h => by
        have h0 := h 0; have h2 := h 2; simp at h0 h2; exact ⟨h0, h2⟩
    · rw [onCurve_mk_iff (linForm_isHomogeneous _)]; simp [eval_linForm, p2]
    · rw [onCurve_mk_iff (linForm_isHomogeneous _)]; simp [eval_linForm, p2]
  rw [hA, hB, hC]; rfl

theorem intersectionMult_p0 : intersectionMult (F : S) G p0 = 2 := by
  rw [intersectionMult_eq_intMult_of_homog p0 p0_ne F_isHomogeneous G_isHomogeneous, I_p0]

theorem intersectionMult_p1 (h2 : (2 : K) ≠ 0) : intersectionMult (F : S) G p1 = 1 := by
  rw [intersectionMult_eq_intMult_of_homog p1 p1_ne F_isHomogeneous G_isHomogeneous, I_p1 h2]

theorem intersectionMult_p2 (h2 : (2 : K) ≠ 0) : intersectionMult (F : S) G p2 = 1 := by
  rw [intersectionMult_eq_intMult_of_homog p2 p2_ne F_isHomogeneous G_isHomogeneous, I_p2 h2]

/-- **Local lengths `2, 1, 1`** at `[0:0:1]`, `[1:1:1]`, `[-1:1:1]`, in both of the library's
multiplicity notions. -/
theorem local_lengths (h2 : (2 : K) ≠ 0) :
    intMult (Projectivization.mk K p0 p0_ne) (F : S) G = 2 ∧
    intMult (Projectivization.mk K p1 p1_ne) (F : S) G = 1 ∧
    intMult (Projectivization.mk K p2 p2_ne) (F : S) G = 1 ∧
    intersectionMult (F : S) G p0 = 2 ∧ intersectionMult (F : S) G p1 = 1 ∧
    intersectionMult (F : S) G p2 = 1 :=
  ⟨I_p0, I_p1 h2, I_p2 h2, intersectionMult_p0, intersectionMult_p1 h2, intersectionMult_p2 h2⟩

end Lengths

/-! ## 5. Headline theorems -/

/-- **Paper M §2 counterexample.** `H` vanishes at each of the three common zeros of `F`, `G`, which are
distinct points of `ℙ²` when `2 ≠ 0`, yet `H ∉ (F, G)`. -/
theorem vanishes_but_not_mem (h2 : (2 : K) ≠ 0) :
    DistinctProjPoints (P : Fin 3 → Fin 3 → K) ∧
    (∀ i : Fin 3, eval (P i) (F : MvPolynomial (Fin 3) K) = 0 ∧ eval (P i) (G : MvPolynomial (Fin 3) K) = 0) ∧
    (∀ i : Fin 3, eval (P i) (H : MvPolynomial (Fin 3) K) = 0) ∧
    H ∉ Ideal.span {(F : MvPolynomial (Fin 3) K), G} :=
  ⟨P_distinct h2, fun i => ⟨F_vanishes i, G_vanishes i⟩, H_vanishes, H_not_mem⟩

/-- The same, in the library's vocabulary: `F`, `G`, `H` are nonzero quadrics, `V(F) ∩ V(G)` is exactly
the three points, `H` vanishes on `V(F) ∩ V(G)`, and `H ∉ (F, G)`. -/
theorem vanishesOnIntersection_but_not_mem :
    (F : MvPolynomial (Fin 3) K) ≠ 0 ∧ (G : MvPolynomial (Fin 3) K) ≠ 0 ∧
    (H : MvPolynomial (Fin 3) K) ≠ 0 ∧
    (F : MvPolynomial (Fin 3) K).IsHomogeneous 2 ∧ (G : MvPolynomial (Fin 3) K).IsHomogeneous 2 ∧
    (H : MvPolynomial (Fin 3) K).IsHomogeneous 2 ∧
    ExactlyMeetIn (F : MvPolynomial (Fin 3) K) G P ∧
    VanishesOnIntersection (F : MvPolynomial (Fin 3) K) G H ∧
    H ∉ Ideal.span {(F : MvPolynomial (Fin 3) K), G} :=
  ⟨F_ne_zero, G_ne_zero, H_ne_zero, F_isHomogeneous, G_isHomogeneous, H_isHomogeneous,
    exactlyMeetIn, vanishesOnIntersection, H_not_mem⟩

/-- Everything at once: the paper's §2 remark, fully formalised (`2 ≠ 0`). -/
theorem paper_section2_counterexample (h2 : (2 : K) ≠ 0) :
    DistinctProjPoints (P : Fin 3 → Fin 3 → K) ∧
    ExactlyMeetIn (F : MvPolynomial (Fin 3) K) G P ∧
    intersectionMult (F : MvPolynomial (Fin 3) K) G p0 = 2 ∧
    intersectionMult (F : MvPolynomial (Fin 3) K) G p1 = 1 ∧
    intersectionMult (F : MvPolynomial (Fin 3) K) G p2 = 1 ∧
    VanishesOnIntersection (F : MvPolynomial (Fin 3) K) G H ∧
    H ∉ Ideal.span {(F : MvPolynomial (Fin 3) K), G} :=
  ⟨P_distinct h2, exactlyMeetIn, intersectionMult_p0, intersectionMult_p1 h2,
    intersectionMult_p2 h2, vanishesOnIntersection, H_not_mem⟩

end CE
end PaperM
