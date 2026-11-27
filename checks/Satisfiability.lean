import PaperM

/-!
# Layer 8 — satisfiability witnesses for Paper M (21 declarations)

Each `example` instantiates every hypothesis of one library declaration with concrete objects over `ℂ`.
Configurations:
* C1: `F = X 1`, `G = X 2`, `H = X 1` (`m = n = l = 1`), Noether's conditions with `C = 1`.
* C2: `F = X 1`, `G = X 2 * (X 2 - X 0)` (`m = 1`, `n = 2`), points `[1:0:0]`, `[1:0:1]`.
* C3: `F = X1^3 - X0^2 X1`, `G = X2^3 - X0^2 X2`, the nine points `[1:α:β]`, `α, β ∈ {0, 1, -1}`.
-/

open MvPolynomial
namespace PaperM

/-- Points `[1 : a : b]` with integer coordinates, viewed in `ℂ³`. -/
noncomputable def pts {N : ℕ} (A B : Fin N → ℤ) (i : Fin N) : Fin 3 → ℂ :=
  ![1, (A i : ℂ), (B i : ℂ)]

theorem pts_ne_zero {N : ℕ} (A B : Fin N → ℤ) (i : Fin N) : pts A B i ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [pts] at this

theorem distinct_pts {N : ℕ} (A B : Fin N → ℤ) (hinj : Function.Injective fun i => (A i, B i)) :
    DistinctProjPoints (pts A B) := by
  refine ⟨pts_ne_zero A B, fun i j hij ⟨c, _, h⟩ => hij (hinj ?_)⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [pts] at h0 h1 h2
  subst h0
  simp only [one_mul, Int.cast_inj] at h1 h2
  simp [h1, h2]

/-- The line `X₁ - a X₀` and `X₂ - b X₀` meet only at `[1:a:b]`: coprime. -/
theorem relPrime_lines (a b : ℂ) :
    IsRelPrime (X 1 - C a * X 0 : MvPolynomial (Fin 3) ℂ) (X 2 - C b * X 0) := by
  have h := isRelPrime_lineThrough (v := ![1, a, b]) (i := 0) (j := 1) (k := 2)
    (by simp) (by decide) (by decide) (by decide)
  simpa [lineThrough] using h

theorem relPrime_X1_X2_C : IsRelPrime (X 1 : MvPolynomial (Fin 3) ℂ) (X 2) := by
  simpa using relPrime_lines 0 0

-- config 2
noncomputable abbrev F2 : MvPolynomial (Fin 3) ℂ := X 1
noncomputable abbrev G2 : MvPolynomial (Fin 3) ℂ := X 2 * (X 2 - X 0)
def A2 : Fin (1 * 2) → ℤ := ![0, 0]
def B2 : Fin (1 * 2) → ℤ := ![0, 1]

theorem F2_ne : F2 ≠ 0 := X_ne_zero _
theorem G2_ne : G2 ≠ 0 := by
  intro h
  have := congrArg (eval ![0, 0, 1]) h
  simp at this
theorem F2_hom : F2.IsHomogeneous 1 := isHomogeneous_X _ _
theorem G2_hom : G2.IsHomogeneous 2 :=
  (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
theorem FG2_rel : IsRelPrime F2 G2 := by
  have h1 := relPrime_lines 0 0
  have h2 := relPrime_lines 0 1
  simp only [map_zero, map_one, zero_mul, sub_zero, one_mul] at h1 h2
  exact h1.mul_right h2
theorem meet2 : MeetInDistinctPoints F2 G2 1 2 (pts A2 B2) := by
  refine ⟨distinct_pts A2 B2 (by decide), fun i => ?_⟩
  fin_cases i <;> simp [pts, A2, B2]

-- cubic
noncomputable abbrev F3 : MvPolynomial (Fin 3) ℂ := X 1 ^ 3 - X 0 ^ 2 * X 1
noncomputable abbrev G3 : MvPolynomial (Fin 3) ℂ := X 2 ^ 3 - X 0 ^ 2 * X 2
def A3 : Fin (3 * 3) → ℤ := ![0, 0, 0, 1, 1, 1, -1, -1, -1]
def B3 : Fin (3 * 3) → ℤ := ![0, 1, -1, 0, 1, -1, 0, 1, -1]

theorem F3_ne : F3 ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 2, 0]) h
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
theorem G3_ne : G3 ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 0, 2]) h
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
theorem F3_hom : F3.IsHomogeneous 3 :=
  ((isHomogeneous_X _ _).pow 3).sub (((isHomogeneous_X _ _).pow 2).mul (isHomogeneous_X _ _))
theorem G3_hom : G3.IsHomogeneous 3 :=
  ((isHomogeneous_X _ _).pow 3).sub (((isHomogeneous_X _ _).pow 2).mul (isHomogeneous_X _ _))
theorem F3_eq : F3 = (X 1 - C 0 * X 0) * ((X 1 - C 1 * X 0) * (X 1 - C (-1) * X 0)) := by
  simp only [map_zero, map_one, map_neg]; ring
theorem G3_eq : G3 = (X 2 - C 0 * X 0) * ((X 2 - C 1 * X 0) * (X 2 - C (-1) * X 0)) := by
  simp only [map_zero, map_one, map_neg]; ring
theorem rel_line_G3 (a : ℂ) : IsRelPrime (X 1 - C a * X 0) G3 := by
  rw [G3_eq]
  exact (relPrime_lines a 0).mul_right ((relPrime_lines a 1).mul_right (relPrime_lines a (-1)))
theorem FG3_rel : IsRelPrime F3 G3 := by
  rw [F3_eq]
  exact (rel_line_G3 0).mul_left ((rel_line_G3 1).mul_left (rel_line_G3 (-1)))
theorem meet3 : MeetInDistinctPoints F3 G3 3 3 (pts A3 B3) := by
  refine ⟨distinct_pts A3 B3 (by decide), fun i => ?_⟩
  fin_cases i <;> norm_num [pts, A3, B3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- In C2 every intersection is transversal (Bézout count via `meetInDistinct_spec`). -/
theorem htr2 : ∀ Q ∈ isectSet F2 G2, intMult Q F2 G2 = 1 :=
  (meetInDistinct_spec F2_ne G2_ne F2_hom G2_hom FG2_rel meet2).1

/-- Noether's conditions for C1, `H = X 1 ∈ (X 1, X 2)`, with `C = 1`. -/
theorem noether1 : NoetherConditions (X 1 : MvPolynomial (Fin 3) ℂ) (X 2) (X 1) :=
  fun v _ => ⟨1, 0, isHomogeneous_one _ _, by simp, by
    rw [one_mul]; exact Ideal.subset_span (by simp)⟩

/-- Multiplicity bound for C2 with `H = X 1`: `I(P;F,G) = 1 ≤ mult_P(X 1)`. -/
theorem multBound2 : MultBoundOnIntersection F2 G2 (X 1) := by
  intro v hv
  have h1 : intersectionMult F2 G2 v = 1 := by
    rw [intersectionMult_eq_one_iff_intMult_eq_one v hv.1 F2_hom G2_hom]
    exact htr2 _ ⟨(onCurve_mk_iff F2_hom v hv.1).mpr hv.2.1,
      (onCurve_mk_iff G2_hom v hv.1).mpr hv.2.2⟩
  have h2 : 0 < multAt v (X 1 : MvPolynomial (Fin 3) ℂ) :=
    (multAt_pos_iff v (isHomogeneous_X ℂ 1) (X_ne_zero 1)).mpr hv.2.1
  rw [h1]
  exact_mod_cast h2

/-! ## Noether / AF+BG -/

-- afbg
example : True := by
  have h := afbg (K := ℂ) (X 1) (X 2) (X 1) 1 1 1 (X_ne_zero _) (X_ne_zero _)
    (isHomogeneous_X _ _) (isHomogeneous_X _ _) relPrime_X1_X2_C (isHomogeneous_X _ _) noether1
  trivial

-- noether_afbg
example : True := by
  have h := noether_afbg (K := ℂ) (X 1) (X 2) (X 1) 1 1 1 (X_ne_zero _) (X_ne_zero _)
    (isHomogeneous_X _ _) (isHomogeneous_X _ _) relPrime_X1_X2_C (isHomogeneous_X _ _) noether1
  trivial

-- mem_span_of_noether
example : True := by
  have h := mem_span_of_noether (K := ℂ) (F := X 1) (G := X 2) (H := X 1) (m := 1) (n := 1)
    (X_ne_zero _) (X_ne_zero _) (isHomogeneous_X _ _) (isHomogeneous_X _ _) relPrime_X1_X2_C
    noether1
  trivial

-- afbg_reduced
example : True := by
  have h := afbg_reduced (K := ℂ) (F := F2) (G := G2) (H := X 1) (m := 1) (n := 2) (l := 1)
    F2_ne G2_ne F2_hom G2_hom FG2_rel (isHomogeneous_X _ _) htr2 (fun _ hv => hv.2.1)
  trivial

-- afbg_reduced_statement
example : True := by
  have h := afbg_reduced_statement (K := ℂ) F2 G2 (X 1) 1 2 1 (pts A2 B2) F2_ne G2_ne F2_hom
    G2_hom FG2_rel meet2 (isHomogeneous_X _ _) (fun i => (meet2.2 i).1)
  trivial

-- afbg_of_multBound
example : True := by
  have h := afbg_of_multBound (K := ℂ) (F := F2) (G := G2) (H := X 1) (m := 1) (n := 2) (l := 1)
    F2_ne G2_ne F2_hom G2_hom FG2_rel (isHomogeneous_X _ _) multBound2
  trivial

-- mem_of_vanishes_and_distinct  (C3, H = G, s = 3)
example : True := by
  have h := mem_of_vanishes_and_distinct (K := ℂ) (F := F3) (G := G3) (H := G3) (m := 3) (n := 3)
    (s := 3) (P := pts A3 B3) F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 G3_hom (by norm_num)
    (fun i => (meet3.2 i).2)
  trivial

/-! ## Cayley–Bacharach -/

/-- The GP hypothesis for C3 with `j = 8`, derived (not assumed) from the library. -/
theorem hind3 : ImposesIndependentConditions
    (fun i : {i : Fin (3 * 3) // i ≠ 8} => pts A3 B3 i.1) (3 + 3 - 3) :=
  imposesIndependentConditions_of_distinct F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8
    (by norm_num)

-- cayleyBacharach_GP  (C3, E = F, j = 8)
example : True := by
  have h := cayleyBacharach_GP (K := ℂ) (F := F3) (G := G3) (E := F3) (m := 3) (n := 3)
    F3_ne G3_ne F3_hom G3_hom FG3_rel (by norm_num) (pts A3 B3) 8 meet3.2 hind3 F3_hom
    (fun i _ => (meet3.2 i).1)
  trivial

-- mem_span_of_cayleyBacharach_GP  (C3, E = F, j = 8)
example : True := by
  have h := mem_span_of_cayleyBacharach_GP (K := ℂ) (F := F3) (G := G3) (E := F3) (m := 3)
    (n := 3) F3_ne G3_ne F3_hom G3_hom FG3_rel (by norm_num) (pts A3 B3) 8 meet3.2 hind3 F3_hom
    (fun i _ => (meet3.2 i).1)
  trivial

-- cayleyBacharach_distinct  (C3, E = F, s = 3, j = 8)
example : True := by
  have h := cayleyBacharach_distinct (K := ℂ) (F := F3) (G := G3) (E := F3) (m := 3) (n := 3)
    (s := 3) F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8 F3_hom (by norm_num)
    (fun i _ => (meet3.2 i).1)
  trivial

-- cayleyBacharach_statement_red
example : True := by
  have h := cayleyBacharach_statement_red (K := ℂ) F3 G3 F3 3 3 3 (pts A3 B3) 8 F3_ne G3_ne
    F3_hom G3_hom FG3_rel meet3 F3_hom (by norm_num) (fun i _ => (meet3.2 i).1)
  trivial

-- mem_span_of_vanishes_off_one
example : True := by
  have h := mem_span_of_vanishes_off_one (K := ℂ) (F := F3) (G := G3) (E := F3) (m := 3)
    (n := 3) (s := 3) F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8 F3_hom (by norm_num)
    (fun i _ => (meet3.2 i).1)
  trivial

-- exists_separator  (C2, j = 0)
example : True := by
  have h := exists_separator (K := ℂ) (F := F2) (G := G2) (m := 1) (n := 2)
    F2_ne G2_ne F2_hom G2_hom FG2_rel meet2 0
  trivial

-- not_isSeparator  (C3, Y = X 0, s = 1, j = 8)
example : True := by
  have h := not_isSeparator (K := ℂ) (F := F3) (G := G3) (Y := X 0) (m := 3) (n := 3) (s := 1)
    F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8 (by norm_num)
  trivial

-- imposesIndependentConditions_off_one  (C3, j = 8)
example : True := by
  have h := imposesIndependentConditions_off_one (K := ℂ) (F := F3) (G := G3) (m := 3) (n := 3)
    F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8 (by norm_num)
  trivial

-- vanishingIdeal_eq_span  (C2, d = 2)
example : True := by
  have h := vanishingIdeal_eq_span (K := ℂ) (F := F2) (G := G2) (m := 1) (n := 2)
    F2_ne G2_ne F2_hom G2_hom FG2_rel meet2 2
  trivial

-- cayleyBacharach
example : True := by
  have h := cayleyBacharach (K := ℂ) (F := F3) (G := G3) (E := F3) (m := 3) (n := 3) (s := 3)
    F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8 F3_hom (by norm_num) (fun i _ => (meet3.2 i).1)
  trivial

-- mem_span_of_cayleyBacharach
example : True := by
  have h := mem_span_of_cayleyBacharach (K := ℂ) (F := F3) (G := G3) (E := F3) (m := 3) (n := 3)
    (s := 3) F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8 F3_hom (by norm_num)
    (fun i _ => (meet3.2 i).1)
  trivial

-- cayleyBacharach_statement
example : True := by
  have h := cayleyBacharach_statement (K := ℂ) F3 G3 F3 3 3 3 (pts A3 B3) 8 F3_ne G3_ne
    F3_hom G3_hom FG3_rel meet3 F3_hom (by norm_num) (fun i _ => (meet3.2 i).1)
  trivial

-- cayleyBacharach_via_GP
example : True := by
  have h := cayleyBacharach_via_GP (K := ℂ) (F := F3) (G := G3) (E := F3) (m := 3) (n := 3)
    F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 8 (by norm_num) F3_hom (fun i _ => (meet3.2 i).1)
  trivial

-- cayleyBacharach_cubic_full  (E = F)
example : True := by
  have h := cayleyBacharach_cubic_full (K := ℂ) (F := F3) (G := G3) (E := F3)
    F3_ne G3_ne F3_hom G3_hom FG3_rel meet3 F3_hom (fun i => (meet3.2 i.castSucc).1)
  trivial

end PaperM
