import PaperM

/-!
# Layer 8B — satisfiability witnesses for the cubic and general-position Cayley–Bacharach

Concrete data over `K = ℂ`:
* `F = X₁³ - X₀² X₁ = X₁ (X₁ - X₀) (X₁ + X₀)`,
* `G = X₂³ - X₀² X₂ = X₂ (X₂ - X₀) (X₂ + X₀)`,
* the nine points `(1, α, β)`, `α, β ∈ {0, 1, -1}`.

All hypotheses of `cayleyBacharach_cubic_full`, `imposesIndependentConditions_off_one`,
`mem_span_of_cayleyBacharach_GP` and `cayleyBacharach_GP` are discharged for these objects.
For the GP declarations, `m = n = 3`, `j = 8`, and the independence hypothesis `hind` is proved
(for this concrete configuration) by `imposesIndependentConditions_off_one`.
-/

open MvPolynomial PaperM

namespace PaperM.SatB

/-- `F = X₁³ - X₀² X₁`. -/
noncomputable def F : MvPolynomial (Fin 3) ℂ := X 1 ^ 3 - X 0 ^ 2 * X 1

/-- `G = X₂³ - X₀² X₂`. -/
noncomputable def G : MvPolynomial (Fin 3) ℂ := X 2 ^ 3 - X 0 ^ 2 * X 2

/-- The nine points `(1, α, β)`, `α, β ∈ {0, 1, -1}`. -/
def P : Fin (3 * 3) → Fin 3 → ℂ :=
  ![![1, 0, 0], ![1, 0, 1], ![1, 0, -1],
    ![1, 1, 0], ![1, 1, 1], ![1, 1, -1],
    ![1, -1, 0], ![1, -1, 1], ![1, -1, -1]]

theorem hF : F.IsHomogeneous 3 :=
  (isHomogeneous_X_pow (1 : Fin 3) 3).sub
    ((isHomogeneous_X_pow (0 : Fin 3) 2).mul (isHomogeneous_X ℂ (1 : Fin 3)))

theorem hG : G.IsHomogeneous 3 :=
  (isHomogeneous_X_pow (2 : Fin 3) 3).sub
    ((isHomogeneous_X_pow (0 : Fin 3) 2).mul (isHomogeneous_X ℂ (2 : Fin 3)))

theorem hF0 : F ≠ 0 := by
  intro h
  have := congrArg (eval (![1, 2, 0] : Fin 3 → ℂ)) h
  simp [F] at this
  norm_num at this

theorem hG0 : G ≠ 0 := by
  intro h
  have := congrArg (eval (![1, 0, 2] : Fin 3 → ℂ)) h
  simp [G] at this
  norm_num at this

/-- The two lines `X₁ - α X₀` and `X₂ - β X₀` (both through `(1, α, β)`) are coprime. -/
theorem relPrime_lines_B (α β : ℂ) :
    IsRelPrime (X 1 - C α * X 0 : MvPolynomial (Fin 3) ℂ) (X 2 - C β * X 0) := by
  have := isRelPrime_lineThrough (K := ℂ) (v := ![1, α, β]) (i := 0) (j := 1) (k := 2)
    one_ne_zero (by decide) (by decide) (by decide)
  simpa [lineThrough] using this

theorem F_eq : F = (X 1 - C 0 * X 0) * (X 1 - C 1 * X 0) * (X 1 - C (-1) * X 0) := by
  simp only [F, map_zero, map_one, map_neg]; ring

theorem G_eq : G = (X 2 - C 0 * X 0) * (X 2 - C 1 * X 0) * (X 2 - C (-1) * X 0) := by
  simp only [G, map_zero, map_one, map_neg]; ring

theorem relPrime_line_G (α : ℂ) : IsRelPrime (X 1 - C α * X 0 : MvPolynomial (Fin 3) ℂ) G := by
  rw [G_eq]
  exact ((relPrime_lines_B α 0).mul_right (relPrime_lines_B α 1)).mul_right (relPrime_lines_B α (-1))

theorem hFG : IsRelPrime F G := by
  rw [F_eq]
  exact ((relPrime_line_G 0).mul_left (relPrime_line_G 1)).mul_left (relPrime_line_G (-1))

theorem hPv : ∀ i, eval (P i) F = 0 ∧ eval (P i) G = 0 := by
  intro i
  fin_cases i <;> simp [P, F, G] <;> norm_num

theorem hPdist : DistinctProjPoints P := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · intro h
    have := congrFun h 0
    fin_cases i <;> simp [P] at this
  · rintro ⟨c, hc, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    fin_cases i <;> fin_cases j <;> simp [P] at h0 h1 h2 hij
    all_goals (subst h0; revert h1 h2; norm_num)

theorem hP : MeetInDistinctPoints F G 3 3 P := ⟨hPdist, hPv⟩

/-! ## The instantiations -/

/-- `cayleyBacharach_cubic_full`, with `E = F` (a cubic through `P 0, …, P 7`). -/
example : True := by
  have h := cayleyBacharach_cubic_full (K := ℂ) (E := F) hF0 hG0 hF hG hFG hP hF
    (fun i => (hPv i.castSucc).1)
  trivial

/-- `cayleyBacharach_cubic_full`, with `E = F + G`. -/
example : True := by
  have h := cayleyBacharach_cubic_full (K := ℂ) (E := F + G) hF0 hG0 hF hG hFG hP (hF.add hG)
    (fun i => by rw [map_add, (hPv i.castSucc).1, (hPv i.castSucc).2, add_zero])
  trivial

/-- `imposesIndependentConditions_off_one` with `m = n = 3`, `j = 8`. -/
example : True := by
  have h := imposesIndependentConditions_off_one (K := ℂ) hF0 hG0 hF hG hFG hP 8 (by norm_num)
  trivial

/-- The independence hypothesis of the GP theorems, for this concrete configuration. -/
theorem hind : ImposesIndependentConditions (fun i : {i : Fin (3 * 3) // i ≠ 8} => P i.1)
    (3 + 3 - 3) :=
  imposesIndependentConditions_off_one (K := ℂ) hF0 hG0 hF hG hFG hP 8 (by norm_num)

/-- `mem_span_of_cayleyBacharach_GP` with `m = n = 3`, `j = 8`, `E = F + G`. -/
example : True := by
  have h := mem_span_of_cayleyBacharach_GP (K := ℂ) (E := F + G) (m := 3) (n := 3)
    hF0 hG0 hF hG hFG (by norm_num) P 8 hPv hind (hF.add hG)
    (fun i _ => by rw [map_add, (hPv i).1, (hPv i).2, add_zero])
  trivial

/-- `cayleyBacharach_GP` with `m = n = 3`, `j = 8`, `E = F + G`. -/
example : True := by
  have h := cayleyBacharach_GP (K := ℂ) (E := F + G) (m := 3) (n := 3)
    hF0 hG0 hF hG hFG (by norm_num) P 8 hPv hind (hF.add hG)
    (fun i _ => by rw [map_add, (hPv i).1, (hPv i).2, add_zero])
  trivial

end PaperM.SatB
