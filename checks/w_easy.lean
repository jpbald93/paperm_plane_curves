import PaperM
open MvPolynomial
namespace PaperM

/-- The vector `(1,0,0)` over a field, as a function. -/
def w1 (K : Type*) [Zero K] [One K] : Fin 3 → K := fun i => if i = 0 then 1 else 0

theorem w1_ne_zero (K : Type*) [Field K] : w1 K ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simpa [w1] using h0

theorem w1_zero (K : Type*) [Field K] : w1 K 0 ≠ 0 := by
  simp [w1]

/-- `X 1`, `X 2` are two lines through `[1:0:0]`, hence coprime. -/
theorem relPrime_X1_X2 : IsRelPrime (X 1 : MvPolynomial (Fin 3) ℚ) (X 2) := by
  have h := isRelPrime_lineThrough (v := w1 ℚ) (i := 0) (j := 1) (k := 2)
    (by simp [w1]) (by decide) (by decide) (by decide)
  simpa [lineThrough, w1] using h

theorem relPrime_X1_X2_C_w : IsRelPrime (X 1 : MvPolynomial (Fin 3) ℂ) (X 2) := by
  have h := isRelPrime_lineThrough (v := w1 ℂ) (i := 0) (j := 1) (k := 2)
    (by simp [w1]) (by decide) (by decide) (by decide)
  simpa [lineThrough, w1] using h

-- 1. intMult_chart_independent
example : True := by
  have h := intMult_chart_independent (K := ℚ) (F := X 1) (G := X 2) (m := 1) (n := 1)
    (P := Projectivization.mk ℚ (w1 ℚ) (w1_ne_zero ℚ))
    (isHomogeneous_X _ _) (isHomogeneous_X _ _) (w1 ℚ) (w1_ne_zero ℚ) rfl 0 (by simp [w1])
  trivial

-- 2. intMult_mul_left
example : True := by
  have h := intMult_mul_left (K := ℚ) (F := X 1) (G := X 2) (H := X 0)
    (P := Projectivization.mk ℚ (w1 ℚ) (w1_ne_zero ℚ))
  trivial

-- 3. multP_mul_multP_le_intMult
example : True := by
  have h := multP_mul_multP_le_intMult (K := ℚ) (F := X 1) (G := X 2)
    (P := Projectivization.mk ℚ (w1 ℚ) (w1_ne_zero ℚ))
  trivial

-- 4. bezout_number
example : True := by
  have h := bezout_number (K := ℚ) (F := X 1) (G := X 2) (m := 1) (n := 1)
    (by simp) (by simp) (isHomogeneous_X _ _) (isHomogeneous_X _ _) relPrime_X1_X2
  trivial

-- 5. cone_additivity (d = 2 ≥ m+n = 2)
example : True := by
  have h := cone_additivity (K := ℂ) (F := X 1) (G := X 2) (m := 1) (n := 1)
    (by simp) (by simp) (isHomogeneous_X _ _) (isHomogeneous_X _ _) relPrime_X1_X2_C_w
    (d := 2) (by norm_num)
  trivial

-- 6. bezout_plane
example : True := by
  have h := bezout_plane (K := ℂ) (F := X 1) (G := X 2) (m := 1) (n := 1)
    (by simp) (by simp) (isHomogeneous_X _ _) (isHomogeneous_X _ _) relPrime_X1_X2_C_w
  trivial

-- 7. bezout_plane_distinct
example : True := by
  have h := bezout_plane_distinct (K := ℂ) (F := X 1) (G := X 2) (m := 1) (n := 1)
    (by simp) (by simp) (isHomogeneous_X _ _) (isHomogeneous_X _ _) relPrime_X1_X2_C_w
  trivial

-- 8. local_piece_eq_intMult
example : True := by
  have h := local_piece_eq_intMult (K := ℂ) (F := X 1) (G := X 2) (L := X 0) (m := 1) (n := 1)
    (isHomogeneous_X _ _) (isHomogeneous_X _ _) (isHomogeneous_X _ _)
    (P := Projectivization.mk ℂ (w1 ℂ) (w1_ne_zero ℂ))
    (x := w1 ℂ) (hx := w1_ne_zero ℂ) (hP := rfl)
    (hFx := by simp [w1]) (hGx := by simp [w1]) (hLx := by simp [w1])
  trivial

end PaperM
