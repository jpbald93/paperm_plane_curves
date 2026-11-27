import Mathlib
import PaperM.Graded
import PaperM.Defs
import PaperM.CBGeneral
import PaperM.Noether

/-!
# The general Cayley–Bacharach theorem (Paper M, job M5-FULL)

Specification: `CayleyBacharach_Statement` in `PaperM/Defs.lean`, `DESIGN_M4.md` §2.1, §2.2, §2.4.

Route.  `DESIGN_M4.md` §2.4 passes to `B = S ⧸ (F, G, L)` and uses the socle of the Artinian
complete intersection (D4).  Here the socle step is replaced by a direct Koszul (syzygy) argument
in `S` itself, which needs neither the auxiliary line `L` nor Gorenstein duality:

* **K1** (`mem_of_linear_mul_mem`, the "socle step"): if `M₁`, `M₂` are coprime linear forms,
  `Y` is a form of degree `s` with `s + 3 ≤ m + n`, and `M₁ Y, M₂ Y ∈ (F, G)`, then `Y ∈ (F, G)`.
  Write `M₁ Y = A F + B G`, `M₂ Y = C F + D G` with homogeneous cofactors.  Then
  `(M₂ A − M₁ C) F = (M₁ D − M₂ B) G`, so `G ∣ M₂ A − M₁ C`, a form of degree `s + 2 − m < n`;
  hence `M₂ A = M₁ C` and likewise `M₂ B = M₁ D`.  So `M₁ ∣ A`, `M₁ ∣ B`, and cancelling `M₁`
  gives `Y ∈ (F, G)`.  (This is exactly the statement that the socle of `S/(F,G,L)` lives in
  degree `≥ m + n − 2`, in the form the brief asks for.)
* **K2**: through every point `P ≠ 0` pass two coprime linear forms.
* **K3** (`cayleyBacharach`): `M_k E` vanishes on all of `Γ`, so lies in `(F, G)` by AF+BG reduced
  (`mem_of_vanishes_and_distinct'`), so `E ∈ (F, G)` by K1, so `E(P j) = 0`.
-/

open MvPolynomial Module

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-! ## K1: the socle step -/

/-- A form of degree `e < n` divisible by a nonzero form of degree `n` is zero. -/
theorem eq_zero_of_dvd_of_lt {G X : S} {n e : ℕ} (hG0 : G ≠ 0) (hG : G.IsHomogeneous n)
    (hX : X.IsHomogeneous e) (he : e < n) (hdvd : G ∣ X) : X = 0 := by
  by_contra hX0
  obtain ⟨h, rfl⟩ := hdvd
  have hh : h ≠ 0 := by rintro rfl; exact hX0 (mul_zero _)
  have h1 := hX.totalDegree hX0
  rw [totalDegree_mul_of_isDomain hG0 hh, hG.totalDegree hG0] at h1
  omega

/-- **K1 (socle step).**  `M₁`, `M₂` coprime linear forms, `Y` a form of degree `s` with
`s + 3 ≤ m + n`.  If `M₁ Y` and `M₂ Y` lie in `(F, G)`, then `Y ∈ (F, G)`. -/
theorem mem_of_linear_mul_mem {F G M₁ M₂ Y : S} {m n s : ℕ} (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hM₁ : M₁.IsHomogeneous 1) (hM₂ : M₂.IsHomogeneous 1) (hM₁0 : M₁ ≠ 0)
    (hM : IsRelPrime M₁ M₂) (hY : Y.IsHomogeneous s) (hs : s + 3 ≤ m + n)
    (h₁ : M₁ * Y ∈ Ideal.span {F, G}) (h₂ : M₂ * Y ∈ Ideal.span {F, G}) :
    Y ∈ Ideal.span {F, G} := by
  have hY₁ : (M₁ * Y).IsHomogeneous (s + 1) := by
    simpa [add_comm] using hM₁.mul hY
  have hY₂ : (M₂ * Y).IsHomogeneous (s + 1) := by
    simpa [add_comm] using hM₂.mul hY
  obtain ⟨A, B, hA, hB, hAm, hBn, hAB⟩ := exists_homog_cofactors hF hG hY₁ h₁
  obtain ⟨C', D, hC, hD, hCm, hDn, hCD⟩ := exists_homog_cofactors hF hG hY₂ h₂
  -- the syzygy
  have hsyz : (M₂ * A - M₁ * C') * F = (M₁ * D - M₂ * B) * G := by
    linear_combination (-M₂) * hAB + M₁ * hCD
  have hX : M₂ * A - M₁ * C' = 0 := by
    by_cases hsm : s + 1 < m
    · rw [hAm hsm, hCm hsm]; ring
    · have hXh : (M₂ * A - M₁ * C').IsHomogeneous (1 + (s + 1 - m)) := by
        have h1 := hM₂.mul hA
        have h2 := hM₁.mul hC
        exact h1.sub h2
      have hlt : 1 + (s + 1 - m) < n := by omega
      refine eq_zero_of_dvd_of_lt hG0 hG hXh hlt ?_
      have hdvd : G ∣ (M₂ * A - M₁ * C') * F := ⟨M₁ * D - M₂ * B, by rw [hsyz, mul_comm]⟩
      exact hFG.symm.dvd_of_dvd_mul_right hdvd
  have hX' : M₁ * D - M₂ * B = 0 := by
    rw [hX, zero_mul] at hsyz
    exact (mul_eq_zero.mp hsyz.symm).resolve_right hG0
  obtain ⟨A', rfl⟩ : M₁ ∣ A :=
    hM.dvd_of_dvd_mul_left ⟨C', by linear_combination hX⟩
  obtain ⟨B', rfl⟩ : M₁ ∣ B :=
    hM.dvd_of_dvd_mul_left ⟨D, by linear_combination -hX'⟩
  have : M₁ * Y = M₁ * (A' * F + B' * G) := by rw [hAB]; ring
  rw [mul_left_cancel₀ hM₁0 this]
  exact Ideal.mem_span_pair.mpr ⟨A', B', rfl⟩

/-! ## K2: two coprime linear forms through a point -/

/-- The linear form `v_i X_j - v_j X_i`; it vanishes at `v`. -/
noncomputable def lineThrough (v : Fin 3 → K) (i j : Fin 3) : S := C (v i) * X j - C (v j) * X i

theorem lineThrough_isHomogeneous (v : Fin 3 → K) (i j : Fin 3) :
    (lineThrough v i j).IsHomogeneous 1 :=
  (isHomogeneous_scaledX (v i) j).sub (isHomogeneous_scaledX (v j) i)

theorem eval_lineThrough (v : Fin 3 → K) (i j : Fin 3) : eval v (lineThrough v i j) = 0 := by
  simp [lineThrough]; ring

theorem coeff_lineThrough (v : Fin 3 → K) {i j k : Fin 3} (hki : k ≠ i) :
    coeff (Finsupp.single k 1) (lineThrough v i j) = if j = k then v i else 0 := by
  simp only [lineThrough, coeff_sub, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
  rw [if_neg (Ne.symm hki)]
  split_ifs <;> simp

theorem lineThrough_ne_zero {v : Fin 3 → K} {i j : Fin 3} (hi : v i ≠ 0) (hji : j ≠ i) :
    lineThrough v i j ≠ 0 := by
  intro h
  have := coeff_lineThrough v (j := j) hji
  rw [h, coeff_zero, if_pos rfl] at this
  exact hi this.symm

/-- If `v_i ≠ 0` and `i, j, k` are distinct, the two linear forms `v_i X_j - v_j X_i` and
`v_i X_k - v_k X_i` through `v` have no common factor. -/
theorem isRelPrime_lineThrough {v : Fin 3 → K} {i j k : Fin 3} (hi : v i ≠ 0) (hji : j ≠ i)
    (hki : k ≠ i) (hjk : j ≠ k) : IsRelPrime (lineThrough v i j) (lineThrough v i k) := by
  intro d ⟨a, ha⟩ ⟨b, hb⟩
  have h1 := lineThrough_ne_zero hi hji
  have h2 := lineThrough_ne_zero hi hki
  have hd0 : d ≠ 0 := by rintro rfl; exact h1 (by rw [ha, zero_mul])
  have ha0 : a ≠ 0 := by rintro rfl; exact h1 (by rw [ha, mul_zero])
  have hb0 : b ≠ 0 := by rintro rfl; exact h2 (by rw [hb, mul_zero])
  have dega := congrArg totalDegree ha
  have degb := congrArg totalDegree hb
  rw [(lineThrough_isHomogeneous v i j).totalDegree h1, totalDegree_mul_of_isDomain hd0 ha0] at dega
  rw [(lineThrough_isHomogeneous v i k).totalDegree h2, totalDegree_mul_of_isDomain hd0 hb0] at degb
  by_cases hd : d.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C] at hd
    rw [hd]
    have hc : coeff 0 d ≠ 0 := by intro hc; apply hd0; rw [hd, hc, map_zero]
    exact (Ne.isUnit hc).map C
  · exfalso
    have hA : a = C (coeff 0 a) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hB : b = C (coeff 0 b) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have key : lineThrough v i j * C (coeff 0 b) = lineThrough v i k * C (coeff 0 a) := by
      rw [ha, hb, ← hA, ← hB]; ring
    have := congrArg (coeff (Finsupp.single k 1)) key
    rw [mul_comm, mul_comm (lineThrough v i k), coeff_C_mul, coeff_C_mul, coeff_lineThrough v hki, coeff_lineThrough v hki,
      if_neg hjk, if_pos rfl, mul_zero] at this
    have hα : coeff 0 a = 0 := (mul_eq_zero.mp this.symm).resolve_right hi
    exact ha0 (by rw [hA, hα, map_zero])

/-- **K2.** Through every nonzero point pass two coprime linear forms. -/
theorem exists_two_lines_through {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ M₁ M₂ : S, M₁.IsHomogeneous 1 ∧ M₂.IsHomogeneous 1 ∧ M₁ ≠ 0 ∧ IsRelPrime M₁ M₂ ∧
      eval v M₁ = 0 ∧ eval v M₂ = 0 := by
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
  obtain ⟨j, k, hji, hki, hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  exact ⟨_, _, lineThrough_isHomogeneous v i j, lineThrough_isHomogeneous v i k,
    lineThrough_ne_zero hi hji, isRelPrime_lineThrough hi hji hki hjk,
    eval_lineThrough v i j, eval_lineThrough v i k⟩

/-! ## K3: the general Cayley–Bacharach theorem -/

section Main

variable [IsAlgClosed K]

/-- **Cayley–Bacharach, membership form.**  Under the hypotheses of `cayleyBacharach`,
`E ∈ (F, G)`. -/
theorem mem_span_of_cayleyBacharach {F G E : S} {m n s : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (hE : E.IsHomogeneous s) (hs : s + 3 ≤ m + n) (hEP : ∀ i, i ≠ j → eval (P i) E = 0) :
    E ∈ Ideal.span {F, G} := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hM₁0, hM, hv₁, hv₂⟩ := exists_two_lines_through (hP.1.1 j)
  have key : ∀ M : S, M.IsHomogeneous 1 → eval (P j) M = 0 → M * E ∈ Ideal.span {F, G} := by
    intro M hM hMv
    refine mem_of_vanishes_and_distinct' hF0 hG0 hF hG hFG hP (hM.mul hE) fun i => ?_
    rw [map_mul]
    by_cases hij : i = j
    · rw [hij, hMv, zero_mul]
    · rw [hEP i hij, mul_zero]
  exact mem_of_linear_mul_mem hG0 hF hG hFG hM₁ hM₂ hM₁0 hM hE hs (key M₁ hM₁ hv₁)
    (key M₂ hM₂ hv₂)

/-- **The general Cayley–Bacharach theorem** (`DESIGN_M4.md` §2.1; EGH Thm CB4).
`K` algebraically closed; `F`, `G` nonzero forms of degrees `m`, `n` with no common factor,
meeting in `m n` pairwise distinct points `P i`.  A form `E` of degree `s` with `s + 3 ≤ m + n`
vanishing at every `P i` with `i ≠ j` vanishes at `P j`.  No general-position hypothesis. -/
theorem cayleyBacharach {F G E : S} {m n s : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (hE : E.IsHomogeneous s) (hs : s + 3 ≤ m + n) (hEP : ∀ i, i ≠ j → eval (P i) E = 0) :
    eval (P j) E = 0 :=
  eval_eq_zero_of_mem_span (hP.2 j).1 (hP.2 j).2
    (mem_span_of_cayleyBacharach hF0 hG0 hF hG hFG hP j hE hs hEP)

/-- The M4-S statement `CayleyBacharach_Statement` (`Defs.lean`) holds. -/
theorem cayleyBacharach_statement : CayleyBacharach_Statement K :=
  fun _F _G _E _m _n _s _P j hF0 hG0 hF hG hFG hP hE hs hEP =>
    cayleyBacharach hF0 hG0 hF hG hFG hP j hE hs hEP

end Main

/-! ## K4: corollaries -/

section Corollaries

variable [IsAlgClosed K]

/-- **Independence is a consequence** (`DESIGN_M4.md` §2.2): under the hypotheses of the general
theorem, `I_{Γ'}(m+n-3) = (F, G)_{m+n-3}` for `Γ' = Γ ∖ {P j}`. -/
theorem formsThrough_eq_idealPiece_of_distinct {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (h3 : 3 ≤ m + n) :
    formsThrough (Set.range fun i : {i // i ≠ j} => P i.1) (m + n - 3) =
      idealPiece F G (m + n - 3) := by
  apply le_antisymm
  · rintro E ⟨hE, hEP⟩
    exact ⟨mem_span_of_cayleyBacharach hF0 hG0 hF hG hFG hP j hE (by omega)
      (fun i hi => hEP _ ⟨⟨i, hi⟩, rfl⟩), hE⟩
  · apply idealPiece_le_formsThrough
    rintro v ⟨i, rfl⟩
    exact hP.2 i.1

/-- **`Γ ∖ {P j}` imposes independent conditions on forms of degree `m + n - 3`** — the
general-position hypothesis of `cayleyBacharach_GP` holds automatically. -/
theorem imposesIndependentConditions_of_distinct {F G : S} {m n : ℕ} (hF0 : F ≠ 0)
    (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (h3 : 3 ≤ m + n) :
    ImposesIndependentConditions (fun i : {i // i ≠ j} => P i.1) (m + n - 3) := by
  have hmn : 0 < m * n := Fin.pos j
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hmn)
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hmn)
  unfold ImposesIndependentConditions
  rw [formsThrough_eq_idealPiece_of_distinct hF0 hG0 hF hG hFG hP j h3, card_subtype_ne]
  exact finrank_idealPiece_boundary hF0 hG0 hF hG hFG hm hn (by omega)

/-- **`cayleyBacharach_GP` recovered**: in degree `m + n - 3` the general theorem is the
general-position theorem applied with the independence hypothesis *proved*
(`imposesIndependentConditions_of_distinct`) instead of assumed. -/
theorem cayleyBacharach_via_GP {F G E : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n))
    (h3 : 3 ≤ m + n) (hE : E.IsHomogeneous (m + n - 3)) (hEP : ∀ i, i ≠ j → eval (P i) E = 0) :
    eval (P j) E = 0 :=
  cayleyBacharach_GP hF0 hG0 hF hG hFG h3 P j hP.2
    (imposesIndependentConditions_of_distinct hF0 hG0 hF hG hFG hP j h3) hE hEP

/-- **Cubic Cayley–Bacharach, full form.**  Two coprime cubics meeting in nine distinct points
`P 0, …, P 8`: every cubic through `P 0, …, P 7` lies in `span_K {F, G}` and passes through `P 8`.
No general-position hypothesis on the eight points. -/
theorem cayleyBacharach_cubic_full {F G E : S} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3) (hFG : IsRelPrime F G)
    {P : Fin (3 * 3) → Fin 3 → K} (hP : MeetInDistinctPoints F G 3 3 P)
    (hE : E.IsHomogeneous 3) (hEP : ∀ i : Fin 8, eval (P i.castSucc) E = 0) :
    E ∈ Submodule.span K {F, G} ∧ eval (P 8) E = 0 := by
  have hEP' : ∀ i : Fin (3 * 3), i ≠ Fin.last 8 → eval (P i) E = 0 := by
    intro i hi
    simpa using hEP (i.castPred hi)
  have hmem := mem_span_of_cayleyBacharach (s := 3) hF0 hG0 hF hG hFG hP (Fin.last 8) hE
    (by norm_num) hEP'
  exact ⟨mem_span_pair_of_mem_ideal_same_degree hF hG hE hmem,
    eval_eq_zero_of_mem_span (hP.2 _).1 (hP.2 _).2 hmem⟩

/-- The general-position cubic theorem `cayleyBacharach_cubic` (M5-GP) applies to every pair of
coprime cubics meeting in nine distinct points: its hypothesis `hind` is automatic. -/
theorem cayleyBacharach_cubic_hind {F G : S} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3) (hFG : IsRelPrime F G)
    {P : Fin (3 * 3) → Fin 3 → K} (hP : MeetInDistinctPoints F G 3 3 P) :
    ImposesIndependentConditions (fun i : Fin 8 => P i.castSucc) 3 := by
  have h := imposesIndependentConditions_of_distinct hF0 hG0 hF hG hFG hP (Fin.last 8)
    (by norm_num)
  refine (imposesIndependentConditions_congr ?_ ?_).mpr h
  · ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.castSucc, Fin.castSucc_ne_last i⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i.castPred hi, by simp⟩
  · rw [card_subtype_ne]; simp

end Corollaries

end PaperM
