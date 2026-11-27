import Mathlib
import PaperM.Graded
import PaperM.Defs

/-!
# General Cayley–Bacharach, general-position form (Paper M, job M5-GP)

Specification: `DESIGN_M4.md` §2.3, `CayleyBacharach_GP_Statement` in `PaperM/Defs.lean`.
Only M2 (`PaperM/Graded.lean`) is used: the dimension of `(F, G)_{m+n-3}` is computed from
`graded_finrank_boundary` and `finrank_quotPiece_add`; the independence hypothesis computes the
dimension of the space of forms through `Γ' = {P i | i ≠ j}`; the first space is contained in the
second, so they coincide.
-/

open MvPolynomial Module

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-- The degree-`d` part `(F, G)_d` of the ideal `(F, G)`, as a `K`-subspace of `S`. -/
noncomputable def idealPiece (F G : S) (d : ℕ) : Submodule K S :=
  (Ideal.span {F, G}).restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d

instance (F G : S) (d : ℕ) : FiniteDimensional K (idealPiece F G d) :=
  Submodule.finiteDimensional_of_le inf_le_right

instance (Γ : Set (Fin 3 → K)) (d : ℕ) : FiniteDimensional K (formsThrough Γ d) :=
  Submodule.finiteDimensional_of_le (S₁ := formsThrough Γ d)
    (S₂ := homogeneousSubmodule (Fin 3) K d) (fun _ h => (show _ ∧ _ from h).1)

/-! ## Target 1: the dimension identity -/

/-- **Target 1.** `dim (F, G)_{m+n-3} + (m n - 1) = C(m+n-1, 2)` (written with `d + 3 = m + n`,
so `C(d+2, 2) = C(m+n-1, 2)`). -/
theorem finrank_idealPiece_boundary {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {d : ℕ} (hd : d + 3 = m + n) :
    finrank K (idealPiece F G d) + (m * n - 1) = (d + 2).choose 2 := by
  have h1 := finrank_quotPiece_add (Ideal.span {F, G}) d
  have h2 := graded_finrank_boundary hF0 hG0 hF hG hFG hm hn hd
  unfold idealPiece
  omega

/-- **Target 1**, in the subtraction form of the brief:
`dim (F, G)_{m+n-3} = C(m+n-1, 2) - (m n - 1)`. -/
theorem finrank_idealPiece_eq {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h3 : 3 ≤ m + n) :
    finrank K (idealPiece F G (m + n - 3)) = (m + n - 1).choose 2 - (m * n - 1) := by
  have := finrank_idealPiece_boundary hF0 hG0 hF hG hFG hm hn (d := m + n - 3) (by omega)
  rw [show m + n - 3 + 2 = m + n - 1 by omega] at this
  omega

/-! ## Target 2: the general-position Cayley–Bacharach theorem -/

/-- Every element of `(F, G)` vanishes at a common zero of `F` and `G`. -/
theorem eval_eq_zero_of_mem_span {F G H : S} {v : Fin 3 → K} (hF : eval v F = 0)
    (hG : eval v G = 0) (hH : H ∈ Ideal.span {F, G}) : eval v H = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hH
  simp [hF, hG]

/-- `(F, G)_d ⊆ I_Γ(d)` when `F` and `G` vanish on `Γ`. -/
theorem idealPiece_le_formsThrough {F G : S} {Γ : Set (Fin 3 → K)}
    (hΓ : ∀ v ∈ Γ, eval v F = 0 ∧ eval v G = 0) (d : ℕ) :
    idealPiece F G d ≤ formsThrough Γ d := by
  rintro H ⟨hI, hH⟩
  exact ⟨hH, fun v hv => eval_eq_zero_of_mem_span (hΓ v hv).1 (hΓ v hv).2 hI⟩

theorem card_subtype_ne {N : ℕ} (j : Fin N) : Fintype.card {i : Fin N // i ≠ j} = N - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- **Key equality.** Under the hypotheses of the GP theorem, `I_{Γ'}(m+n-3) = (F, G)_{m+n-3}`. -/
theorem formsThrough_eq_idealPiece {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (h3 : 3 ≤ m + n) (P : Fin (m * n) → Fin 3 → K) (j : Fin (m * n))
    (hP : ∀ i, eval (P i) F = 0 ∧ eval (P i) G = 0)
    (hind : ImposesIndependentConditions (fun i : {i // i ≠ j} => P i.1) (m + n - 3)) :
    formsThrough (Set.range fun i : {i // i ≠ j} => P i.1) (m + n - 3) =
      idealPiece F G (m + n - 3) := by
  have hmn : 0 < m * n := Fin.pos j
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hmn)
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hmn)
  have hle : idealPiece F G (m + n - 3) ≤
      formsThrough (Set.range fun i : {i // i ≠ j} => P i.1) (m + n - 3) := by
    apply idealPiece_le_formsThrough
    rintro v ⟨i, rfl⟩
    exact hP i.1
  have h1 := finrank_idealPiece_boundary hF0 hG0 hF hG hFG hm hn (d := m + n - 3) (by omega)
  unfold ImposesIndependentConditions at hind
  rw [card_subtype_ne] at hind
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- **Target 2, membership form.** Every form of degree `m+n-3` through `Γ'` lies in `(F, G)`. -/
theorem mem_span_of_cayleyBacharach_GP {F G E : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (h3 : 3 ≤ m + n) (P : Fin (m * n) → Fin 3 → K) (j : Fin (m * n))
    (hP : ∀ i, eval (P i) F = 0 ∧ eval (P i) G = 0)
    (hind : ImposesIndependentConditions (fun i : {i // i ≠ j} => P i.1) (m + n - 3))
    (hE : E.IsHomogeneous (m + n - 3)) (hEP : ∀ i, i ≠ j → eval (P i) E = 0) :
    E ∈ Ideal.span {F, G} := by
  have hmem : E ∈ formsThrough (Set.range fun i : {i // i ≠ j} => P i.1) (m + n - 3) := by
    refine ⟨hE, ?_⟩
    rintro v ⟨i, rfl⟩
    exact hEP i.1 i.2
  rw [formsThrough_eq_idealPiece hF0 hG0 hF hG hFG h3 P j hP hind] at hmem
  exact hmem.1

/-- **Target 2: Cayley–Bacharach, general-position form** (`DESIGN_M4.md` §2.3).
Any field.  `F`, `G` nonzero forms of degrees `m`, `n` with no common factor, `3 ≤ m + n`, both
vanishing at the `m n` points `P i`; if the points other than `P j` impose independent conditions on
forms of degree `m + n - 3`, then every form `E` of that degree through them vanishes at `P j`. -/
theorem cayleyBacharach_GP {F G E : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (h3 : 3 ≤ m + n) (P : Fin (m * n) → Fin 3 → K) (j : Fin (m * n))
    (hP : ∀ i, eval (P i) F = 0 ∧ eval (P i) G = 0)
    (hind : ImposesIndependentConditions (fun i : {i // i ≠ j} => P i.1) (m + n - 3))
    (hE : E.IsHomogeneous (m + n - 3)) (hEP : ∀ i, i ≠ j → eval (P i) E = 0) :
    eval (P j) E = 0 :=
  eval_eq_zero_of_mem_span (hP j).1 (hP j).2
    (mem_span_of_cayleyBacharach_GP hF0 hG0 hF hG hFG h3 P j hP hind hE hEP)

/-- The M4-S statement `CayleyBacharach_GP_Statement` holds over every field. -/
theorem cayleyBacharach_GP_statement (K : Type*) [Field K] : CayleyBacharach_GP_Statement K :=
  fun _F _G _E _m _n P j hF0 hG0 hF hG hFG h3 hP hind hE hEP =>
    ⟨mem_span_of_cayleyBacharach_GP hF0 hG0 hF hG hFG h3 P j hP hind hE hEP,
      cayleyBacharach_GP hF0 hG0 hF hG hFG h3 P j hP hind hE hEP⟩

/-! ## Target 3: forms of degree `≤ m + n - 3` -/

/-- A form of degree `s` with `1 ≤ s` vanishes at the origin. -/
theorem eval_zero_of_isHomogeneous {E : S} {s : ℕ} (hE : E.IsHomogeneous s) (hs : 1 ≤ s) :
    eval 0 E = 0 := by
  rw [MvPolynomial.eval_zero]
  exact hE.coeff_eq_zero (by simp; omega)

/-- **Target 3: Cayley–Bacharach, general-position form, all degrees `≤ m + n - 3`.**
Under the hypotheses of `cayleyBacharach_GP`, every form of degree `s ≤ m + n - 3` vanishing at all
`P i` with `i ≠ j` vanishes at `P j`.  (Proof: if `P j ≠ 0`, pick a coordinate `x_k` with
`x_k(P j) ≠ 0` and apply `cayleyBacharach_GP` to `x_k^(m+n-3-s) · E`; if `P j = 0`, a form of positive
degree vanishes there, and a constant vanishing at some `P i`, `i ≠ j`, is zero.) -/
theorem cayleyBacharach_GP_le {F G E : S} {m n s : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (h3 : 3 ≤ m + n) (P : Fin (m * n) → Fin 3 → K) (j : Fin (m * n))
    (hP : ∀ i, eval (P i) F = 0 ∧ eval (P i) G = 0)
    (hind : ImposesIndependentConditions (fun i : {i // i ≠ j} => P i.1) (m + n - 3))
    (hE : E.IsHomogeneous s) (hs : s + 3 ≤ m + n) (hEP : ∀ i, i ≠ j → eval (P i) E = 0) :
    eval (P j) E = 0 := by
  by_cases hPj : P j = 0
  · rcases Nat.eq_zero_or_pos s with rfl | hs1
    · -- `E` is a constant; it vanishes at some `P i` with `i ≠ j`, because `m n ≥ 2`.
      have hE0 : E = C (coeff 0 E) := totalDegree_eq_zero_iff_eq_C.mp
        ((totalDegree_zero_iff_isHomogeneous (p := E)).mpr hE)
      have hmn : 2 ≤ m * n := by
        have hmn0 : 0 < m * n := Fin.pos j
        have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hmn0)
        have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hmn0)
        nlinarith
      obtain ⟨i, hij⟩ : ∃ i : Fin (m * n), i ≠ j := by
        by_cases h0 : (j : ℕ) = 0
        · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 (by simp [Fin.ext_iff] at h; omega)⟩
      have := hEP i hij
      rw [hE0, eval_C] at this
      rw [hE0, eval_C, this]
    · rw [hPj]
      exact eval_zero_of_isHomogeneous hE hs1
  · obtain ⟨k, hk⟩ : ∃ k, P j k ≠ 0 := by
      by_contra h
      push Not at h
      exact hPj (funext h)
    set e := m + n - 3 - s
    have hE' : (X k ^ e * E).IsHomogeneous (m + n - 3) := by
      have := ((isHomogeneous_X K k).pow e).mul hE
      rwa [show 1 * e + s = m + n - 3 by omega] at this
    have h := cayleyBacharach_GP hF0 hG0 hF hG hFG h3 P j hP hind hE'
      (fun i hi => by simp [hEP i hi])
    simp only [map_mul, map_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hk)

/-! ## Target 4: the cubic specialisation (`m = n = 3`, `j = 8`) -/

/-- For forms `F`, `G` of the same degree `d`, `(F, G)_d = span_K {F, G}`. -/
theorem mem_span_pair_of_mem_ideal_same_degree {F G E : S} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (hE : E.IsHomogeneous d) (hI : E ∈ Ideal.span {F, G}) :
    E ∈ Submodule.span K {F, G} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hI
  have h := homogeneousComponent_eq_self hE
  rw [map_add, mul_comm a, mul_comm b, homogeneousComponent_mul_of_isHomogeneous hF,
    homogeneousComponent_mul_of_isHomogeneous hG, if_pos le_rfl, if_pos le_rfl, Nat.sub_self,
    homogeneousComponent_zero, homogeneousComponent_zero] at h
  rw [mul_comm a, mul_comm b, ← h, Submodule.mem_span_pair]
  exact ⟨coeff 0 a, coeff 0 b, by simp only [smul_eq_C_mul]; ring⟩

/-- `ImposesIndependentConditions` depends only on the set of points and the number of indices. -/
theorem imposesIndependentConditions_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → Fin 3 → K} {Q : κ → Fin 3 → K} (hr : Set.range P = Set.range Q)
    (hc : Fintype.card ι = Fintype.card κ) {d : ℕ} :
    ImposesIndependentConditions P d ↔ ImposesIndependentConditions Q d := by
  unfold ImposesIndependentConditions
  rw [hr, hc]

/-- **Target 4: the published cubic theorem's shape, for coprime pencils.**  Two coprime cubics
`F`, `G` through nine points `P 0, …, P 8`, where `P 0, …, P 7` impose independent conditions on
cubics (for eight points: no five collinear and not all on a conic).  Then every cubic through
`P 0, …, P 7` is in `span_K {F, G}` and vanishes at `P 8`.  (Compare `PlaneCubic.mem_span_of_eight`,
which needs only linear independence of `F`, `G` instead of `IsRelPrime`; see `DESIGN_M4.md` §3.) -/
theorem cayleyBacharach_cubic {F G E : S} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3) (hFG : IsRelPrime F G)
    (P : Fin 9 → Fin 3 → K) (hP : ∀ i, eval (P i) F = 0 ∧ eval (P i) G = 0)
    (hind : ImposesIndependentConditions (fun i : Fin 8 => P i.castSucc) 3)
    (hE : E.IsHomogeneous 3) (hEP : ∀ i : Fin 8, eval (P i.castSucc) E = 0) :
    E ∈ Submodule.span K {F, G} ∧ eval (P 8) E = 0 := by
  have hind' : ImposesIndependentConditions
      (fun i : {i : Fin (3 * 3) // i ≠ Fin.last 8} => P i.1) (3 + 3 - 3) := by
    refine (imposesIndependentConditions_congr ?_ ?_).mp hind
    · ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.castSucc, Fin.castSucc_ne_last i⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨i.castPred hi, by simp⟩
    · rw [card_subtype_ne]; simp
  have hEP' : ∀ i : Fin (3 * 3), i ≠ Fin.last 8 → eval (P i) E = 0 := by
    intro i hi
    have := hEP (i.castPred hi)
    simpa using this
  have hmem := mem_span_of_cayleyBacharach_GP (m := 3) (n := 3) hF0 hG0 hF hG hFG (by norm_num)
    P (Fin.last 8) hP hind' hE hEP'
  exact ⟨mem_span_pair_of_mem_ideal_same_degree hF hG hE hmem,
    cayleyBacharach_GP (m := 3) (n := 3) hF0 hG0 hF hG hFG (by norm_num) P (Fin.last 8) hP hind'
      hE hEP'⟩

end PaperM
