import Mathlib
import PaperM.Mult
import PaperM.Graded
import PaperM.Defs
import PaperM.Bridge

/-!
# Paper M, job M4 — Max Noether's AF+BG theorem

`S = K[X₀,X₁,X₂]`, `I = (F, G)`.

Route (not Fulton's induction; derived here):
* **Step B** (`mem_of_lineT_mul_mem`): if `L = X₀ + t X₁ + t² X₂` meets `V(F) ∩ V(G)` only in `0`
  (i.e. `(X₀,X₁,X₂)^N ⊆ (F, G, L)`), then `L` is a nonzerodivisor on `S ⧸ (F, G)` in *every*
  degree.  Proof: substitute `X₀ ↦ -(t X₁ + t² X₂)` (the map `killL t`, with kernel `(L)`); the
  images `F̄`, `Ḡ` are coprime because every common divisor divides `X₁^N` and `X₂^N`; then the
  Koszul argument `L p = aF + bG ⇒ p ∈ (F, G)` goes through.
* **Step A** (`exists_pow_le_colon`): Noether's conditions say that the colon ideal
  `{C | C H ∈ (F,G)}` has no nontrivial zero, so by the Nullstellensatz it contains `L^N`.
* Together: `L^N H ∈ (F, G)`, hence `H ∈ (F, G)` (`afbg`).
-/

open MvPolynomial

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-! ## Step B: the line `lineT t` is a nonzerodivisor modulo `(F, G)` -/

section StepB

/-- The substitution `X₀ ↦ -(t X₁ + t² X₂)`, `X₁ ↦ X₁`, `X₂ ↦ X₂` (restriction to `lineT t = 0`). -/
noncomputable def killL (t : K) : S →ₐ[K] S :=
  aeval ![-(C t * X 1 + C (t ^ 2) * X 2), X 1, X 2]

theorem killL_X0 (t : K) : killL t (X 0) = -(C t * X 1 + C (t ^ 2) * X 2) := by
  simp [killL]

theorem killL_X1 (t : K) : killL t (X 1) = X 1 := by simp [killL]

theorem killL_X2 (t : K) : killL t (X 2) = X 2 := by simp [killL]

theorem killL_C (t a : K) : killL t (C a) = C a := by simp [killL]

theorem killL_lineT (t : K) : killL t (lineT t) = 0 := by
  simp only [lineT, map_add, map_mul, killL_X0, killL_X1, killL_X2, killL_C]
  ring

theorem killL_comp_killL (t : K) : (killL t).comp (killL t) = killL t := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j
  · simp only [AlgHom.comp_apply]
    show killL t (killL t (X 0)) = killL t (X 0)
    rw [killL_X0]
    simp only [map_neg, map_add, map_mul, killL_X1, killL_X2, killL_C]
  · show killL t (killL t (X 1)) = killL t (X 1)
    rw [killL_X1, killL_X1]
  · show killL t (killL t (X 2)) = killL t (X 2)
    rw [killL_X2, killL_X2]

theorem killL_killL (t : K) (p : S) : killL t (killL t p) = killL t p :=
  congrArg (fun φ : S →ₐ[K] S => φ p) (killL_comp_killL t)

theorem X_sub_killL_mem (t : K) (j : Fin 3) : X j - killL t (X j) ∈ Ideal.span {lineT t} := by
  fin_cases j
  · have : X 0 - killL t (X 0) = lineT t := by rw [killL_X0, lineT]; ring
    simp only [Fin.zero_eta] at this ⊢
    rw [this]; exact Ideal.subset_span rfl
  · show X 1 - killL t (X 1) ∈ _
    rw [killL_X1, sub_self]; exact Ideal.zero_mem _
  · show X 2 - killL t (X 2) ∈ _
    rw [killL_X2, sub_self]; exact Ideal.zero_mem _

theorem sub_killL_mem (t : K) (p : S) : p - killL t p ∈ Ideal.span {lineT t} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [killL]
  | add p q hp hq =>
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]; ring
  | mul_X p j hp =>
    convert Ideal.add_mem _ (Ideal.mul_mem_right (X j) _ hp)
      (Ideal.mul_mem_left _ (killL t p) (X_sub_killL_mem t j)) using 1
    simp only [map_mul]; ring

theorem mem_span_lineT_of_killL_eq_zero {t : K} {p : S} (h : killL t p = 0) :
    p ∈ Ideal.span {lineT t} := by
  simpa [h] using sub_killL_mem t p

theorem lineT_ne_zero (t : K) : lineT t ≠ 0 := by
  intro h
  have := congrArg (eval (Pi.single 0 1 : Fin 3 → K)) h
  simp [eval_lineT] at this

theorem killL_isHomogeneous (t : K) {p : S} {k : ℕ} (hp : p.IsHomogeneous k) :
    (killL t p).IsHomogeneous k := by
  have h := IsHomogeneous.aeval (n := 1) hp (![-(C t * X 1 + C (t ^ 2) * X 2), X 1, X 2] : Fin 3 → S) (by
      intro i
      fin_cases i
      · exact ((isHomogeneous_scaledX t 1).add (isHomogeneous_scaledX (t ^ 2) 2)).neg
      · exact isHomogeneous_X K 1
      · exact isHomogeneous_X K 2)
  rw [one_mul] at h
  unfold killL
  exact h

/-- A common divisor of `X₁^N` and `X₂^N` is a unit. -/
theorem isUnit_of_dvd_X1_X2 {d : S} {N : ℕ} (h1 : d ∣ X 1 ^ N) (h2 : d ∣ X 2 ^ N) :
    IsUnit d := by
  by_contra hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact pow_ne_zero N (X_ne_zero (1 : Fin 3)) (zero_dvd_iff.mp h1)
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  have hq1 : q ∣ X 1 := hq.prime.dvd_of_dvd_pow (hqd.trans h1)
  have hq2 : q ∣ X 2 := hq.prime.dvd_of_dvd_pow (hqd.trans h2)
  have hass : Associated q (X 1) := hq.associated_of_dvd (X_prime (i := (1 : Fin 3))).irreducible hq1
  have h12 : (X 1 : S) ∣ X 2 := hass.symm.dvd.trans hq2
  rw [X_dvd_X] at h12
  exact absurd h12 (by decide)

theorem X_pow_mem_span_killL {F G : S} {t : K} {N : ℕ}
    (hN : idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, lineT t}) (j : Fin 3)
    (hj : killL t (X j) = X j) :
    (X j : S) ^ N ∈ Ideal.span {killL t F, killL t G} := by
  have hmem : (X j : S) ^ N ∈ Ideal.span {F, G, lineT t} :=
    hN (homog_mem_idealOfVars_pow (isHomogeneous_X_pow j N))
  obtain ⟨a, r, hr, hq⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hr
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have := congrArg (killL t) hq
  rw [map_pow, hj] at this
  rw [this]
  simp only [map_add, map_mul, killL_lineT, mul_zero, add_zero]
  exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩

/-- **Step B.** If `(X₀,X₁,X₂)^N ⊆ (F, G, L)` for `L = lineT t` and `deg F ≥ 1`, then `L` is a
nonzerodivisor on `S ⧸ (F, G)`: `L p ∈ (F, G) ⇒ p ∈ (F, G)`, for every `p` (no degree bound). -/
theorem mem_of_lineT_mul_mem {F G : S} {m : ℕ} (hm : 1 ≤ m)
    (hF : F.IsHomogeneous m) {t : K} {N : ℕ}
    (hN : idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, lineT t}) {p : S}
    (hp : lineT t * p ∈ Ideal.span {F, G}) : p ∈ Ideal.span {F, G} := by
  set k := killL t
  obtain ⟨α₁, β₁, h₁⟩ := Ideal.mem_span_pair.mp (X_pow_mem_span_killL hN 1 (killL_X1 t))
  obtain ⟨α₂, β₂, h₂⟩ := Ideal.mem_span_pair.mp (X_pow_mem_span_killL hN 2 (killL_X2 t))
  have hrel : IsRelPrime (k F) (k G) := by
    intro d hdF hdG
    apply isUnit_of_dvd_X1_X2 (N := N)
    · rw [← h₁]; exact dvd_add (dvd_mul_of_dvd_right hdF _) (dvd_mul_of_dvd_right hdG _)
    · rw [← h₂]; exact dvd_add (dvd_mul_of_dvd_right hdF _) (dvd_mul_of_dvd_right hdG _)
  have hkG : k G ≠ 0 := by
    intro h0
    rw [h0, isRelPrime_zero_right] at hrel
    obtain ⟨r, hr, hrF⟩ := (isUnit_iff_eq_C_of_isReduced).mp hrel
    have hkF := killL_isHomogeneous t hF
    rw [hrF] at hkF
    have := hkF.inj_right (isHomogeneous_C (Fin 3) r) (by simpa using hr.ne_zero)
    omega
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hp
  have hk0 : k a * k F + k b * k G = 0 := by
    have := congrArg k hab
    rw [map_mul, killL_lineT, zero_mul, map_add, map_mul, map_mul] at this
    exact this
  have hdvd : k G ∣ k a * k F := ⟨-k b, by linear_combination hk0⟩
  obtain ⟨c, hc⟩ := hrel.symm.dvd_of_dvd_mul_right hdvd
  have hb : k b = -(c * k F) := by
    have : k G * (c * k F + k b) = 0 := by linear_combination hk0 - k F * hc
    have := (mul_eq_zero.mp this).resolve_left hkG
    linear_combination this
  have hc1 : k a = k G * k c := by
    have := congrArg k hc
    rwa [killL_killL, map_mul, killL_killL] at this
  have hc2 : k b = -(k F * k c) := by
    have := congrArg k hb
    rwa [killL_killL, map_neg, map_mul, killL_killL, mul_comm] at this
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp
    (mem_span_lineT_of_killL_eq_zero (p := a - G * k c) (by
      rw [map_sub, map_mul, killL_killL, hc1, sub_self]))
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.mp
    (mem_span_lineT_of_killL_eq_zero (p := b + F * k c) (by
      rw [map_add, map_mul, killL_killL, hc2]; ring))
  have : lineT t * p = lineT t * (a' * F + b' * G) := by
    rw [← hab]; linear_combination (-F) * ha' - G * hb'
  rw [mul_left_cancel₀ (lineT_ne_zero t) this]
  exact Ideal.mem_span_pair.mpr ⟨a', b', rfl⟩

theorem mem_of_lineT_pow_mul_mem {F G : S} {m : ℕ} (hm : 1 ≤ m)
    (hF : F.IsHomogeneous m) {t : K} {N : ℕ}
    (hN : idealOfVars (Fin 3) K ^ N ≤ Ideal.span {F, G, lineT t}) (k : ℕ) {p : S}
    (hp : lineT t ^ k * p ∈ Ideal.span {F, G}) : p ∈ Ideal.span {F, G} := by
  induction k generalizing p with
  | zero => simpa using hp
  | succ k ih =>
    apply mem_of_lineT_mul_mem hm hF hN
    apply ih
    rw [← mul_assoc, ← pow_succ]; exact hp

end StepB

/-! ## Step A: Noether's conditions put a power of `L` into the colon ideal -/

section StepA

variable [IsAlgClosed K]

/-- **Step A.** If Noether's condition holds at every point of `V(F) ∩ V(G)`, then every linear
form `L` (indeed every polynomial vanishing at `0`) has a power `L^N` with `L^N H ∈ (F, G)`.
(The colon ideal `(F,G) : H` has no zero except `0`; Nullstellensatz.) -/
theorem exists_pow_mul_mem_of_noether {F G H : S} (hN : NoetherConditions F G H) {L : S}
    (hL0 : eval 0 L = 0) : ∃ N, L ^ N * H ∈ Ideal.span {F, G} := by
  set J : Ideal S := (Ideal.span {F, G}).colon {H}
  have hmemJ : ∀ C, C ∈ J ↔ C * H ∈ Ideal.span {F, G} := fun C => by
    simp [J, Submodule.mem_colon_singleton, smul_eq_mul]
  have hL : L ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hFJ : F ∈ J := (hmemJ F).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    have hGJ : G ∈ J := (hmemJ G).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    by_cases hx0 : x = 0
    · subst hx0; simpa [coe_aeval_eq_eval] using hL0
    · exfalso
      obtain ⟨C, k, -, hC, hCH⟩ := hN x ⟨hx0, by simpa [coe_aeval_eq_eval] using hx F hFJ,
        by simpa [coe_aeval_eq_eval] using hx G hGJ⟩
      exact hC (by simpa [coe_aeval_eq_eval] using hx C ((hmemJ C).mpr hCH))
  obtain ⟨N, hN⟩ := hL
  exact ⟨N, (hmemJ _).mp hN⟩

end StepA

/-! ## AF+BG -/

section AFBG

/-- Cofactors of the right degrees, from bare membership (`(F, G)` is homogeneous). -/
theorem exists_homog_cofactors {F G H : S} {m n l : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous l) (hmem : H ∈ Ideal.span {F, G}) :
    ∃ A B : S, A.IsHomogeneous (l - m) ∧ B.IsHomogeneous (l - n) ∧
      (l < m → A = 0) ∧ (l < n → B = 0) ∧ H = A * F + B * G := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  have h := congrArg (homogeneousComponent l) hab
  rw [homogeneousComponent_eq_self hH, map_add, mul_comm a, mul_comm b,
    homogeneousComponent_mul_of_isHomogeneous hF, homogeneousComponent_mul_of_isHomogeneous hG]
    at h
  refine ⟨if m ≤ l then homogeneousComponent (l - m) a else 0,
    if n ≤ l then homogeneousComponent (l - n) b else 0, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · intro hl; rw [if_neg (by omega)]
  · intro hl; rw [if_neg (by omega)]
  · rw [← h]
    split_ifs <;> ring

/-- The line `lineT t` has no zero on `V(F) ∩ V(G)` other than `0`, for a suitable `t`
(`K` infinite; `F`, `G` coprime so that the intersection is finite). -/
theorem exists_lineT_missing [Infinite K] {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) :
    ∃ t : K, ∀ v : Fin 3 → K, eval v F = 0 → eval v G = 0 → eval v (lineT t) = 0 → v = 0 := by
  obtain ⟨t, ht⟩ := exists_t_ne_zero (isectSet_finite hF0 hG0 hF hG hFG).toFinset
  refine ⟨t, fun v hvF hvG hvL => ?_⟩
  by_contra hv
  have hP : Projectivization.mk K v hv ∈ isectSet F G :=
    ⟨(onCurve_mk_iff hF v hv).mpr hvF, (onCurve_mk_iff hG v hv).mpr hvG⟩
  apply ht _ ((Set.Finite.mem_toFinset _).mpr hP)
  rw [← eval_lineT]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← hc, Units.smul_def, eval_smul_of_isHomogeneous (lineT_isHomogeneous t), hvL, mul_zero]

variable [IsAlgClosed K]

/-- **AF+BG, membership form.** -/
theorem mem_span_of_noether {F G H : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hN : NoetherConditions F G H) : H ∈ Ideal.span {F, G} := by
  by_cases hm : m = 0
  · -- `F` is a nonzero constant, so `(F, G) = ⊤`
    subst hm
    have hFc : F = C (coeff 0 F) := by
      rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_zero_iff_isHomogeneous]; exact hF
    generalize coeff 0 F = c at hFc
    subst hFc
    have hc : c ≠ 0 := by rintro rfl; exact hF0 (map_zero _)
    have : H = (C c⁻¹ * H) * C c := by
      rw [mul_assoc, mul_comm H, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨t, hmiss⟩ := exists_lineT_missing hF0 hG0 hF hG hFG
  obtain ⟨N, hNle⟩ := exists_idealOfVars_pow_le hmiss
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_of_noether hN (L := lineT t) (by rw [eval_lineT]; simp)
  exact mem_of_lineT_pow_mul_mem (by omega) hF hNle k hk

/-- **Max Noether's Fundamental Theorem (AF+BG)**, Target 3. -/
theorem afbg : AFBG_Statement K := by
  intro F G H m n l hF0 hG0 hF hG hFG hH hN
  exact exists_homog_cofactors hF hG hH (mem_span_of_noether hF0 hG0 hF hG hFG hN)

/-- Alias. -/
theorem noether_afbg : AFBG_Statement K := afbg

end AFBG

/-! ## Target 1: the local form of Noether's condition -/

section Local

/-- If an algebra endomorphism `φ` of `S` moves each variable only modulo the ideal `I`, it moves
every polynomial only modulo `I`. -/
theorem sub_endo_mem (φ : S →ₐ[K] S) (I : Ideal S) (hX : ∀ j, X j - φ (X j) ∈ I) (p : S) :
    p - φ p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]; ring
  | mul_X p j hp =>
    convert Ideal.add_mem _ (Ideal.mul_mem_right (X j) _ hp)
      (Ideal.mul_mem_left _ (φ p) (hX j)) using 1
    simp only [map_mul]; ring

/-- `S → K[X_j : j ≠ i] → S`: setting `X_i = 1`. -/
noncomputable def setOne (i : Fin 3) : S →ₐ[K] S := (rename Subtype.val).comp (dehom i)

theorem sub_setOne_mem (i : Fin 3) (p : S) : p - setOne i p ∈ Ideal.span {X i - 1} := by
  apply sub_endo_mem
  intro j
  simp only [setOne, AlgHom.comp_apply, dehom, aeval_X, dehomVar]
  split_ifs with h
  · subst h; simp only [map_one]; exact Ideal.subset_span rfl
  · simp

/-- Homogenisation to degree `D` with respect to `X_i`. -/
noncomputable def homogTo (i : Fin 3) (D : ℕ) (s : S) : S :=
  ∑ e ∈ Finset.range (D + 1), X i ^ (D - e) * homogeneousComponent e s

theorem homogTo_isHomogeneous (i : Fin 3) (D : ℕ) (s : S) : (homogTo i D s).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro e he
  have he' : e ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have := (isHomogeneous_X_pow (R := K) i (D - e)).mul (homogeneousComponent_isHomogeneous e s)
  rwa [Nat.sub_add_cancel he'] at this

theorem homogTo_sub_mem (i : Fin 3) {D : ℕ} (s : S) (hD : s.totalDegree ≤ D) :
    homogTo i D s - s ∈ Ideal.span {X i - 1} := by
  have hs : s = ∑ e ∈ Finset.range (D + 1), homogeneousComponent e s := by
    conv_lhs => rw [← sum_homogeneousComponent s]
    apply Finset.sum_subset
    · intro e he; simp only [Finset.mem_range] at he ⊢; omega
    · intro e _ he
      simp only [Finset.mem_range, not_lt] at he
      exact homogeneousComponent_eq_zero _ _ (by omega)
  have key : homogTo i D s - s = ∑ e ∈ Finset.range (D + 1),
      (X i ^ (D - e) * homogeneousComponent e s - homogeneousComponent e s) := by
    rw [Finset.sum_sub_distrib, ← hs, homogTo]
  rw [key]
  refine Ideal.sum_mem _ fun e _ => ?_
  rw [← sub_one_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (sub_one_dvd_pow_sub_one _ _))

variable {F G H : MvPolynomial (Fin 3) K} {m n l : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)

include hF hG in
/-- From an affine relation `s H ∈ (F, G, X_i - 1)` with `s(x) ≠ 0` at the point `x` (`x_i = 1`),
produce a homogeneous `C` with `C(v) ≠ 0` and `C H ∈ (F, G)` (`v = v_i x`). -/
theorem noetherCondAt_of_affine (hH : H.IsHomogeneous l) {v : Fin 3 → K} {i : Fin 3}
    (hi : v i ≠ 0) {s : S} (hs : eval ((v i)⁻¹ • v) s ≠ 0)
    (hsH : s * H ∈ affIdeal F G (X i : S)) : NoetherCondAt F G H v := by
  set D := s.totalDegree + 1
  set C0 := homogTo i D s
  have hC0 : C0.IsHomogeneous D := homogTo_isHomogeneous i D s
  have hdiff : C0 - s ∈ Ideal.span {X i - 1} := homogTo_sub_mem i s (by omega)
  have hspan_le : Ideal.span {X i - 1} ≤ affIdeal F G (X i : S) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact L_sub_one_mem_affIdeal F G (X i : S)
  have hC0H : C0 * H ∈ affIdeal F G (X i : S) := by
    have : C0 * H = s * H + (C0 - s) * H := by ring
    rw [this]
    exact Ideal.add_mem _ hsH (Ideal.mul_mem_right _ _ (hspan_le hdiff))
  obtain ⟨a, r, hr, hpa⟩ := Ideal.mem_span_insert.mp hC0H
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hr
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hpc : C0 * H - c * (X i - 1) ∈ Ideal.span {F, G} := by
    rw [hpa, show a * F + (b * G + c * (X i - 1)) - c * (X i - 1) = a * F + b * G by ring]
    exact Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩
  obtain ⟨k, hk⟩ := exists_L_pow_mul_mem hF hG (isHomogeneous_X K i) (d := D + l) (by omega)
    (hC0.mul hH) hpc
  refine ⟨X i ^ k * C0, k + D, (isHomogeneous_X_pow i k).mul hC0, ?_, by rwa [mul_assoc]⟩
  have hx : eval ((v i)⁻¹ • v) (X i - 1 : S) = 0 := by simp [hi]
  have hev : eval ((v i)⁻¹ • v) C0 = eval ((v i)⁻¹ • v) s := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hdiff
    have := congrArg (eval ((v i)⁻¹ • v)) hq
    rw [map_mul, hx, mul_zero, map_sub] at this
    exact (sub_eq_zero.mp this.symm)
  rw [eval_smul_of_isHomogeneous hC0] at hev
  rw [map_mul, map_pow, eval_X]
  refine mul_ne_zero (pow_ne_zero _ hi) fun h0 => hs ?_
  rw [← hev, h0, mul_zero]

include hF hG in
/-- **Target 1 (chart form).** For `v i ≠ 0`, Noether's condition at `[v]` is equivalent to
`H_* ∈ (F_*, G_*) 𝒪_P` in the local ring `Loc i q = K[X_j : j ≠ i]_{𝔪_q}` of the chart `i`
(`q = affPt v i`, `F_* = locMap i q F`: dehomogenise at `X_i = 1`, then localise). -/
theorem noetherCondAt_iff_chart (hH : H.IsHomogeneous l) (v : Fin 3 → K) (i : Fin 3)
    (hi : v i ≠ 0) :
    NoetherCondAt F G H v ↔ locMap i (affPt v i) H ∈
      Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G} := by
  set q := affPt v i
  constructor
  · rintro ⟨C, k, hC, hCv, hCH⟩
    have hu : IsUnit (locMap i q C) := (isUnit_locMap_iff v i hi hC).mpr hCv
    have h1 : locMap i q C * locMap i q H ∈
        Ideal.span {locMap i q F, locMap i q G} := by
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hCH
      rw [← map_mul, ← hab, map_add, map_mul, map_mul]
      exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩
    have := Ideal.mul_mem_left _ (↑hu.unit⁻¹) h1
    rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
  · intro hmem
    have hspan : Ideal.span {locMap i q F, locMap i q G} =
        Ideal.map (algebraMap (MvPolynomial (Aff i) K) (Loc i q))
          (Ideal.span {dehom i F, dehom i G}) := by
      rw [Ideal.map_span, Set.image_pair]; rfl
    rw [hspan] at hmem
    obtain ⟨⟨⟨x, hx⟩, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff
      (ptIdeal i q).primeCompl (Loc i q)).mp hmem
    have hxs' : algebraMap _ (Loc i q) (s * dehom i H) = algebraMap _ (Loc i q) x := by
      rw [map_mul, mul_comm]; exact hxs
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (ptIdeal i q).primeCompl (Loc i q)).mp hxs'
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
    set s' : MvPolynomial (Aff i) K := (c : MvPolynomial (Aff i) K) * s
    have hs'q : eval q s' ≠ 0 := by
      have h := (c * s).2
      exact fun h0 => h h0
    have hrel0 : s' * dehom i H = (c : MvPolynomial (Aff i) K) * a * dehom i F +
        (c : MvPolynomial (Aff i) K) * b * dehom i G := by
      rw [← hab] at hc; simp only [s']; linear_combination hc
    clear_value s'
    obtain ⟨A, B, hrel⟩ : ∃ A B, s' * dehom i H = A * dehom i F + B * dehom i G := ⟨_, _, hrel0⟩
    -- push back to `S`
    set ρ : MvPolynomial (Aff i) K →ₐ[K] S := rename Subtype.val
    have hρ : ∀ P : S, ρ (dehom i P) - P ∈ affIdeal F G (X i : S) := by
      intro P
      have h := sub_setOne_mem (K := K) i P
      have hle : Ideal.span {X i - 1} ≤ affIdeal F G (X i : S) := by
        rw [Ideal.span_le, Set.singleton_subset_iff]; exact L_sub_one_mem_affIdeal F G (X i : S)
      have := hle h
      rw [← neg_sub]; exact neg_mem this
    have hsH : ρ s' * H ∈ affIdeal F G (X i : S) := by
      have e : ρ s' * H = ρ A * F + ρ B * G + (ρ s' * (H - ρ (dehom i H)) +
          ρ A * (ρ (dehom i F) - F) + ρ B * (ρ (dehom i G) - G)) := by
        have := congrArg ρ hrel
        rw [map_mul, map_add, map_mul, map_mul] at this
        linear_combination this
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (F_mem_affIdeal F G _))
        (Ideal.mul_mem_left _ _ (G_mem_affIdeal F G _))) ?_
      refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_)
        (Ideal.mul_mem_left _ _ (hρ F))) (Ideal.mul_mem_left _ _ (hρ G))
      rw [← neg_sub]; exact neg_mem (hρ H)
    refine noetherCondAt_of_affine hF hG hH hi (s := ρ s') ?_ hsH
    have : ((v i)⁻¹ • v) ∘ Subtype.val = q := by
      funext j; simp [q, affPt, div_eq_inv_mul]
    rw [eval_rename, this]; exact hs'q

/-- On a form of degree `e`, `H ↦ H(t v)` is `H(v) t^e`. -/
theorem aeval_tv_of_isHomogeneous (v : Fin 3 → K) {p : S} {e : ℕ} (hp : p.IsHomogeneous e) :
    aeval (fun i => Polynomial.C (v i) * Polynomial.X) p =
      Polynomial.C (eval v p) * Polynomial.X ^ e := by
  have h := aeval_mul_of_isHomogeneous hp (Polynomial.X : Polynomial K)
    (fun i => Polynomial.C (v i))
  have h2 : aeval (fun i => Polynomial.C (v i)) p = Polynomial.C (eval v p) := by
    have := aeval_algebraMap_apply (B := Polynomial K) v p
    rw [aeval_eq_eval, Polynomial.algebraMap_eq] at this
    exact this
  rw [show (fun i => Polynomial.C (v i) * Polynomial.X) =
    (fun i => Polynomial.X * Polynomial.C (v i)) from funext fun _ => mul_comm _ _, h, h2,
    mul_comm]

theorem mem_pointIdeal_iff_of_isHomogeneous (v : Fin 3 → K) {p : S} {e : ℕ}
    (hp : p.IsHomogeneous e) : p ∈ pointIdeal v ↔ eval v p = 0 := by
  rw [pointIdeal, RingHom.mem_ker, aeval_tv_of_isHomogeneous v hp]
  constructor
  · intro h
    have := congrArg (fun r => Polynomial.coeff r e) h
    simpa using this
  · intro h; rw [h, map_zero, zero_mul]

/-- A polynomial outside the point ideal has a homogeneous component not vanishing at `v`. -/
theorem exists_component_ne_zero (v : Fin 3 → K) {s : S} (hs : s ∉ pointIdeal v) :
    ∃ e, eval v (homogeneousComponent e s) ≠ 0 := by
  by_contra h
  push Not at h
  apply hs
  rw [← sum_homogeneousComponent s]
  refine Ideal.sum_mem _ fun e _ => ?_
  rw [mem_pointIdeal_iff_of_isHomogeneous v (homogeneousComponent_isHomogeneous e s)]
  exact h e

include hF hG in
/-- **Target 1 (`S_𝔭` form, John's `NoetherCondAtLocal`).** For a form `H`, Noether's condition at
`[v]` is equivalent to `H ∈ (F, G) S_𝔭` where `𝔭` is the homogeneous prime of the point.
(This is dependency D6 of `DESIGN_M4.md`.) Any field; `v` arbitrary. -/
theorem noetherCondAt_iff_local (hH : H.IsHomogeneous l) (v : Fin 3 → K) :
    NoetherCondAt F G H v ↔ NoetherCondAtLocal F G H v := by
  constructor
  · rintro ⟨C, k, hC, hCv, hCH⟩
    have hCp : C ∉ pointIdeal v := by
      rw [mem_pointIdeal_iff_of_isHomogeneous v hC]; exact hCv
    have hu : IsUnit (algebraMap S (LocalAt v) C) :=
      IsLocalization.map_units (LocalAt v) (⟨C, hCp⟩ : (pointIdeal v).primeCompl)
    have h1 : algebraMap S (LocalAt v) C * algebraMap S (LocalAt v) H ∈ localIdeal F G v := by
      rw [← map_mul]; exact Ideal.mem_map_of_mem _ hCH
    have := Ideal.mul_mem_left _ (↑hu.unit⁻¹) h1
    rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
  · intro hmem
    obtain ⟨⟨⟨x, hx⟩, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff
      (pointIdeal v).primeCompl (LocalAt v)).mp hmem
    have hxs' : algebraMap S (LocalAt v) (s * H) = algebraMap S (LocalAt v) x := by
      rw [map_mul, mul_comm]; exact hxs
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (pointIdeal v).primeCompl (LocalAt v)).mp hxs'
    have hcs : ((c * s : (pointIdeal v).primeCompl) : S) * H ∈ Ideal.span {F, G} := by
      rw [Submonoid.coe_mul, mul_assoc, hc]; exact Ideal.mul_mem_left _ _ hx
    obtain ⟨e, he⟩ := exists_component_ne_zero v (c * s).2
    refine ⟨homogeneousComponent e ((c * s : (pointIdeal v).primeCompl) : S), e,
      homogeneousComponent_isHomogeneous _ _, he, ?_⟩
    have := homogeneousComponent_mem_span_pair hF hG hcs (e + l)
    rw [mul_comm, homogeneousComponent_mul_of_isHomogeneous hH, if_pos (by omega),
      Nat.add_sub_cancel, mul_comm] at this
    exact this

end Local

/-! ## Target 4a: the multiplicity bound implies Noether's conditions -/

section MultBound

section LocalRingLemma

variable {R : Type*} [CommRing R]

theorem one_add_length_quot_le {B A : Ideal R} (hBA : B ≤ A) (hne : ¬ A ≤ B) :
    1 + Module.length R (R ⧸ A) ≤ Module.length R (R ⧸ B) := by
  let φ := Submodule.factor hBA
  have hex := Module.length_eq_add_of_exact (LinearMap.ker φ).subtype φ
    (Submodule.subtype_injective _) (Submodule.factor_surjective hBA)
    (LinearMap.exact_subtype_ker_map φ)
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hne
  have hmem : (Submodule.Quotient.mk x : R ⧸ B) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk x : R ⧸ A) = 0
    rwa [Submodule.Quotient.mk_eq_zero]
  have hne0 : (⟨_, hmem⟩ : LinearMap.ker φ) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    change (Submodule.Quotient.mk x : R ⧸ B) = 0 at this
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact hxB this
  have : Nontrivial (LinearMap.ker φ) := ⟨⟨_, 0, hne0⟩⟩
  have h1 : 1 ≤ Module.length R (LinearMap.ker φ) :=
    Order.one_le_iff_pos.mpr Module.length_pos
  rw [hex]
  gcongr

variable [IsLocalRing R] [IsNoetherianRing R]

/-- In a Noetherian local ring, `length_R (R ⧸ J) ≤ r` forces `𝔪^r ⊆ J` (Nakayama). -/
theorem maximalIdeal_pow_le_of_length_le (J : Ideal R) (r : ℕ)
    (h : Module.length R (R ⧸ J) ≤ r) : IsLocalRing.maximalIdeal R ^ r ≤ J := by
  set 𝔪 := IsLocalRing.maximalIdeal R
  have key : ∀ k : ℕ, 𝔪 ^ k ≤ J ∨ (k : ℕ∞) ≤ Module.length R (R ⧸ (J ⊔ 𝔪 ^ k)) := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      by_cases hk1 : 𝔪 ^ (k + 1) ≤ J
      · left; exact hk1
      rcases ih with hk | hk
      · exact absurd ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans hk) hk1
      right
      have hle : J ⊔ 𝔪 ^ (k + 1) ≤ J ⊔ 𝔪 ^ k :=
        sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ k)) _
      have hne : ¬ J ⊔ 𝔪 ^ k ≤ J ⊔ 𝔪 ^ (k + 1) := by
        intro hge
        apply hk1
        have hN : 𝔪 ^ k ≤ J := by
          apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := 𝔪)
            (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _)
          rw [smul_eq_mul, ← pow_succ']
          exact le_sup_right.trans hge
        exact (Ideal.pow_le_pow_right (Nat.le_succ k)).trans hN
      have := one_add_length_quot_le hle hne
      calc ((k + 1 : ℕ) : ℕ∞) = 1 + (k : ℕ∞) := by push_cast; ring
        _ ≤ 1 + Module.length R (R ⧸ (J ⊔ 𝔪 ^ k)) := by gcongr
        _ ≤ _ := this
  rcases key r with hr | hr
  · exact hr
  · by_contra hJ
    have hne : ¬ J ⊔ 𝔪 ^ r ≤ J := fun h' => hJ (le_sup_right.trans h')
    have := one_add_length_quot_le (le_sup_left : J ≤ J ⊔ 𝔪 ^ r) hne
    have h2 : 1 + (r : ℕ∞) ≤ r := by
      calc 1 + (r : ℕ∞) ≤ 1 + Module.length R (R ⧸ (J ⊔ 𝔪 ^ r)) := by gcongr
        _ ≤ _ := this
        _ ≤ r := h
    have : ((1 + r : ℕ) : ℕ∞) ≤ r := by exact_mod_cast h2
    norm_cast at this
    omega

end LocalRingLemma

theorem mem_pointIdeal_pow_of_le_multAt (v : Fin 3 → K) (H : S) {r : ℕ}
    (hr : r ≤ multAt v H) : H ∈ pointIdeal v ^ r := by
  by_cases hb : BddAbove {r : ℕ | H ∈ pointIdeal v ^ r}
  · have hmem := Nat.sSup_mem ⟨0, by simp⟩ hb
    exact Ideal.pow_le_pow_right hr hmem
  · obtain ⟨r', hr', hrr'⟩ := not_bddAbove_iff.mp hb r
    exact Ideal.pow_le_pow_right hrr'.le hr'

/-- **Target 4a, pointwise.** `I(P; F, G) ≤ mult_P(H)` implies Noether's condition at `P`
(`𝔪^{I} ⊆ (F, G) S_𝔭` by Nakayama, and `H ∈ 𝔭^{mult}`).  Any field. -/
theorem noetherCondAt_of_multBound {F G H : S} {m n l : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous l) (v : Fin 3 → K)
    (h : intersectionMult F G v ≤ (multAt v H : ℕ∞)) : NoetherCondAt F G H v := by
  rw [noetherCondAt_iff_local hF hG hH]
  have hfin : intersectionMult F G v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfin
  have hrM : r ≤ multAt v H := by
    rw [← hr] at h; exact_mod_cast h
  have hle := maximalIdeal_pow_le_of_length_le (localIdeal F G v) r
    (by rw [hr]; rfl)
  apply hle
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (mem_pointIdeal_pow_of_le_multAt v H hrM)

/-- `MultBoundOnIntersection ⇒ NoetherConditions` (forms; any field). -/
theorem noetherConditions_of_multBound {F G H : S} {m n l : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous l) (h : MultBoundOnIntersection F G H) :
    NoetherConditions F G H :=
  fun v hv => noetherCondAt_of_multBound hF hG hH v (h v hv)

/-- **Target 4a (`afbg_of_multBound`).** AF+BG under the sufficient condition
`I(P; F, G) ≤ mult_P(H)` at every `P ∈ V(F) ∩ V(G)`. -/
theorem afbg_of_multBound [IsAlgClosed K] {F G H : S} {m n l : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hH : H.IsHomogeneous l) (h : MultBoundOnIntersection F G H) :
    ∃ A B : S, A.IsHomogeneous (l - m) ∧ B.IsHomogeneous (l - n) ∧
      (l < m → A = 0) ∧ (l < n → B = 0) ∧ H = A * F + B * G :=
  afbg F G H m n l hF0 hG0 hF hG hFG hH (noetherConditions_of_multBound hF hG hH h)

end MultBound

/-! ## Target 2: AF+BG in the reduced (transversal) case; Target 4b -/

section Reduced

theorem one_add_lengthK_quot_le {R : Type*} [CommRing R] [Algebra K R] {B A : Ideal R}
    (hBA : B ≤ A) (hne : ¬ A ≤ B) :
    1 + Module.length K (R ⧸ A) ≤ Module.length K (R ⧸ B) := by
  let φ := (Submodule.factor hBA).restrictScalars K
  have hex := Module.length_eq_add_of_exact (LinearMap.ker φ).subtype φ
    (Submodule.subtype_injective _) (Submodule.factor_surjective hBA)
    (LinearMap.exact_subtype_ker_map φ)
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hne
  have hmem : (Submodule.Quotient.mk x : R ⧸ B) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk x : R ⧸ A) = 0
    rwa [Submodule.Quotient.mk_eq_zero]
  have hne0 : (⟨_, hmem⟩ : LinearMap.ker φ) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    change (Submodule.Quotient.mk x : R ⧸ B) = 0 at this
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact hxB this
  have : Nontrivial (LinearMap.ker φ) := ⟨⟨_, 0, hne0⟩⟩
  have h1 : 1 ≤ Module.length K (LinearMap.ker φ) :=
    Order.one_le_iff_pos.mpr Module.length_pos
  rw [hex]
  gcongr

/-- At a transversal point (`I(P; F, G) = 1`), Noether's condition is just `H(P) = 0`
(the local ideal `(f, g)` is the maximal ideal).  Any field. -/
theorem noetherCondAt_of_transversal {F G H : S} {m n l : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous l) {v : Fin 3 → K} (hv : v ≠ 0)
    (h1 : intMult (Projectivization.mk K v hv) F G = 1) (hHv : eval v H = 0) :
    NoetherCondAt F G H v := by
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
  rw [intMult_chart_independent _ hF hG v hv rfl i hi] at h1
  rw [noetherCondAt_iff_chart hF hG hH v i hi]
  set q := affPt v i
  have hle : IsLocalRing.maximalIdeal (Loc i q) ≤
      Ideal.span {locMap i q F, locMap i q G} := by
    by_contra hne
    have hJ : Ideal.span {locMap i q F, locMap i q G} ≤ IsLocalRing.maximalIdeal (Loc i q) :=
      IsLocalRing.le_maximalIdeal (by
        intro htop
        have h0 : intMultAt v i F G = 0 := by
          rw [intMultAt, chartMult, length_quot_eq_zero_iff]; exact htop
        rw [h0] at h1; exact zero_ne_one h1)
    have := one_add_lengthK_quot_le (K := K) hJ hne
    rw [length_quot_maximalIdeal] at this
    change _ ≤ intMultAt v i F G at this
    rw [h1] at this
    exact absurd this (by norm_num)
  exact hle (locMap_eval_eq_zero_mem_max v i hi hH hHv)

variable [IsAlgClosed K]

/-- **Target 2 (AF+BG, reduced case).** If every intersection point of `F` and `G` is transversal
(`I(P; F, G) = 1`), then every form vanishing on `V(F) ∩ V(G)` lies in `(F, G)`, with cofactors
of the right degrees.  Equivalently: the homogeneous ideal of the reduced point set is `(F, G)`
in every degree. -/
theorem afbg_reduced {F G H : S} {m n l : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hH : H.IsHomogeneous l) (htr : ∀ P ∈ isectSet F G, intMult P F G = 1)
    (hvan : VanishesOnIntersection F G H) :
    ∃ A B : S, A.IsHomogeneous (l - m) ∧ B.IsHomogeneous (l - n) ∧
      (l < m → A = 0) ∧ (l < n → B = 0) ∧ H = A * F + B * G := by
  refine afbg F G H m n l hF0 hG0 hF hG hFG hH fun v hv => ?_
  exact noetherCondAt_of_transversal hF hG hH hv.1
    (htr _ ⟨(onCurve_mk_iff hF v hv.1).mpr hv.2.1, (onCurve_mk_iff hG v hv.1).mpr hv.2.2⟩)
    (hvan v hv)

/-- `m n` distinct common zeros of coprime `F`, `G` are all of `V(F) ∩ V(G)`, and every
intersection is transversal (Bézout). -/
theorem meetInDistinct_spec {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) :
    (∀ Q ∈ isectSet F G, intMult Q F G = 1) ∧
      ∀ Q ∈ isectSet F G, ∃ i, Q = Projectivization.mk K (P i) (hP.1.1 i) := by
  classical
  set Z := (isectSet_finite hF0 hG0 hF hG hFG).toFinset
  set img := Finset.univ.image fun i => Projectivization.mk K (P i) (hP.1.1 i)
  have hsub : img ⊆ Z := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [Set.Finite.mem_toFinset]
    exact ⟨(onCurve_mk_iff hF _ _).mpr (hP.2 i).1, (onCurve_mk_iff hG _ _).mpr (hP.2 i).2⟩
  have hinj : Function.Injective fun i => Projectivization.mk K (P i) (hP.1.1 i) := by
    intro i j hij
    by_contra hne
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hij
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact hP.1.1 i ha.symm
    exact hP.1.2 j i (Ne.symm hne) ⟨a, ha0, ha.symm⟩
  have hcard_img : img.card = m * n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hB := bezout_plane hF0 hG0 hF hG hFG
  have hcardZ : Z.card ≤ m * n := by
    rw [← hB, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun Q hQ => ?_
    rw [Set.Finite.mem_toFinset] at hQ
    have h1 := one_le_intMult Q hF hG hQ.1 hQ.2
    have h2 := intMult_ne_top hF0 hG0 hF hG hFG Q
    have : (1 : ℕ∞) ≤ ((intMult Q F G).toNat : ℕ∞) := by rwa [ENat.natCast_toNat h2]
    exact_mod_cast this
  have heq : img = Z := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨(bezout_plane_distinct hF0 hG0 hF hG hFG).mpr (le_antisymm hcardZ
    (hcard_img ▸ Finset.card_le_card hsub)), fun Q hQ => ?_⟩
  have : Q ∈ img := heq ▸ (Set.Finite.mem_toFinset _).mpr hQ
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp this
  exact ⟨i, rfl⟩

/-- **`AFBG_Reduced_Statement`** (John's `Defs.lean` statement) holds. -/
theorem afbg_reduced_statement : AFBG_Reduced_Statement K := by
  intro F G H m n l P hF0 hG0 hF hG hFG hP hH hHP
  obtain ⟨htr, hall⟩ := meetInDistinct_spec hF0 hG0 hF hG hFG hP
  obtain ⟨A, B, -, -, -, -, hAB⟩ := afbg_reduced hF0 hG0 hF hG hFG hH htr (by
    intro v hv
    obtain ⟨i, hi⟩ := hall _ ⟨(onCurve_mk_iff hF v hv.1).mpr hv.2.1,
      (onCurve_mk_iff hG v hv.1).mpr hv.2.2⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hi
    rw [← ha, eval_smul_of_isHomogeneous hH, hHP i, mul_zero])
  rw [hAB]
  exact Ideal.mem_span_pair.mpr ⟨A, B, rfl⟩

/-- `F`, `G` coprime forms of degrees `m`, `n` meeting in `m n` distinct points `P i`: a form `H`
of any degree vanishing at all `P i` lies in `(F, G)`. -/
theorem mem_of_vanishes_and_distinct' {F G H : S} {m n s : ℕ}
    {P : Fin (m * n) → Fin 3 → K} (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) (hP : MeetInDistinctPoints F G m n P)
    (hH : H.IsHomogeneous s) (hHP : ∀ i, eval (P i) H = 0) : H ∈ Ideal.span {F, G} :=
  afbg_reduced_statement F G H m n s P hF0 hG0 hF hG hFG hP hH hHP

/-- **Target 4b (`mem_of_vanishes_and_distinct`)**, in the form the brief gives (the form M5 uses).
The bound `s + 3 ≤ m + n` is not needed. It is accepted and ignored here; see
`mem_of_vanishes_and_distinct'`. -/
theorem mem_of_vanishes_and_distinct {F G H : S} {m n s : ℕ}
    {P : Fin (m * n) → Fin 3 → K} (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G) (hP : MeetInDistinctPoints F G m n P)
    (hH : H.IsHomogeneous s) (_hs : s + 3 ≤ m + n) (hHP : ∀ i, eval (P i) H = 0) :
    H ∈ Ideal.span {F, G} :=
  mem_of_vanishes_and_distinct' hF0 hG0 hF hG hFG hP hH hHP

end Reduced

end PaperM
