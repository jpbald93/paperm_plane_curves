import Mathlib
import PaperM.Defs
import PaperM.Mult
import PaperM.Bridge
import PaperM.CBGeneral
import PaperM.Reduced

/-!
# Layer 9 bridges (Paper M verification battery, new file; no existing proof touched)

Each lemma ties a locally defined notion of Paper M to the standard Mathlib notion it stands for:

* `sameProjPoint_iff_mk_eq`      : `SameProjPoint v w`  ↔ equality in `Projectivization K (Fin 3 → K)`
* `distinctProjPoints_iff`       : `DistinctProjPoints P` ↔ the points `[P i] ∈ ℙ²` are pairwise distinct
* `distinctProjPoints_iff_injective` : … ↔ `i ↦ [P i]` is injective
* `isCommonZero_iff`             : `IsCommonZero F G v` ↔ `v ≠ 0 ∧ v ∈ zeroLocus K (span {F, G})`
* `mem_isectSet_iff`             : `P ∈ isectSet F G` ↔ `P.rep ∈ zeroLocus K (span {F, G})`
* `onCurve_iff_rep`              : `OnCurve P F` ↔ `eval P.rep F = 0`
* `formsThrough_eq_vanishingIdeal` : `formsThrough Γ d = vanishingIdeal K Γ ⊓ S_d` (Mathlib's
                                   `MvPolynomial.vanishingIdeal`, `homogeneousSubmodule`)
* `idealPiece_eq`                : `idealPiece F G d = (span {F, G}) ⊓ S_d`
* `pointIdeal_le_vanishingIdeal` : `pointIdeal v ≤ vanishingIdeal K {v}`
* `mem_pointIdeal_iff_vanishingIdeal` : for forms, `pointIdeal v` and `vanishingIdeal K {v}` agree
* `exactlyMeetIn_of_meetInDistinctPoints` : the CB hypothesis implies the textbook
                                   "V(F) ∩ V(G) is exactly {P i}" (`ExactlyMeetIn`, otherwise unused)
* `chartMult_eq_length`          : `chartMult` is literally Fulton's `dim_K 𝒪_q(𝔸²) ⧸ (f, g)`
                                   (length over `K` of the localisation at the maximal ideal of `q`)
-/

namespace PaperM

open MvPolynomial

variable {K : Type*} [Field K]

/-- `SameProjPoint` is equality of points of `ℙ²` (Mathlib's `Projectivization`). -/
theorem sameProjPoint_iff_mk_eq {v w : Fin 3 → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    SameProjPoint v w ↔ Projectivization.mk K v hv = Projectivization.mk K w hw := by
  rw [Projectivization.mk_eq_mk_iff' K v w hv hw, SameProjPoint]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c⁻¹, ?_⟩
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hv (by rw [← ha, zero_smul])
    refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]

/-- `DistinctProjPoints` says exactly that the points `[P i] ∈ ℙ²(K)` are pairwise distinct. -/
theorem distinctProjPoints_iff {N : ℕ} (P : Fin N → Fin 3 → K) (hP : ∀ i, P i ≠ 0) :
    DistinctProjPoints P ↔
      ∀ i j, i ≠ j → Projectivization.mk K (P i) (hP i) ≠ Projectivization.mk K (P j) (hP j) := by
  unfold DistinctProjPoints
  rw [and_iff_right hP]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [sameProjPoint_iff_mk_eq (hP i) (hP j)]

/-- `DistinctProjPoints` ↔ `i ↦ [P i]` is an injective map `Fin N → ℙ²(K)`. -/
theorem distinctProjPoints_iff_injective {N : ℕ} (P : Fin N → Fin 3 → K) (hP : ∀ i, P i ≠ 0) :
    DistinctProjPoints P ↔ Function.Injective fun i => Projectivization.mk K (P i) (hP i) := by
  rw [distinctProjPoints_iff P hP]
  constructor
  · intro h i j hij
    by_contra hne
    exact h i j hne hij
  · intro h i j hij heq
    exact hij (h heq)

/-- `IsCommonZero F G v` ↔ `v` is a nonzero point of Mathlib's `zeroLocus` of `(F, G)`. -/
theorem isCommonZero_iff (F G : MvPolynomial (Fin 3) K) (v : Fin 3 → K) :
    IsCommonZero F G v ↔ v ≠ 0 ∧ v ∈ zeroLocus K (Ideal.span {F, G}) := by
  unfold IsCommonZero
  refine and_congr_right fun _ => ?_
  rw [mem_zeroLocus_iff]
  constructor
  · rintro ⟨hF, hG⟩ p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro x (rfl | rfl)
      · simpa [coe_aeval_eq_eval] using hF
      · simpa [coe_aeval_eq_eval] using hG
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [coe_aeval_eq_eval] using h F (Ideal.subset_span (by simp))
    · simpa [coe_aeval_eq_eval] using h G (Ideal.subset_span (by simp))

/-- `OnCurve P F` is vanishing at the chosen representative (definitional; independent of the
representative for forms, by `onCurve_mk_iff`). -/
theorem onCurve_iff_rep (P : Projectivization K (Fin 3 → K)) (F : MvPolynomial (Fin 3) K) :
    OnCurve P F ↔ eval P.rep F = 0 := Iff.rfl

/-- `isectSet F G` is the set of points of `ℙ²` whose representative lies in Mathlib's
`zeroLocus` of `(F, G)`. -/
theorem mem_isectSet_iff (F G : MvPolynomial (Fin 3) K) (P : Projectivization K (Fin 3 → K)) :
    P ∈ isectSet F G ↔ P.rep ∈ zeroLocus K (Ideal.span {F, G}) := by
  have := (isCommonZero_iff F G P.rep).trans (and_iff_right P.rep_nonzero)
  rw [← this]
  exact ⟨fun h => ⟨P.rep_nonzero, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- `formsThrough Γ d` is the degree-`d` part of Mathlib's `vanishingIdeal K Γ`. -/
theorem formsThrough_eq_vanishingIdeal (Γ : Set (Fin 3 → K)) (d : ℕ) :
    formsThrough Γ d =
      (vanishingIdeal K Γ : Ideal (MvPolynomial (Fin 3) K)).restrictScalars K ⊓
        homogeneousSubmodule (Fin 3) K d := by
  ext H
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, mem_vanishingIdeal_iff,
    mem_homogeneousSubmodule]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- `idealPiece F G d` is the degree-`d` part of the ideal `(F, G)` (definitional). -/
theorem idealPiece_eq (F G : MvPolynomial (Fin 3) K) (d : ℕ) :
    idealPiece F G d =
      (Ideal.span {F, G}).restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d := rfl

/-- The homogeneous point ideal is contained in Mathlib's vanishing ideal of `{v}`. -/
theorem pointIdeal_le_vanishingIdeal (v : Fin 3 → K) :
    pointIdeal v ≤ (vanishingIdeal K {v} : Ideal (MvPolynomial (Fin 3) K)) := by
  intro p hp
  rw [mem_vanishingIdeal_iff]
  rintro x rfl
  have h : (aeval (fun i => Polynomial.C (x i) * Polynomial.X) p : Polynomial K) = 0 := hp
  have h1 := congrArg (Polynomial.eval 1) h
  rw [Polynomial.eval_zero, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply,
    MvPolynomial.comp_aeval] at h1
  simpa using h1

/-- For a form, membership in `pointIdeal v` is membership in Mathlib's `vanishingIdeal K {v}`. -/
theorem mem_pointIdeal_iff_vanishingIdeal (v : Fin 3 → K) {p : MvPolynomial (Fin 3) K} {e : ℕ}
    (hp : p.IsHomogeneous e) :
    p ∈ pointIdeal v ↔ p ∈ (vanishingIdeal K {v} : Ideal (MvPolynomial (Fin 3) K)) := by
  rw [mem_pointIdeal_iff_of_isHomogeneous v hp, mem_vanishingIdeal_iff]
  simp

/-- The Cayley–Bacharach hypothesis `MeetInDistinctPoints` implies the textbook phrasing
"`V(F) ∩ V(G)` is exactly the set `{[P i]}`" (`ExactlyMeetIn`, defined in `Defs.lean`). -/
theorem exactlyMeetIn_of_meetInDistinctPoints [IsAlgClosed K] {F G : MvPolynomial (Fin 3) K}
    {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (hFG : IsRelPrime F G) {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) :
    ExactlyMeetIn F G P := by
  refine ⟨fun i => ⟨hP.1.1 i, (hP.2 i).1, (hP.2 i).2⟩, fun v hv => ?_⟩
  obtain ⟨i, a, ha, rfl⟩ := commonZero_eq_smul hF0 hG0 hF hG hFG hP hv
  exact ⟨i, a, ha, rfl⟩

/-- `chartMult` is, by definition, Fulton's `I_q(f, g) = dim_K 𝒪_q(𝔸²) ⧸ (f, g)`: the `K`-length of
the localisation of `K[𝔸²]` at the maximal ideal of `q`, modulo the dehomogenised `F`, `G`. -/
theorem chartMult_eq_length (i : Fin 3) (q : Aff i → K) (F G : MvPolynomial (Fin 3) K) :
    chartMult i q F G =
      Module.length K (@Localization.AtPrime _ _ (RingHom.ker (MvPolynomial.eval q :
          MvPolynomial (Aff i) K →+* K)) (RingHom.ker_isPrime _) ⧸
        Ideal.span {locMap i q F, locMap i q G}) := rfl

end PaperM
