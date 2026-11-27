import Mathlib
import PaperM.Mult
import PaperM.Graded
import PaperM.Defs
import PaperM.Bridge
import PaperM.Noether
import PaperM.CBGeneral
import PaperM.Reduced
import PaperM.CBFull

/-!
# Anchor: bridge lemmas from the local notions of Paper M to the standard notions (layer 10)

Each locally-defined notion the paper leans on is tied, by one proved lemma (no admitted
goals, no new axioms), to the standard notion it is meant to be.  Nothing here changes an existing definition.

* `intMult` / `intMultAt` — `anchor_intMult` (length of the local quotient ring `𝒪_P ⧸ (f, g)`,
  as an `Ideal.Quotient`) and `anchor_intMult_finrank` (`dim_K` of that ring, Fulton §3.3).
* `formsThrough` — `anchor_formsThrough` (homogeneous part of Mathlib's `vanishingIdeal`).
* `MeetInDistinctPoints` — `anchor_meetInDistinctPoints`.
* `IsSeparator` — `anchor_isSeparator`.
* `NoetherConditions` — `anchor_noetherConditions`.
* `CayleyBacharach_Statement` — `anchor_cayleyBacharach_statement`.
-/

open MvPolynomial Module

namespace PaperM

variable {K : Type*} [Field K]

local notation "S" => MvPolynomial (Fin 3) K

/-! ## 1. Intersection multiplicity -/

/-- **Bridge for `intMult` / `intMultAt` (length form).**  Standard notion: Fulton's intersection
number `I(P; F, G) = length 𝒪_P(𝔸²) ⧸ (F_*, G_*)` (Fulton §3.3 and §5.1), where `𝒪_P` is the local
ring of the affine chart `X_i ≠ 0` at the affine point `q = v / v_i`, and `F_* = F(X_i = 1)`.
Here `𝒪_P = Loc i q = K[X_j : j ≠ i]_{𝔪_q}`, the quotient is `Ideal.Quotient` by the ideal
spanned by the dehomogenised forms, and the length is the `K`-length.  Hypotheses: `F`, `G`
homogeneous (so that the value is independent of the chart and of the representative); any field;
`v ≠ 0` with `v i ≠ 0` and `P = [v]`.  Both `intMult P F G` and `intMultAt v i F G` equal it. -/
theorem anchor_intMult {F G : S} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (P : Projectivization K (Fin 3 → K)) (v : Fin 3 → K) (hv : v ≠ 0)
    (hP : P = Projectivization.mk K v hv) (i : Fin 3) (hi : v i ≠ 0) :
    intMult P F G = intMultAt v i F G ∧
      intMultAt v i F G = Module.length K
        (Loc i (affPt v i) ⧸ Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G}) :=
  ⟨intMult_chart_independent P hF hG v hv hP i hi, rfl⟩

/-- **Bridge for `intMult` (`dim_K` form).**  For nonzero coprime forms `F`, `G` (any field), the
local quotient ring `𝒪_P ⧸ (F_*, G_*)` of `anchor_intMult` is a finite-dimensional `K`-vector
space and `I(P; F, G)` is its dimension — literally Fulton's definition
`I(P; F, G) = dim_K 𝒪_P(𝔸²) ⧸ (F_*, G_*)` (§3.3).  In particular `intMult` never takes the value
`⊤` here (`intMult_ne_top`, proved from Bézout's bound in `Bridge.lean`). -/
theorem anchor_intMult_finrank {F G : S} {m n : ℕ} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (P : Projectivization K (Fin 3 → K)) (v : Fin 3 → K) (hv : v ≠ 0)
    (hP : P = Projectivization.mk K v hv) (i : Fin 3) (hi : v i ≠ 0) :
    FiniteDimensional K
        (Loc i (affPt v i) ⧸ Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G}) ∧
      (finrank K
        (Loc i (affPt v i) ⧸ Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G}) : ℕ∞) =
        intMult P F G := by
  obtain ⟨h1, h2⟩ := anchor_intMult hF hG P v hv hP i hi
  have hne : Module.length K
      (Loc i (affPt v i) ⧸ Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G}) ≠ ⊤ := by
    rw [← h2, ← h1]; exact intMult_ne_top hF0 hG0 hF hG hFG P
  have hfl := Module.length_ne_top_iff.mp hne
  have hno := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have hfd : FiniteDimensional K
      (Loc i (affPt v i) ⧸ Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G}) :=
    inferInstance
  refine ⟨hfd, ?_⟩
  rw [h1, h2, Module.length_eq_finrank]

/-! ## 2. `formsThrough` -/

/-- **Bridge for `formsThrough`.**  Standard notion: the degree-`d` piece `I_Γ(d)` of the vanishing
ideal of `Γ`.  `formsThrough Γ d` is exactly the intersection of Mathlib's
`MvPolynomial.vanishingIdeal K Γ` (polynomials vanishing at every vector of `Γ`) with the space of
forms of degree `d`; and for a form, vanishing at the vector `v` is membership in the homogeneous
prime `pointIdeal v` of the projective point `[v]`, so `I_Γ(d)` is also the degree-`d` part of
`⋂_{v ∈ Γ} 𝔭_v`.  (Discrepancy, harmless: `Γ` is a set of vectors in `K³`, not of projective points;
for forms the condition only depends on `[v]`, and `0 ∈ Γ` imposes `H(0) = 0`, automatic for `d ≥ 1`.)
Any field. -/
theorem anchor_formsThrough (Γ : Set (Fin 3 → K)) (d : ℕ) :
    formsThrough Γ d =
        (vanishingIdeal K Γ).restrictScalars K ⊓ homogeneousSubmodule (Fin 3) K d ∧
      ∀ H : S, H ∈ formsThrough Γ d ↔ H.IsHomogeneous d ∧ ∀ v ∈ Γ, H ∈ pointIdeal v := by
  refine ⟨?_, fun H => ?_⟩
  · ext H
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, mem_homogeneousSubmodule,
      mem_vanishingIdeal_iff]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  · constructor
    · rintro ⟨hH, hv⟩
      exact ⟨hH, fun v hvΓ => (mem_pointIdeal_iff_of_isHomogeneous v hH).mpr (hv v hvΓ)⟩
    · rintro ⟨hH, hv⟩
      exact ⟨hH, fun v hvΓ => (mem_pointIdeal_iff_of_isHomogeneous v hH).mp (hv v hvΓ)⟩

/-! ## 3. `MeetInDistinctPoints` -/

/-- **Bridge for `MeetInDistinctPoints`.**  Standard notion: "the curves `F = 0`, `G = 0` meet in
`m n` distinct points (`K`-rational), transversally".  For nonzero coprime forms over an
algebraically closed field, `MeetInDistinctPoints F G m n P` gives: the intersection set
`V(F) ∩ V(G) ⊆ ℙ²(K)` (`isectSet`) is finite, it is exactly the image of `P`, it has exactly `m n`
elements, and `I(Q; F, G) = 1` at every point `Q` of it.  Conversely any enumeration of an
`m n`-element intersection set satisfies `MeetInDistinctPoints`.  (Discrepancy: the definition
itself only says "`m n` distinct common zeros"; that these are *all* the intersection points and
that all multiplicities are one is a consequence of Bézout, `meetInDistinct_spec`, not part of the
definition.  All points are `K`-points by construction, since `P i : Fin 3 → K`.) -/
theorem anchor_meetInDistinctPoints [IsAlgClosed K] {F G : S} {m n : ℕ} (hF0 : F ≠ 0)
    (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (P : Fin (m * n) → Fin 3 → K) :
    (MeetInDistinctPoints F G m n P →
      ∃ hP0 : ∀ i, P i ≠ 0,
        (isectSet F G).Finite ∧
        isectSet F G = Set.range (fun i => Projectivization.mk K (P i) (hP0 i)) ∧
        (isectSet_finite hF0 hG0 hF hG hFG).toFinset.card = m * n ∧
        Function.Injective (fun i => Projectivization.mk K (P i) (hP0 i)) ∧
        ∀ Q ∈ isectSet F G, intMult Q F G = 1) ∧
    ((∃ hP0 : ∀ i, P i ≠ 0,
        isectSet F G = Set.range (fun i => Projectivization.mk K (P i) (hP0 i)) ∧
        Function.Injective (fun i => Projectivization.mk K (P i) (hP0 i))) →
      MeetInDistinctPoints F G m n P) := by
  classical
  constructor
  · intro hP
    obtain ⟨htr, hall⟩ := meetInDistinct_spec hF0 hG0 hF hG hFG hP
    have hinj : Function.Injective fun i => Projectivization.mk K (P i) (hP.1.1 i) := by
      intro i j hij
      by_contra hne
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hij
      have ha0 : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact hP.1.1 i ha.symm
      exact hP.1.2 j i (Ne.symm hne) ⟨a, ha0, ha.symm⟩
    have hrange : isectSet F G = Set.range fun i => Projectivization.mk K (P i) (hP.1.1 i) := by
      ext Q
      constructor
      · intro hQ
        obtain ⟨i, rfl⟩ := hall Q hQ
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(onCurve_mk_iff hF _ _).mpr (hP.2 i).1, (onCurve_mk_iff hG _ _).mpr (hP.2 i).2⟩
    refine ⟨hP.1.1, isectSet_finite hF0 hG0 hF hG hFG, hrange, ?_, hinj, htr⟩
    have : (isectSet_finite hF0 hG0 hF hG hFG).toFinset =
        Finset.univ.image fun i => Projectivization.mk K (P i) (hP.1.1 i) := by
      ext Q; simp [hrange]
    rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨hP0, hrange, hinj⟩
    refine ⟨⟨hP0, fun i j hij hsame => hij (hinj ?_)⟩, fun i => ?_⟩
    · obtain ⟨c, hc0, hc⟩ := hsame
      exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, hc.symm⟩).symm
    · have hQ : Projectivization.mk K (P i) (hP0 i) ∈ isectSet F G := hrange ▸ ⟨i, rfl⟩
      exact ⟨(onCurve_mk_iff hF _ _).mp hQ.1, (onCurve_mk_iff hG _ _).mp hQ.2⟩

/-! ## 4. `IsSeparator` -/

/-- **Bridge for `IsSeparator`.**  Standard notion: a degree-`d` separator of `P j` from
`Γ ∖ {P j}`: a form of degree `d` lying in `I_{Γ ∖ P j}(d)` but not in the point ideal of `P j`
(i.e. not vanishing at `P j`).  Degree bookkeeping (EGH, "separators" / CB4): for nonzero coprime
`F`, `G` of degrees `m`, `n` meeting in `m n` distinct points over an algebraically closed field,
a separator exists in degree `m + n - 2` and none exists in any degree `s` with `s + 3 ≤ m + n`.
(`Defs.lean` requires vanishing at `P i` for all *indices* `i ≠ j`; with distinct points this is
the same as all points other than `P j`.) -/
theorem anchor_isSeparator {N : ℕ} (P : Fin N → Fin 3 → K) (j : Fin N) (d : ℕ) (Y : S) :
    IsSeparator P j d Y ↔
      Y ∈ formsThrough (Set.range fun i : {i // i ≠ j} => P i.1) d ∧ Y ∉ pointIdeal (P j) := by
  constructor
  · rintro ⟨hY, hvan, hj⟩
    refine ⟨⟨hY, ?_⟩, fun h => hj ((mem_pointIdeal_iff_of_isHomogeneous _ hY).mp h)⟩
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact hvan i hi
  · rintro ⟨⟨hY, hvan⟩, hj⟩
    exact ⟨hY, fun i hi => hvan _ ⟨⟨i, hi⟩, rfl⟩,
      fun h => hj ((mem_pointIdeal_iff_of_isHomogeneous _ hY).mpr h)⟩

/-- **Degree bookkeeping for separators** (companion of `anchor_isSeparator`): exactly the
classical statement "`Γ` has separators in degree `m + n - 2` and none in degree `≤ m + n - 3`". -/
theorem anchor_isSeparator_degrees [IsAlgClosed K] {F G : S} {m n : ℕ} (hF0 : F ≠ 0)
    (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    {P : Fin (m * n) → Fin 3 → K} (hP : MeetInDistinctPoints F G m n P) (j : Fin (m * n)) :
    (∃ Y : S, IsSeparator P j (m + n - 2) Y) ∧
      ∀ s : ℕ, s + 3 ≤ m + n → ∀ Y : S, ¬ IsSeparator P j s Y :=
  ⟨exists_separator hF0 hG0 hF hG hFG hP j,
    fun _ hs _ => not_isSeparator hF0 hG0 hF hG hFG hP j hs⟩

/-! ## 5. `NoetherConditions` -/

/-- **Bridge for `NoetherConditions`.**  Standard notion (Fulton §5.5): "`H` satisfies Noether's
conditions at every `P ∈ V(F) ∩ V(G)`", i.e. `H_* ∈ (F_*, G_*) 𝒪_P` locally at every intersection
point.  For forms `F`, `H`, `G` (any field), `NoetherConditions F G H` is equivalent to each of
(a) `H ∈ (F, G) S_𝔭` for the homogeneous prime `𝔭` of every common zero (`NoetherCondAtLocal`);
(b) Fulton's chart form: `H_* ∈ (F_*, G_*) 𝒪_P(𝔸²)` in every affine chart `X_i ≠ 0` containing
the point (`noetherCondAt_iff_chart`, applied in *every* admissible chart);
and it implies the vanishing condition `H(P) = 0` at every intersection point. -/
theorem anchor_noetherConditions {F G H : S} {m n l : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous l) :
    (NoetherConditions F G H ↔
        ∀ v : Fin 3 → K, IsCommonZero F G v → NoetherCondAtLocal F G H v) ∧
      (NoetherConditions F G H ↔
        ∀ v : Fin 3 → K, IsCommonZero F G v → ∀ i : Fin 3, v i ≠ 0 →
          locMap i (affPt v i) H ∈
            Ideal.span {locMap i (affPt v i) F, locMap i (affPt v i) G}) ∧
      (NoetherConditions F G H → VanishesOnIntersection F G H) := by
  refine ⟨?_, ?_, vanishesOnIntersection_of_noether⟩
  · exact forall₂_congr fun v _ => noetherCondAt_iff_local hF hG hH v
  · constructor
    · intro h v hv i hi
      exact (noetherCondAt_iff_chart hF hG hH v i hi).mp (h v hv)
    · intro h v hv
      obtain ⟨i, hi⟩ := exists_ne_zero_coord hv.1
      exact (noetherCondAt_iff_chart hF hG hH v i hi).mpr (h v hv i hi)

/-- **`NoetherConditions` in the reduced case** (companion): when `F`, `G` (nonzero, coprime,
`K` algebraically closed) meet in `m n` distinct points `P i`, Noether's conditions reduce to the
vanishing condition `H(P i) = 0` for all `i` — the local conditions carry no extra information at
transversal points. -/
theorem anchor_noetherConditions_reduced [IsAlgClosed K] {F G H : S} {m n l : ℕ} (hF0 : F ≠ 0)
    (hG0 : G ≠ 0) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hFG : IsRelPrime F G)
    (hH : H.IsHomogeneous l) {P : Fin (m * n) → Fin 3 → K}
    (hP : MeetInDistinctPoints F G m n P) :
    NoetherConditions F G H ↔ ∀ i, eval (P i) H = 0 := by
  constructor
  · intro h i
    exact vanishesOnIntersection_of_noether h (P i) ⟨hP.1.1 i, (hP.2 i).1, (hP.2 i).2⟩
  · intro h v _
    exact noetherCondAt_of_mem (afbg_reduced_statement F G H m n l P hF0 hG0 hF hG hFG hP hH h) v

/-! ## 6. `CayleyBacharach_Statement` -/

/-- **Bridge for `CayleyBacharach_Statement`.**  Standard notion (Cayley–Bacharach, EGH CB4 in
the `m n − 1` form): if `F`, `G` meet in `m n` distinct points `Γ` and `E` is a form of degree
`s ≤ m + n - 3` vanishing at all points of `Γ` but one, then `E ∈ (F, G)` (hence `E` also vanishes
at the remaining point).  Over an algebraically closed `K`, the `Defs.lean` statement (conclusion
`E(P j) = 0`) is equivalent to this membership form, and equivalent to "no separator of degree
`s` with `s + 3 ≤ m + n`"; all three hold (`cayleyBacharach_statement`).
Discrepancy (deliberate): the degree bound is written `s + 3 ≤ m + n`, not `s ≤ m + n - 3`; these
differ only when `m + n < 3`, where truncated subtraction would make `s = 0` admissible and the
statement false (a nonzero constant). -/
theorem anchor_cayleyBacharach_statement [IsAlgClosed K] :
    (CayleyBacharach_Statement K ↔
      ∀ (F G E : S) (m n s : ℕ) (P : Fin (m * n) → Fin 3 → K) (j : Fin (m * n)),
        F ≠ 0 → G ≠ 0 → F.IsHomogeneous m → G.IsHomogeneous n → IsRelPrime F G →
        MeetInDistinctPoints F G m n P →
        E.IsHomogeneous s → s + 3 ≤ m + n →
        (∀ i, i ≠ j → eval (P i) E = 0) →
        E ∈ Ideal.span {F, G}) ∧
    (CayleyBacharach_Statement K ↔
      ∀ (F G : S) (m n s : ℕ) (P : Fin (m * n) → Fin 3 → K) (j : Fin (m * n)),
        F ≠ 0 → G ≠ 0 → F.IsHomogeneous m → G.IsHomogeneous n → IsRelPrime F G →
        MeetInDistinctPoints F G m n P → s + 3 ≤ m + n →
        ∀ Y : S, ¬ IsSeparator P j s Y) ∧
    CayleyBacharach_Statement K := by
  refine ⟨⟨fun hCB F G E m n s P j hF0 hG0 hF hG hFG hP hE hs hEP => ?_,
      fun hM F G E m n s P j hF0 hG0 hF hG hFG hP hE hs hEP => ?_⟩,
    ⟨fun hCB F G m n s P j hF0 hG0 hF hG hFG hP hs Y hY => ?_,
      fun hS F G E m n s P j hF0 hG0 hF hG hFG hP hE hs hEP => ?_⟩,
    cayleyBacharach_statement⟩
  · have hj := hCB F G E m n s P j hF0 hG0 hF hG hFG hP hE hs hEP
    refine afbg_reduced_statement F G E m n s P hF0 hG0 hF hG hFG hP hE fun i => ?_
    by_cases hij : i = j
    · rw [hij]; exact hj
    · exact hEP i hij
  · exact eval_eq_zero_of_mem_span (hP.2 j).1 (hP.2 j).2
      (hM F G E m n s P j hF0 hG0 hF hG hFG hP hE hs hEP)
  · exact hY.2.2 (hCB F G Y m n s P j hF0 hG0 hF hG hFG hP hY.1 hs hY.2.1)
  · by_contra hne
    exact hS F G m n s P j hF0 hG0 hF hG hFG hP hs E ⟨hE, hEP, hne⟩

end PaperM
