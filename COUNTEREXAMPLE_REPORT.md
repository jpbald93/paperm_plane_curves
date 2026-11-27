# Paper M §2 counterexample — formalisation report

File: `checks/Counterexample.lean` (new; nothing under `PaperM/` was modified — `git status` shows only
the new file). It contains `import PaperM`, `open MvPolynomial DualNumber`, `namespace PaperM`. All
declarations sit in a nested namespace `PaperM.CE`, because `PaperM.phi` already exists in the library
and short names like `F`, `G`, `H`, `P` would otherwise be likely to clash.

All statements are over `{K : Type*} [Field K]`. `S := MvPolynomial (Fin 3) K`.

## Objects

* `CE.F = X 1 * X 2 - X 0 ^ 2`, `CE.G = X 1 * (X 1 - X 2)`, `CE.H = (X 0 + X 1) * (X 0 - X 2)`
* `CE.p0 = ![0,0,1]`, `CE.p1 = ![1,1,1]`, `CE.p2 = ![-1,1,1]`, `CE.P = ![p0, p1, p2] : Fin 3 → Fin 3 → K`

## Theorems (required part)

1. `F_isHomogeneous : F.IsHomogeneous 2`, `G_isHomogeneous`, `H_isHomogeneous` (same, degree 2);
   `F_ne_zero : F ≠ 0`, `G_ne_zero`, `H_ne_zero`.
2. `P_distinct (h2 : (2 : K) ≠ 0) : DistinctProjPoints P` (the library's definition: every `P i ≠ 0`,
   and `¬ SameProjPoint (P i) (P j)` for `i ≠ j`).
3. `F_vanishes : ∀ i : Fin 3, eval (P i) F = 0`, `G_vanishes`, `H_vanishes` (same form).
4. `H_not_mem : H ∉ Ideal.span {F, G}`, for **any** field (no `2 ≠ 0`).
   Proof: I did not use the suggested homogeneous-component route. Instead I used the `K`-algebra map
   `φ = aeval ![ε, 0, 1] : S →ₐ[K] DualNumber K` (`X0 ↦ ε, X1 ↦ 0, X2 ↦ 1`, i.e. the tangent direction
   at the length-2 point). It sends `F` to `-ε² = 0` and `G` to `0`, so it kills `(F, G)`, but
   `snd (φ H) = -1`, so `φ H ≠ 0`.
5. Headline theorems:
   * `vanishes_but_not_mem (h2 : (2 : K) ≠ 0) :
       DistinctProjPoints P ∧ (∀ i, eval (P i) F = 0 ∧ eval (P i) G = 0) ∧
       (∀ i, eval (P i) H = 0) ∧ H ∉ Ideal.span {F, G}`
   * `vanishesOnIntersection_but_not_mem :
       F ≠ 0 ∧ G ≠ 0 ∧ H ≠ 0 ∧ F.IsHomogeneous 2 ∧ G.IsHomogeneous 2 ∧ H.IsHomogeneous 2 ∧
       ExactlyMeetIn F G P ∧ VanishesOnIntersection F G H ∧ H ∉ Ideal.span {F, G}`
     (any field; this one uses the library's `VanishesOnIntersection`, which quantifies over *all*
     common zeros, so it needs stretch goal 6 below)
   * `paper_section2_counterexample (h2 : (2 : K) ≠ 0) :
       DistinctProjPoints P ∧ ExactlyMeetIn F G P ∧
       intersectionMult F G p0 = 2 ∧ intersectionMult F G p1 = 1 ∧ intersectionMult F G p2 = 1 ∧
       VanishesOnIntersection F G H ∧ H ∉ Ideal.span {F, G}`

As instructed, I did not try to prove `NoetherConditions F G H` false.

## Stretch goals

6. **Done**, but not via Bézout. `commonZero_cases : IsCommonZero F G v → ∃ i, SameProjPoint (P i) v`
   and `exactlyMeetIn : ExactlyMeetIn F G P` are proved by solving the equations directly
   (`y(y-z)=0`; `y=0 ⇒ x=0`; `y=z ⇒ (y-x)(y+x)=0`). This holds over any field and needs neither
   algebraic closure nor `2 ≠ 0`; `2 ≠ 0` is only needed for the three points to be distinct.
   `vanishesOnIntersection : VanishesOnIntersection F G H` follows by homogeneity.
7. **Done.** `local_lengths (h2 : (2 : K) ≠ 0) :
     intMult (mk K p0 _) F G = 2 ∧ intMult (mk K p1 _) F G = 1 ∧ intMult (mk K p2 _) F G = 1 ∧
     intersectionMult F G p0 = 2 ∧ intersectionMult F G p1 = 1 ∧ intersectionMult F G p2 = 1`
   (`mk = Projectivization.mk`). The lengths are computed from library lemmas only:
   `intMult_mul_left` (additivity), `intMult_linForm` (two independent lines meet with multiplicity
   1), `intMult_eq_zero_iff`, `onCurve_mk_iff`, and `intersectionMult_eq_intMult_of_homog`. I also
   proved a local helper `intMult_congr` (`intMult` depends only on the ideal `(F, G)`), plus
   `intMult_comm`. The computations:
   * At `p0`: `(F, X1) = (X0², X1)`, so `I(F,G) = I(X1,F) + I(X1−X2,F) = 2·I(X0,X1) + 0 = 2`.
   * At `p1`, `p2`: `F ≡ (X1−X0)(X1+X0) mod (X1−X2)`. One of the two lines passes through the point
     and meets `X1−X2` transversally. The other line misses the point because `2 ≠ 0`.
   Nothing here is assumed. The lengths are proved, not restated as hypotheses.

## Commands and results

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean checks/Counterexample.lean      # no output, exit 0
grep -n "sorry\|admit\|native_decide" checks/Counterexample.lean   # empty, grep exit 1
grep -n "axiom\|set_option" checks/Counterexample.lean             # empty
```

`#print axioms` (run from a temporary copy `checks/_CEax_tmp.lean`, deleted afterwards):

```
'PaperM.CE.vanishes_but_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.vanishesOnIntersection_but_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.paper_section2_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.H_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.exactlyMeetIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.P_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.local_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Deviations / weaker-than-prose points

* Names live in `PaperM.CE` rather than directly in `PaperM` (to avoid name clashes).
* The non-membership proof uses dual numbers rather than homogeneous components. The statement
  is unchanged.
* Nothing is stated more weakly than the paper's prose. Several parts are proved more generally:
  non-membership and "the common zeros are exactly these three" hold over any field, with no
  algebraic closure. `2 ≠ 0` is used only for distinctness and for the lengths at `p1`, `p2`. In
  characteristic 2 those two points coincide, and `p0` is the only one of the three lengths proved
  without `2 ≠ 0`.

DONE
