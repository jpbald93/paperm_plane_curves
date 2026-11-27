# DESIGN M4 — statements for Max Noether's AF+BG and the general Cayley–Bacharach theorem

Job M4-S (john, 2026-11-26). This is a design document. The Lean names it uses are in `PaperM/Defs.lean`,
which compiles with no `sorry`, and in `PaperM/Graded.lean` (M2).

**Sources.** I could not get a usable copy of Fulton, *Algebraic Curves* (the author's URL returns 404, and
the archive.org copy is a 6-page stub). Every Fulton reference below comes from memory and is marked
**[unverified vs Fulton]**. I used these secondary sources, also from memory:
Eisenbud–Green–Harris, *Cayley–Bacharach theorems and conjectures*, Bull. AMS 33 (1996) ("EGH", Thm CB4
and §1); Hartshorne, *Algebraic Geometry*, Ex. I.7; and our published cubic development
`jpbald93/cayley-bacharach` (local checkout `~/lean/pubCB_cayley-bacharach`), which I read directly.
Before the paper cites section numbers, someone must check them against Fulton §5.5–5.6 (and §7.5 as the brief has it).

Setting throughout: `S = MvPolynomial (Fin 3) K`. A form of degree `d` is `H` with `H.IsHomogeneous d`. A point is a
nonzero `v : Fin 3 → K` up to scaling (`SameProjPoint`). `V(F) ∩ V(G)` is `{v | IsCommonZero F G v}`.

---

## 1. AF+BG (Max Noether's Fundamental Theorem)

### 1.1 Statement (prose)

`K` algebraically closed. `F`, `G` are nonzero forms of degrees `m`, `n` with no common factor
(`IsRelPrime F G`; see REPORT_M2 for why Mathlib's `IsCoprime` is the wrong notion). `H` is a form of degree `l`.
Suppose **Noether's conditions** hold at every `P ∈ V(F) ∩ V(G)`. Then `H = A·F + B·G` with `A`, `B`
forms of degree `l − m` and `l − n`, and `A = 0` (resp. `B = 0`) when `l < m` (resp. `l < n`).
[Fulton §5.5, "Noether's Fundamental Theorem" — unverified vs Fulton.]

**About the degree bound.** AF+BG does not need `l ≥ m + n − 3`. The theorem holds for every `l`:
the cofactors come from taking the degree-`l−m` and `l−n` homogeneous components of any `A`, `B`, which works
because `(F, G)` is a homogeneous ideal. The bound `l = m + n − 3` belongs to the *Cayley–Bacharach application*,
where it is the degree at which `dim (S/(F,G))_l = mn − 1` (M2: `graded_finrank_boundary`). Adding `l ≥ m+n−3`
as a hypothesis would only weaken the theorem, so `AFBG_Statement` omits it.

### 1.2 What "H passes through the intersection divisor" means — decision

There are three candidates. All three are in `Defs.lean`:

| name | condition at each `P ∈ V(F)∩V(G)` | status |
|---|---|---|
| `VanishesOnIntersection` | `H(P) = 0` | **too weak**: false for every `l` (counterexample below) |
| `MultBoundOnIntersection` | `I(P;F,G) ≤ mult_P(H)` | **sufficient, not necessary**; turns AF+BG into a weaker theorem |
| `NoetherConditions` (chosen) | `∃ C` form, `C(P) ≠ 0`, `C·H ∈ (F,G)` | Fulton's condition `H_* ∈ (F_*,G_*)𝒪_P`, in global form |

*Why `H(P)=0` fails.* Take `char K ≠ 2`, `F = yz − x²` (smooth conic) and `G = y(y − z)` (`m = n = 2`). The line
`y = 0` is tangent to `F` at `P₀ = [0:0:1]`, and `y = z` meets `F` at `[±1:1:1]`. So
`V(F)∩V(G) = {P₀, [1:1:1], [−1:1:1]}`, with `I(P₀;F,G) = 2` and the other two transversal (total `4 = mn`).
In the chart `z = 1` at `P₀`, `y − 1` is a unit, so `(F,G)𝒪_{P₀} = (y − x², y) = (x², y)`.
Take `H = (x + y)(x − z)`, of degree `2 = m+n−2 ≥ m+n−3`. It vanishes at all three points (`x+y` at `P₀` and `[−1:1:1]`,
`x−z` at `[1:1:1]`). But at `P₀`, `H = (x+y)(x−1)` with `x−1` a unit, and `x + y ∉ (x², y)`. So Noether's condition fails at
`P₀`, and `H ∉ (F, G)` (by `noetherCondAt_of_mem`). Multiplying by `z^k` gives the same failure in every degree
`l ≥ 2`, so no degree bound rescues the weak form.

*Why `I ≤ mult` is not the right hypothesis.* It implies Noether's condition, since `𝔪_P^{I(P)} ⊆ (F,G)𝒪_P`
[Fulton §2.9 / §3.3, unverified]. But it is not necessary. In the example above, `H = G` lies in `(F,G)` and has
`mult_{P₀}(G) = 1 < 2 = I(P₀;F,G)`. Generally, at a simple point of `F` the condition is `I(P;H,F) ≥ I(P;G,F)`
[Fulton §5.5 Prop. 1, unverified], which tangency can achieve with multiplicity 1. Stating AF+BG under `I ≤ mult` would
give a strictly weaker theorem that does not even recover `H ∈ (F,G) ⇒ hypothesis`. It is kept only as an easy sufficient
criterion (`MultBoundOnIntersection`).

**Equivalent forms of the chosen condition.**
`NoetherCondAt F G H v :⇔ ∃ C k, C.IsHomogeneous k ∧ C(v) ≠ 0 ∧ C·H ∈ (F, G)`.
- ⇔ `NoetherCondAtLocal`: `H ∈ (F,G)·S_𝔭`, where `𝔭 = pointIdeal v`. Elements of `S ∖ 𝔭` are exactly the
  polynomials with some homogeneous component not vanishing at `v`. Since `(F,G)` is homogeneous, one such
  component can be chosen as `C`. Not yet proved; it is dependency D6.
- ⇔ Fulton's `H_* ∈ (F_*, G_*) ⊂ 𝒪_P(𝔸²)`: dehomogenise at a coordinate not vanishing at `P` (D6 as well).
- The easy directions are proved in `Defs.lean`: `noetherCondAt_of_mem` (membership ⇒ condition, with `C = 1`) and
  `vanishesOnIntersection_of_noether` (condition ⇒ vanishing).

### 1.3 Lean signature

```lean
def AFBG_Statement (K) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (F G H : MvPolynomial (Fin 3) K) (m n l : ℕ),
    F ≠ 0 → G ≠ 0 → F.IsHomogeneous m → G.IsHomogeneous n → IsRelPrime F G →
    H.IsHomogeneous l → NoetherConditions F G H →
    ∃ A B, A.IsHomogeneous (l - m) ∧ B.IsHomogeneous (l - n) ∧
      (l < m → A = 0) ∧ (l < n → B = 0) ∧ H = A * F + B * G
-- the future theorem:  theorem afbg [IsAlgClosed K] : AFBG_Statement K
```
For Cayley–Bacharach we only need the **reduced case** `AFBG_Reduced_Statement`: `F`, `G` vanish at `m·n`
distinct points `P i`, and every form vanishing at all `P i` lies in `(F,G)`. Equivalently, `(F, G)` is the full
homogeneous ideal of the reduced point set `Γ`.

**Alg. closure.** It is needed only so that `V(F)∩V(G)` sees every intersection: otherwise Noether's conditions would be
vacuous at non-rational points. In the reduced case, `MeetInDistinctPoints` plus Bézout already forces all `mn`
intersections to be rational, so `AFBG_Reduced` should hold over any field. I keep `[IsAlgClosed K]` in the
signature, because the Bézout-with-multiplicities proof (D1) is easiest over an algebraically closed field.

---

## 2. Cayley–Bacharach (general, `mn − 1` form)

### 2.1 Statement (prose)

`K` algebraically closed. `F`, `G` are forms of degrees `m`, `n` with no common factor, both vanishing at `m·n`
pairwise distinct points `P 0, …, P (mn−1)`. Let `E` be a form of degree `s ≤ m + n − 3` vanishing at every `P i`
with `i ≠ j`. Then `E(P j) = 0`. [EGH Thm CB4 (complete-intersection Cayley–Bacharach); Cayley 1843, Bacharach 1886;
for `m = n = 3`, Fulton §5.6 Prop. 1, unverified.]

```lean
def CayleyBacharach_Statement (K) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (F G E : MvPolynomial (Fin 3) K) (m n s : ℕ) (P : Fin (m*n) → Fin 3 → K) (j : Fin (m*n)),
    F ≠ 0 → G ≠ 0 → F.IsHomogeneous m → G.IsHomogeneous n → IsRelPrime F G →
    MeetInDistinctPoints F G m n P → E.IsHomogeneous s → s + 3 ≤ m + n →
    (∀ i, i ≠ j → eval (P i) E = 0) → eval (P j) E = 0
```

### 2.2 The independence hypothesis — there is none, and why

With `IsRelPrime F G` and `mn` distinct common zeros, Bézout (`Σ_P I(P;F,G) = mn`, with each `I ≥ 1`) forces:
`V(F)∩V(G)` is exactly the `P i`, every intersection is transversal, and `(F,G) = I_Γ` (AF+BG reduced).
Cayley–Bacharach then holds **unconditionally**. In fact it *implies* that `Γ' = Γ ∖ {P j}` imposes independent
conditions on forms of degree `m+n−3`, as follows. M2 gives `dim (F,G)_{m+n−3} = C(m+n−1,2) − (mn−1)`. CB says
`I_{Γ'}(m+n−3) = I_Γ(m+n−3) = (F,G)_{m+n−3}`. So `dim I_{Γ'}(m+n−3) + (mn−1) = C(m+n−1,2)`, which is
`ImposesIndependentConditions` for `Γ'`.

So in the reduced complete-intersection situation, the "general position" condition is a **consequence** of CB,
not a hypothesis. This matches the cubic case. There, "no five of the 8 collinear, not all 8 on a conic" follows
automatically when `F`, `G` share no component. Five collinear common zeros of two cubics would force the line to
divide both (5 > 3 roots on the line). Eight on a conic `Q` would force `Q` to divide both, by restricting to `Q`
(2·3 = 6 < 8). This is exactly `general_position_of_no_common_factor` in `Factor.lean` of the published repo.

**What happens without the hypotheses (counterexamples).**
- *Points not distinct* (intersection not transversal). Use the §1.2 example: `F = yz − x²`, `G = y(y−z)`, `m = n = 2`,
  `s = 1`. The common zeros are only 3 distinct points `P₀ = [0:0:1]` (with `I = 2`), `[1:1:1]` and `[−1:1:1]`.
  The line `E = x + y` vanishes at `P₀` and `[−1:1:1]` but not at `[1:1:1]` (`char ≠ 2`). The statement fails if
  "points" means distinct set-theoretic points. The correct non-reduced version counts `P₀` twice and requires
  `E` to satisfy Noether's condition (i.e. tangency) at `P₀`. That is the Noether-condition form of CB (see §2.4).
- *Common factor* (drop `IsRelPrime`). Take `F = x·y`, `G = x·z` (`m = n = 2`, `s = 1 = m+n−3`), and the four distinct
  common zeros `P = ([1:0:0], [0:1:0], [0:0:1], [0:1:1])` with `j = 0`. `E = x` vanishes at `P 1, P 2, P 3`
  (all on the common line `x = 0`), but `E(P 0) = 1 ≠ 0`. So the coprimality hypothesis is essential.
- *Points with multiplicity, plain vanishing.* With the tangency example, list `P = (P₀, P₀, [−1:1:1], [1:1:1])`
  and `j = 3`. `E = x + y` vanishes at `P 0..2` but not at `P 3`. A repeated point therefore has to be imposed through
  Noether's (tangency) condition, not through `E(P) = 0`. `MeetInDistinctPoints` excludes this situation.
- *Degree* `s = m+n−2`. This fails in general: `Γ` imposes independent conditions in degree `m+n−2` (M2 sharp bound
  plus AF+BG reduced), so for each `j` there is a separator of degree `m+n−2` (`IsSeparator`). So `m+n−3` is the
  exact bound. The `m+n−1` in some sources is the *Bézout-number* bound `d ≥ m+n−1`, which M2 sharpened to `m+n−2`.
  It is not the CB degree.

### 2.3 The general-position version — provable now from M2

`CayleyBacharach_GP_Statement` (any field, no distinctness, no alg. closure) states the following. If `F`, `G`
vanish at the `mn` points `P i`, `3 ≤ m+n`, and `Γ' = {P i | i ≠ j}` imposes independent conditions on forms of
degree `m+n−3`, then every degree-`(m+n−3)` form through `Γ'` lies in `(F,G)`, and hence vanishes at `P j`.

*Proof sketch, using only M2 (an estimated 1–2 days):* we have `(F,G)_{m+n−3} ⊆ I_{Γ'}(m+n−3)`.
`graded_finrank_boundary` together with `finrank_quotPiece_add` gives `dim (F,G)_{m+n−3} = C(m+n−1,2) − (mn−1)`.
The independence hypothesis gives `dim I_{Γ'}(m+n−3) = C(m+n−1,2) − (mn−1)`, so the two spaces are equal
(`Submodule.eq_of_le_of_finrank_le`). This is literally the argument of `mem_span_of_eight`.

*Counterexample without the independence hypothesis* (the GP version allows repeated points and non-alg.-closed `K`):
use the §2.2 tangency example with `P = (P₀, P₀, [−1:1:1], [1:1:1])`, `j = 3`. Here `Γ'` is a family of card 3, but
`I_{Γ'}(1) = ⟨x+y⟩` has dimension `1`, and `1 + 3 ≠ 3 = C(3,2)`, so the hypothesis fails. The conclusion fails too:
`E = x + y` vanishes on `Γ'` but not at `P j`. The common-factor example of §2.2 shows that `IsRelPrime` is also needed.

This GP version is the **"faithful to what is provable now"** statement. The general CB (§2.1) follows from it once
independence of `Γ'` is established, which is exactly where AF+BG and duality enter (§2.4).

### 2.4 Proof route for §2.1 from AF+BG (recorded so that the dependency list is complete)

1. AF+BG reduced gives `I_Γ = (F,G)` in all degrees.
2. Choose a line `L` with `L(P) ≠ 0` for all `P ∈ Γ` (this needs `K` infinite). Then `L` is a nonzerodivisor on
   `A = S/(F,G)` (D3), and `B = A/LA ≅ K[y,z]/(f,g)` is an Artinian complete intersection.
3. **Socle lemma (D4):** the socle of `B` is `B_{m+n−2}`, which is 1-dimensional.
4. Suppose `Y` is a separator of degree `s ≤ m+n−3` for `P = P j`. Write `S_1 = ⟨L, M₁, M₂⟩` with `M_i(P) = 0`. Each
   `M_i·Y` vanishes on `Γ`, so it lies in `(F,G)` by step 1. Hence the image of `Y` in `B` is killed by `S_1`, i.e.
   it is in the socle. Since `s < m+n−2`, it is `0`. So `Y = L·Y' + (F,G)`, and `Y'` is a separator of degree
   `s − 1` (`L` does not vanish on `Γ`). Descending induction ends at a nonzero constant vanishing on `Γ' ≠ ∅`
   (`mn ≥ 2`, since `s+3 ≤ m+n`), a contradiction.

The non-reduced (Noether-condition) form of CB, with "E satisfies Noether's condition at every point of the
intersection except for one transversal point", follows the same route with AF+BG in full. I do not propose it for
M4.

---

## 3. Cubics as the corollary

The published `PlaneCubic.mem_span_of_eight` (`~/lean/pubCB_cayley-bacharach/CayleyBacharach/Theorem.lean`) states:
for nine pairwise non-proportional points `P`, if `P 0..7` have no five collinear (`h5`) and do not all lie on a
nonzero conic (`hconic`), and `F, G` are linearly independent cubics through all nine, then every cubic through
`P 0..7` is in `span{F, G}`.

Correspondence with the statements here (`m = n = 3`, `m+n−3 = 3`, `mn − 1 = 8`):
- `h5 ∧ hconic` ⇔ `ImposesIndependentConditions (P ∘ castSucc) 3`, i.e. `dim I_{Γ'}(3) = 10 − 8 = 2`.
  This is published as `finrank_ker_evalMap_eq_two` (⇒) and `finrank_ker_ge_of_line` / `finrank_ker_ge_of_conic` (⇐).
  So `mem_span_of_eight` **is** `CayleyBacharach_GP_Statement` at `m = n = 3`, `j = 8`.
- `LinearIndependent ![F,G]` is weaker than `IsRelPrime F G`. In degree 3, `(F,G)_3 = span{F,G}`, and `dim = 2` needs
  only linear independence. The published theorem therefore does not need coprimality, while the general GP
  statement uses it (through M2) to know `dim (F,G)_{m+n−3}`. Bridging lemma needed: for `m = n = d`,
  `(F,G)_d = span{F,G}`, which is trivial. The coprime case then implies the published case for coprime pencils. The
  non-coprime pencils covered by the published theorem (a common line or conic, with eight points still in general
  position) are **not** covered by the general statement as written. That is a genuine but harmless difference.
- `cayley_bacharach_of_no_common_factor` (`Factor.lean`) is the cubic instance of §2.1 together with §2.2: no common
  line or conic ⇒ general position ⇒ CB. `cayley_bacharach_classical` (`Classical.lean`) is the textbook
  "exactly nine common zeros" form, which is `ExactlyMeetIn` here.
- Representation bridge needed for any formal derivation: `PlaneCubic K = Fin 10 → K` coefficient vectors versus
  `MvPolynomial (Fin 3) K` forms of degree 3 (a linear equivalence onto `homogeneousSubmodule (Fin 3) K 3`, compatible with
  evaluation). Missing; about 1 day.

---

## 4. Dependency list

| # | ingredient | provider | status / effort |
|---|---|---|---|
| D0 | graded count `dim (S/(F,G))_d`, sharp bound, boundary `mn−1` | M2: `graded_finrank`, `graded_finrank_boundary`, `bezout_number` | **done** |
| D0' | forms, homogeneous pieces, `IsRelPrime`, UFD | `MvPolynomial.IsHomogeneous`, `homogeneousSubmodule`, `IsRelPrime`, `DecompositionMonoid` instance | Mathlib |
| D1 | **Bézout with multiplicities**: `Σ_P I(P;F,G) = mn` (at least `#V(F)∩V(G) ≤ mn`, with transversality when equality holds) | missing. Could come from D0 plus D2 (Hilbert polynomial = Σ local lengths) | must be built, **hard**, 2–4 weeks |
| D2 | local–global: for `d ≫ 0`, `(S/(F,G))_d ≅ ⊕_P 𝒪_P/(F,G)` (Fulton §5.3, unverified) | parts: `Ideal.quotientInfRingEquivPiQuotient` (CRT), `IsArtinianRing.equivPi`, `Localization.AtPrime`, `Module.length` | missing, hard, 2–3 weeks |
| D3 | a linear form `L` avoiding `V(F,G)` is a nonzerodivisor mod `(F,G)` | missing. Graded count in the M2 style (`F,G,L` regular sequence), plus Nullstellensatz `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` | 3–5 days |
| D4 | socle of the 2-variable Artinian CI `K[y,z]/(f,g)` is in degree `m+n−2` (Gorenstein duality) | missing. A one-variable resultant is available: `Polynomial.resultant`, `Polynomial.sylvester` (`RingTheory/Polynomial/Resultant/Basic.lean`) | **hardest elementary piece**, 1–3 weeks |
| D5 | `mult_P`, `I(P;F,G)` | **defined** in `Defs.lean` (`multAt`, `intersectionMult` via `Module.length` of `S_𝔭/(F,G)`). jack's M1 may supply Fulton-style versions; a bridge is then needed | defs done; basic API (I ≥ 1 iff common zero, I = 1 iff transversal) 1–2 weeks |
| D6 | equivalence of `NoetherCondAt` with the local and the dehomogenised forms | `Localization.AtPrime`, `IsLocalization.mem_map_algebraMap_iff`, `MvPolynomial.homogeneousComponent` | 2–4 days |
| D7 | "`m n` distinct common zeros ⇒ `V(F)∩V(G)` = those points, all transversal" | from D1 | with D1 |
| D8 | AF+BG reduced (`I_Γ = (F,G)`) | from D1 + D2 (locally `(F,G)_P = 𝔪_P`), plus D3 for saturation | 1 week after D1–D3 |
| D9 | full AF+BG (Noether conditions) | Fulton's proof: induction via D3 and the local conditions | 1–2 weeks after D2, D3, D6 |
| D10 | `PlaneCubic` ↔ `MvPolynomial` bridge (§3) | missing | 1 day |
| D11 | projective points | we use vectors plus `SameProjPoint`. Mathlib `Projectivization` (`ℙ K V`, `Projectivization.mk`, `rep`) is available if a quotient type is preferred | done (design choice) |

**Cheapest real theorem now:** `CayleyBacharach_GP_Statement` (D0 only), 1–2 days. It already generalises
`mem_span_of_eight` to all `m, n`.

## 5. Risks (plainly)

- **R1 — Bézout with multiplicities is not in Mathlib**, and M2 gives only the Hilbert-function count. Getting from
  "Hilbert function = mn" to "Σ local lengths = mn" needs local–global (D2) and finiteness of `V(F)∩V(G)`. This is the
  dominant cost. Neither AF+BG nor the general CB can be proved faithfully without it, because the distinct-points
  hypothesis only bites through Bézout.
- **R2 — Duality (D4).** No Serre duality is needed, but the elementary CB proof needs the socle of a graded CI in
  2 variables, i.e. the symmetry of its Hilbert function together with perfectness of the multiplication pairing.
  This is a genuine Gorenstein statement and has no Mathlib support. Fallback: an explicit resultant or Sylvester
  argument for binary forms, which is plausible but unestimated.
- **R3 — The local ring.** `intersectionMult` uses the localisation `S_𝔭` of the 3-variable ring at the homogeneous
  prime of a point. Fulton uses `𝒪_P(𝔸²)` after dehomogenising. They agree because `S_𝔭 ≅ 𝒪_P[t]_{(𝔪)}`-type
  are related by adjoining the transcendental `t = z` (the cone variable): `S_𝔭 ≅ 𝒪_P(𝔸²)[t]_{𝔪[t]}`. This is a flat
  local extension with `𝔪·S_𝔭` maximal (residue field `K(t)`, not `K`), so lengths (`ℓ(M ⊗ S_𝔭) = ℓ(M)`) and ideal
  memberships (faithful flatness) agree. Proving that is real work (D5/D6),
  and if jack's M1 defines `I(P;·,·)` in the affine chart, a bridge is required.
- **R4 — "Expected dimension of forms through a divisor".** We never use it as a black box. Everything is pinned to
  the M2 count of `(F,G)_d`, plus the explicit `ImposesIndependentConditions` (a definitional dimension equality).
  The risk would be any proof step that silently assumes `Γ` imposes independent conditions in degree `≥ m+n−2`.
  That is equivalent to AF+BG reduced, not free.
- **R5 — Truncated subtraction.** `m + n − 3` truncates in ℕ. The statements avoid it either through `s + 3 ≤ m + n`
  or through `3 ≤ m + n` (needed: at `m = n = 1`, a nonzero constant would otherwise be a counterexample).
  `l − m`, `l − n` in AF+BG are paired with `l < m → A = 0`.
- **R6 — `multAt` convention.** `sSup` of an unbounded set is `0` in ℕ, so `multAt v 0 = 0` rather than `∞`. Use it only for `H ≠ 0`
  (it is only used in the non-chosen `MultBoundOnIntersection`).
- **R7 — Source verification.** All Fulton citations are unverified (see the header). EGH CB4 is the reference for the
  `mn − 1` statement with no general-position hypothesis.
