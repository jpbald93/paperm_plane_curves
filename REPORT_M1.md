# REPORT M1 — local intersection multiplicity at a rational point of ℙ² (jack)

Machine: jackagent@100.72.132.55 (`gmktec`), project `~/paperM_jack`, Lean v4.33.1 + Mathlib v4.33.1.
Work window: 2026-11-26 17:03 → 18:06 UTC (~63 min of the 240-min time box).

## Result per target

| # | Target | Status | Lean name |
|---|--------|--------|-----------|
| 1 | Definition + chart independence | **PROVED** | `intMult`, `intMult_chart_independent` (also `intMultAt_chart_independent`) |
| 2 | Support | **PROVED** | `intMult_ne_zero_iff`, `intMult_eq_zero_iff` |
| 3 | Additivity in the first argument | **PROVED** (no hypotheses at all) | `intMult_mul_left`; module lemma `length_quot_mul_eq_add` |
| 4 | Lines | **PROVED** | `intMult_linForm` |
| 5 | Positivity | **PROVED** (coprimality not even needed) | `one_le_intMult`, `one_le_intMult_of_isRelPrime` |
| 6 | Stretch: `I ≥ mult_P F · mult_P G` | **PROVED** | `multP_mul_multP_le_intMult` |

No `sorry` / `admit` / `axiom` / `native_decide` / `maxHeartbeats` overrides. Every headline theorem
depends only on `[propext, Classical.choice, Quot.sound]` (output below).

## Exact definition (what `I(P;F,G)` is)

`K` a field, `S = MvPolynomial (Fin 3) K`, `P : Projectivization K (Fin 3 → K)`.

- `Aff i := {j : Fin 3 // j ≠ i}` (the two affine coordinates of chart `i`).
- `dehom i : S →ₐ[K] MvPolynomial (Aff i) K`, `X_i ↦ 1`, `X_j ↦ X_⟨j,_⟩`.
- `affPt v i : Aff i → K`, `j ↦ v j / v i`.
- `ptIdeal i q := RingHom.ker (eval q)` (= `span {X_j - C (q j)}`, proved as `ptIdeal_eq_span`).
- `Loc i q := Localization.AtPrime (ptIdeal i q)`; `locMap i q : S →ₐ[K] Loc i q` = dehomogenise then localise.
- `chartMult i q F G := Module.length K (Loc i q ⧸ Ideal.span {locMap i q F, locMap i q G})` (value in `ℕ∞`).
- `intMultAt v i F G := chartMult i (affPt v i) F G`.
- `intMult P F G := intMultAt P.rep (chartIdx P) F G`, where `chartIdx P` is a chosen index with `P.rep i ≠ 0`.
- `OnCurve P F := eval P.rep F = 0` (independent of the representative for homogeneous `F`: `onCurve_mk_iff`).

So `I` is literally the `K`-length of `O_{q} ⧸ (f, g)` with `O_q = K[X_j : j≠i]_{𝔪_q}`, as in the brief.
Values live in `ℕ∞`; `⊤` occurs exactly when the length is infinite (e.g. a common component through `P`,
Fulton's `∞`).

## Exact statements

```lean
-- T1
theorem intMult_chart_independent (P : Projectivization K (Fin 3 → K))
    {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    (v : Fin 3 → K) (hv : v ≠ 0) (hP : P = Projectivization.mk K v hv) (i : Fin 3) (hi : v i ≠ 0) :
    intMult P F G = intMultAt v i F G
-- (any representative v of P, any chart i with v i ≠ 0)

-- T2
theorem intMult_ne_zero_iff (P) {F G} {m n} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    intMult P F G ≠ 0 ↔ OnCurve P F ∧ OnCurve P G
theorem intMult_eq_zero_iff (P) {F G} {m n} (hF) (hG) :
    intMult P F G = 0 ↔ ¬ OnCurve P F ∨ ¬ OnCurve P G

-- T3, module-level lemma (any K-algebra R)
theorem length_quot_mul_eq_add (a b c : R)
    (hb : ∀ z, b * z ∈ Ideal.span {c} → z ∈ Ideal.span {c}) :
    Module.length K (R ⧸ Ideal.span {a * b, c}) =
      Module.length K (R ⧸ Ideal.span {a, c}) + Module.length K (R ⧸ Ideal.span {b, c})
-- T3, local ring (chart form) and at P — no hypotheses
theorem chartMult_mul_left' (i) (q) (F G H) :
    chartMult i q (F * G) H = chartMult i q F H + chartMult i q G H
theorem intMult_mul_left (P) (F G H : MvPolynomial (Fin 3) K) :
    intMult P (F * G) H = intMult P F H + intMult P G H

-- T4   (linForm a = ∑ C (a j) * X j; "distinct lines" = independent coefficient vectors)
theorem intMult_linForm (P) {a b : Fin 3 → K} (hab : LinearIndependent K ![a, b])
    (hPa : OnCurve P (linForm a)) (hPb : OnCurve P (linForm b)) :
    intMult P (linForm a) (linForm b) = 1

-- T5
theorem one_le_intMult (P) {F G} {m n} (hF) (hG) (hPF : OnCurve P F) (hPG : OnCurve P G) :
    1 ≤ intMult P F G
theorem one_le_intMult_of_isRelPrime (P) {F G} {m n} (hF) (hG) (_hFG : IsRelPrime F G)
    (hPF : OnCurve P F) (hPG : OnCurve P G) : 1 ≤ intMult P F G   -- brief's form; hFG unused

-- T6
theorem multP_mul_multP_le_intMult (P) (F G : MvPolynomial (Fin 3) K) :
    ((multP P F * multP P G : ℕ) : ℕ∞) ≤ intMult P F G
```

`multP P F := ord0 (transl i q (dehom i F))` with `i = chartIdx P`, `q = affPt P.rep i`, `transl i q` the
translation `X_j ↦ X_j + q_j`, and `ord0 p := sSup {k | p ∈ (X_j)^k}` — the lowest total degree of a monomial
of `f(q + x)`, i.e. Fulton's `m_P(F)` (`ord0 0 = 0` by Lean's `sSup` convention on an unbounded set; for
nonzero homogeneous `F` the dehomogenisation is nonzero, so this convention never matters there).

## How each proof goes (for the paper)

- **T1.** For `v i, v k ≠ 0`, `X_i` is a unit in `O_k` (its residue is `v i / v k ≠ 0`). `chg : O_i → O_k`
  sends `x_j ↦ X_j / X_i` (lifted through the localisation because it maps `𝔪_q`-complements to units —
  checked with the residue map). For homogeneous `F` of degree `m`: `chg (f_i) = X_i^{-m} · f_k`
  (`chg_locMap`), so `chg` carries `(f_i, g_i)` to `(f_k, g_k)` up to units. `chg_k∘chg_i = id` both ways
  gives an `AlgEquiv` (`chgEquiv`), hence a `K`-linear equivalence of the quotients and equal lengths.
  Representative independence is `affPt (c • v) = affPt v`.
- **T2.** Length 0 ⇔ quotient trivial ⇔ `(f,g) = ⊤` ⇔ (local ring) `f` or `g` is a unit ⇔ residue
  `≠ 0` ⇔ `F(v) ≠ 0` or `G(v) ≠ 0` (residue of `f` is `(v i)^{-m} F(v)`).
- **T3.** Module lemma: `0 → R/(a,c) →·b R/(ab,c) → R/(b,c) → 0` is exact when `b` is a nonzerodivisor
  mod `c`; `Module.length_eq_add_of_exact`. In `O` (a UFD, Mathlib instance) this applies whenever
  `g, h` are coprime. If they are not coprime they share a prime `p`, and then **both sides are `⊤`**:
  `O/(p)` is a domain, so finite length would make it a field, i.e. `(p) = 𝔪`; but `𝔪` is not principal
  (`maximalIdeal_ne_span_singleton`, via two first-order Taylor maps `O → K[ε]` in the two coordinate
  directions). Hence additivity holds in `ℕ∞` with no hypotheses.
- **T4.** Two independent linear forms through `v` generate `𝔪_q·O`: every `x_j - q_j` is the
  dehomogenisation of a form `u` with `u·v = 0`, and such `u` lies in `span{a, b}` (linear algebra
  in `K³`: `mem_span_pair_of_orthogonal`). `O/𝔪 ≅ K` has length 1.
- **T5.** Immediate from T2 (`I ≠ 0` and `1 ≤ x ↔ x ≠ 0` in `ℕ∞`); coprimality is not needed.
- **T6.** `length_K(O/𝔪^k) = k(k+1)/2` (`O/𝔪^k ≅ A/𝔪_q^k ≅ A/(x_j)^k` by translation, whose dimension
  is the number of monomials of degree `< k` in 2 variables). Then Fulton's right-exact sequence
  `O/𝔪ⁿ × O/𝔪ᵐ → O/𝔪^{m+n} → O/((f,g)+𝔪^{m+n}) → 0` gives
  `I ≥ length O/((f,g)+𝔪^{m+n}) ≥ tri(m+n) − tri(m) − tri(n) = m n` (`mul_le_length_quot`,
  stated for any `K`-algebra with such a length function).

## Files

| File | Lines | sha256 |
|------|-------|--------|
| `PaperM/Mult.lean` | 1081 | `67c73f73d90e59ce9c14aacaa6b0df9960ce0a9b0b8960edcf390d84ca56afb2` |
| `PaperM.lean` (root; now `import PaperM.Mult`) | 6 | `ba54e72968ee7ef5ae6dc25abb42f08fb01b54630ba7600f10b5bb41a7057d0a` |

No `PaperM/Basic.lean` was needed. Nothing outside `~/paperM_jack` was touched; no external code was used.

## Compile commands and output tails

```
$ cd ~/paperM_jack && ~/.elan/bin/lake env lean PaperM/Mult.lean ; echo exit=$?
exit=0                                   # no output: no errors, no warnings

$ ~/.elan/bin/lake build
✔ [8706/8708] Built PaperM.Mult (5.2s)
✔ [8707/8708] Built PaperM (2.4s)
Build completed successfully (8708 jobs).

$ grep -nE "sorry|admit|native_decide|^axiom|maxHeartbeats" PaperM/Mult.lean ; echo $?
1                                        # no matches

$ ~/.elan/bin/lake env lean /tmp/Ax.lean    # #print axioms on the headline theorems
'PaperM.intMult_chart_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.intMultAt_chart_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.intMult_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.intMult_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.length_quot_mul_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.intMult_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.intMult_linForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.one_le_intMult' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.one_le_intMult_of_isRelPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.multP_mul_multP_le_intMult' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Caveats for the follow-up job

- `I` takes values in `ℕ∞`. Finiteness when `F`, `G` have no common component through `P` is **not**
  proved here (not one of the targets); it is the natural next lemma (needed for Bézout).
- T3–T6 do not need homogeneity hypotheses (they are statements about the chosen chart); T1, T2, T5 do.
- T4 formalises "distinct linear forms" as linearly independent coefficient vectors (i.e. distinct lines;
  proportional forms define the same line and give `I = ⊤`).
