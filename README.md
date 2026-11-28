# Paper M — Plane curves: Bézout, Max Noether (AF+BG), Cayley–Bacharach

Lean 4 / Mathlib formalisation supporting **Paper M** (final, 2026-11-28).

## What is proved

* **Bézout with multiplicities** — `∑_P I(P; F, G) = m n` over an algebraically closed field, with the
  graded count `dim_K (S/(F,G))_d = m n` for `d ≥ m + n − 2` and the local–global splitting.
* **Max Noether's AF+BG theorem** — in ideal-membership, degree and reduced forms, with the
  multiplicity-bound sufficient condition.
* **Cayley–Bacharach at an omitted point** for arbitrary degrees `m`, `n` in the reduced form `s + 3 ≤ m + n`,
  via the two-line Koszul lemma, plus the cubic (nine-point) corollary and the general-position form.
* **The §2 counterexample**, formalised: `F = X₁X₂ − X₀²`, `G = X₁(X₁ − X₂)`, `H = (X₀+X₁)(X₀−X₂)` have
  exactly three common zeros with local lengths `2, 1, 1`; `H` vanishes at all of them but `H ∉ (F, G)`.
  So AF+BG with "vanishes at every common zero" as hypothesis is false.

## Layout

| Path | Contents |
|---|---|
| `PaperM/` | twelve library modules |
| `PaperM.lean` | root module |
| `checks/` | `AxiomsAll`, `AxiomsGate`, `AxiomsSweep`, `Layer9Axioms`, `Layer9Inventory`; layer-8 satisfiability witnesses `w_easy`, `Satisfiability`, `SatisfiabilityB`; `Counterexample` |
| `gate.sh` | rebuild, forbidden-token scan, `#print axioms` for 65 declarations, axiom sweep |
| `tests/` | tamper suite (planted defects the gate must reject) |

## Build

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get     # Mathlib cache for the pinned revision
lake build             # Build completed successfully (8718 jobs)
bash gate.sh           # PASS (65 declarations, standard axioms only)
lake env lean checks/Counterexample.lean
```

Lean `v4.33.1`; Mathlib pinned at `0df444a360eaa60ab8c11dca51a86af692955474` (`lake-manifest.json`).

## Commits

| commit | what it adds |
|---|---|
| `9ad60d4` | the library (81 tracked files) |
| `e34b287` | the three layer-8 satisfiability witness programs (475 lines) |
| `6c87bd4` | `checks/Counterexample.lean` (369 lines) and the layer-8 fresh-clone receipt |
| `4a66462` | independent verification report for the counterexample |

The library modules are byte-identical across these commits; the later ones touch only `checks/` and reports.

## Honesty note

Max Noether's AF+BG theorem and Bézout with multiplicities were formalised independently, a week earlier,
in `FormalCommons/plane-curves` (PRs #315, #306, #275). The claimed contribution here is the omitted-point
step for arbitrary degrees and the formalisation of this route, not priority for AF+BG.

## Paper and supporting material

The paper and its supporting material — the verification record (per-layer results, the two-machine
receipts, the bridge and restatement audits, the prior-art search, the review rounds) and the check
programs — are in the `PaperM` folder of
<https://github.com/jpbald93/LEAN-verification>. The paper itself is `preprint/` in that folder.

The code is released under the Apache License 2.0 (see `LICENSE`).
