# BRIEF — close the second multiplicity gap (`multAt` vs `multP`), jack

You are running **ON jack**, in `/home/jackagent/paperM_jack`. Do not ssh anywhere; do not run `lake update`
or `lake exe cache get`. `PaperM/DefsBridge.lean` (521 lines) is done and green — `intersectionMult` equals
`intMult` for all forms over any field; gate is `PASS (54 declarations, standard axioms only)`.

Two follow-ups, both small.

## 1. The remaining pair: `multAt` vs `multP`

`PaperM.Defs.multAt v H : ℕ` is the largest `r` with `H ∈ pointIdeal v ^ r` (order of vanishing at `[v]`).
`PaperM.multP` (in `Mult.lean`) is the chart-based multiplicity of a form at a point. Prove, in a NEW module
`PaperM/MultBridge.lean` (write incrementally, ≤120 lines per tool call):

```
multP (Projectivization.mk K v hv) H = multAt v H      -- for H homogeneous, H ≠ 0, any field
multAt_pos_iff / multAt_eq_zero_iff …                  -- only if they come out cheap
```

and, if it is genuinely available, the chain the paper will cite once:

```
multAt v H = (intMult (mk K v hv) L H).toNat  for a line L with L(v) ≠ 0   -- or report the exact obstruction
```

If `multAt` and the chart order disagree in any corner (e.g. `H = 0`, or `v i = 0` for every chart — impossible),
record it as a discrepancy rather than forcing a hypothesis. Add the proved names to `gate.sh` REQUIRED, re-run
`bash gate.sh` and `bash tests/tamper.sh`, and write `REPORT_MULT_BRIDGE.md`.

## 2. Docstring truth-up in `Defs.lean` (now permitted)

`Defs.lean` still says the `LocalAt`/`intersectionMult` bridge is "to be proved, see DESIGN_M4.md, risk R3".
It is proved now. Change **only comment text**: the `LocalAt` docstring and the `intersectionMult` docstring, to
name the theorem (`intersectionMult_eq_intMult`, `PaperM/DefsBridge.lean`) and drop the R3 wording. Do not touch a
single declaration, hypothesis or proof line; after the edit, `lake build` and `bash gate.sh` must both stay green
and the sha256 of the other seven modules must not change (record the before/after hashes).
