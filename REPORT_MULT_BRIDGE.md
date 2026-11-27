# REPORT — `multAt` / `multP` bridge and `Defs.lean` docstring update (jack)

Brief: `BRIEF_MULT_BRIDGE.md`. Everything was done on jack in `/home/jackagent/paperM_jack`, with no ssh,
no `lake update` and no cache fetch.

**Result:** `bash gate.sh` → `PASS (65 declarations, standard axioms only)` (it was 54 before; the 11 new
names are listed below). The sweep covers 836 PaperM constants with 0 nonstandard axioms.
`bash tests/tamper.sh` → `ALL TAMPERING TESTS REJECTED / PASS (6/6 defects rejected)`, including the
3 deep variants, and the real tree was left untouched.

## 1. New module `PaperM/MultBridge.lean` (361 lines, imported from `PaperM.lean`)

### Main theorem
```lean
theorem multP_mk_eq_multAt (v : Fin 3 → K) (hv : v ≠ 0) {H : S} {m : ℕ}
    (hH : H.IsHomogeneous m) : multP (Projectivization.mk K v hv) H = multAt v H
```
This holds over any field, for any form `H`. **`H ≠ 0` is not needed.** For `H = 0` both sides are `0`,
because both are `sSup` of all of `ℕ`, which is `0` by convention. So there is **no discrepancy in any
corner**, and no extra hypothesis was added.

### Proof idea
Pick a chart `i` with `v i ≠ 0`, set `q = affPt v i`, and let `B = K[t][x_j : j ≠ i]`.
1. `ξ : S → B` sends `X_i ↦ v_i t` and `X_j ↦ v_j t + x_j`. It has a left inverse
   `η : t ↦ X_i/v_i, x_j ↦ X_j − q_j X_i` (`etaP_xiP`).
   - The constant coefficient of `ξ p` is `p(t v)`, so `ξ(𝔭_v) ⊆ (x)`.
   - `η(x_j)` is a linear form vanishing at `v`, so `η((x)) ⊆ 𝔭_v`.
   - Together these give `H ∈ 𝔭_v^r ↔ ξ H ∈ (x)^r` (`mem_pointIdeal_pow_iff_xiP`).
2. Let `τ : x_j ↦ (v_i t)·x_j` and let `H` be homogeneous of degree `m`. Then
   `τ(ξ H) = (v_i t)^m · transl q (dehom i H)` (`tauP_xiP_homog`).
   Comparing coefficients, `coeff_d (ξ H) = 0 ↔ coeff_d (H(1, q+x)) = 0` (`coeff_xiP_eq_zero_iff`).
   Hence `H ∈ 𝔭_v^r ↔ transl q (dehom i H) ∈ (x)^r` (`mem_pointIdeal_pow_iff_transl`).
3. It follows that `multAt v H = ord0 (transl q (dehom i H))` in any chart with `v i ≠ 0`
   (`multAt_eq_ord0`). Changing representative uses `affPt_smul`.

### Proved names added to `gate.sh` REQUIRED (11)
| name | statement |
|---|---|
| `multP_mk_eq_multAt` | `multP (mk K v hv) H = multAt v H` (the main theorem) |
| `multP_eq_multAt_rep` | `multP P H = multAt P.rep H` |
| `multAt_eq_ord0` | `multAt v H = ord0 (transl i q (dehom i H))` for any chart with `v i ≠ 0` |
| `mem_pointIdeal_pow_iff_transl` | `H ∈ 𝔭_v^r ↔ transl i q (dehom i H) ∈ (x)^r` |
| `le_multAt_iff` | `H ≠ 0 → (r ≤ multAt v H ↔ H ∈ 𝔭_v^r)` (uses Krull intersection) |
| `multAt_pos_iff` | form `H ≠ 0`: `0 < multAt v H ↔ H(v) = 0` |
| `multAt_eq_zero_iff` | form `H ≠ 0`: `multAt v H = 0 ↔ H(v) ≠ 0` |
| `multP_pos_iff` | the same criterion for `multP` |
| `multAt_le_intMult` | `L ≠ 0` a form with `L(v) = 0`: `multAt v H ≤ intMult [v] L H` |
| `multAt_le_intMult_linForm` | the same for a line `linForm a`, `a ≠ 0`, `a ⬝ v = 0` |
| `intMult_eq_zero_of_eval_ne_zero` | `L(v) ≠ 0 → intMult [v] L H = 0` |

The positivity lemmas genuinely need `H ≠ 0`: for `H = 0`, `multAt = 0` but `H(v) = 0`.

### The chain to `intMult`: the literal statement is false, and the true one is only partly proved
The brief asks for `multAt v H = (intMult (mk K v hv) L H).toNat` for a line with `L(v) ≠ 0`.
**This is false whenever `H(v) = 0`.** If `L(v) ≠ 0`, the point is not on `L`, so
`intMult [v] L H = 0` (`intMult_eq_zero_of_eval_ne_zero`, proved), while `multAt v H ≥ 1`.

The classical fact (Fulton §3.1) uses a line **through** `P` that is not tangent to `H` at `P`, i.e.
`L(v) = 0` and `L` not dividing the leading form of `H` at `P`. In that case
`I(P; L, H) = mult_P(H)`.
- **Proved:** one direction, `multAt v H ≤ intMult [v] L H` for any nonzero `L` with `L(v) = 0`
  (`multAt_le_intMult`, `multAt_le_intMult_linForm`). It comes from
  `multP_mul_multP_le_intMult` together with `multAt v L ≥ 1`.
- **Not proved:** the reverse inequality under the non-tangency hypothesis. It would need the
  equality case of Fulton's estimate for a line, i.e. computing `O/(ℓ, h) ≅ K[x]_{(x)}/(h|_ℓ)` and the
  order of `h` restricted to `ℓ`. None of the existing modules contain this. It is the remaining obstruction to an
  equality chain, and is reported here rather than forced.

## 2. Docstring update in `PaperM/Defs.lean` (comments only)
Two comment edits:
- **`LocalAt` docstring:** replaced "to be proved, see `DESIGN_M4.md`, risk R3" with "this is proved in
  `PaperM/DefsBridge.lean`, see `intersectionMult_eq_intMult`".
- **`intersectionMult` docstring:** replaced "Intended to agree … that bridge is jack's M1 / risk R3 in
  `DESIGN_M4.md`" with a sentence saying it agrees with `intMult` via
  `intersectionMult_eq_intMult` / `intersectionMult_eq_intMult_of_homog` (`PaperM/DefsBridge.lean`).

No declaration, hypothesis or proof line changed. To check this, I put the two old comment texts back
into the edited file and hashed it: the result is exactly the original hash `3db3a163…`. No "R3" wording
remains in `Defs.lean`. `lake build` (inside the gate) and `gate.sh` are green.

### sha256: before and after
| file | before | after |
|---|---|---|
| PaperM/Bridge.lean | e2ee7da8… | unchanged |
| PaperM/CBFull.lean | 7cc63f7a… | unchanged |
| PaperM/CBGeneral.lean | 089a5558… | unchanged |
| PaperM/DefsBridge.lean | 13b7f962… | unchanged |
| PaperM/Graded.lean | 2f5fbc05… | unchanged |
| PaperM/Layer9Bridge.lean | d0d1b7b1… | unchanged |
| PaperM/Mult.lean | 67c73f73… | unchanged |
| PaperM/Noether.lean | 915e4b94… | unchanged |
| PaperM/Reduced.lean | a949886a… | unchanged |
| PaperM/Defs.lean | 3db3a163e12231ceed37f73ba65f3f1f72dec513e4cccdbe53aa2dbc81cab2e0 | 57389e32716dff7d43d79f80e2036f4d279f006f8a2d5200da50c80db276a79e (comments only) |
| PaperM/MultBridge.lean | — | 4c0c3b469ff0d86d6ddb26343b55bb2336d35dc9aa062c8fb5a30bbe9609aab4 (new) |
| PaperM.lean | 4b75eb17… | f4756710… (added `import PaperM.MultBridge`) |
| gate.sh | f2dc3c0e… | f68493ae… (11 names appended to REQUIRED) |

The brief counts seven other modules; there are actually nine pre-existing modules besides `Defs`, and
all nine are byte-identical. Full hashes are in `/tmp/opencode/hash_before.txt` and
`hash_after.txt`, and the tamper run's own lists are in `checks/evidence/`.

## Verification
- `bash gate.sh` → `PASS (65 declarations, standard axioms only)`. Log: `checks/evidence/gate_last.log`.
- `bash tests/tamper.sh` → `PASS (6/6 defects rejected)`, plus the deep sorry/axiom/native variants.
- `MultBridge.lean` contains no `sorry`, `axiom`, `native_decide`, `set_option` or notation other than
  the allowed `local notation "S"`. The gate's stage 0 checks this.
