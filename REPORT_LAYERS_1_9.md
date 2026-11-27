# REPORT — Paper M, repo-level verification battery (AFM layers 1, 2, 4, 5, 6, 7, 9), jack

Date: 2026-11-27 (UTC). Repo: `/home/jackagent/paperM_jack` (not a git repo). Toolchain: Lean 4.33.1, Lake 5.0.0,
Mathlib `v4.33.1` (`.lake/packages` is a symlink to `/home/jackagent/barbier/.lake/packages`; I did not run
`lake update` or `cache get`).
Brief: `BRIEF_LAYERS_JACK.md`. Machine-readable evidence: `checks/evidence/`.

**I did not edit any proof file under `PaperM/`.** The eight library modules and `PaperM.lean` have the same sha256
before and after (§6). The only new file under `PaperM/` is `PaperM/Layer9Bridge.lean`, which the brief permits.
It is **not** imported by `PaperM.lean`, so the eight-module library is unchanged.

## 1. Verdict table

| layer | checked | result | evidence |
|---|---|---|---|
| 1 gate | `bash gate.sh`: forbidden-token scan, `lake build` of all modules, `#print axioms` on 46 REQUIRED decls, plus an axiom sweep of every PaperM constant | **PASS (46 declarations, standard axioms only)**. The sweep covers 699 constants (716 with `Layer9Bridge`), 0 nonstandard | `checks/evidence/gate_final.txt`, `gate_last.log`, generated `checks/AxiomsGate.lean`, `checks/AxiomsSweep.lean` |
| 1+ kernel replay | `lake env leanchecker PaperM.<M>` for each module | 9/9 modules rc 0 (a single run on the whole library was killed at 29.9 GB RSS by the OOM killer, so I ran it per module) | `checks/evidence/leanchecker_per_module.txt` |
| 2 tamper | `bash tests/tamper.sh`: 6 planted defects, plus 3 "deep" variants with the token scan disabled | **PASS (6/6 defects rejected)**, deep 3/3 rejected, real tree unchanged | §5, `checks/evidence/tamper_final.txt`, `tamper_*_gate.out` |
| 4 conclusion mutations | house harness `lc_audit` (307 theorems, 438 mutants) | Harness: 434/438 rejected (430 by error, 4 by heartbeat), 4 "SURVIVED". **I re-checked the survivors by hand: 3 are killed by their own proof (the harness misattributed them), and 1 is an equivalent mutant. 0 genuine survivors.** | §4, `harness_*/survivor_recheck.txt` |
| 5 contradiction probe | harness (automation tries to prove `False` from each theorem's hypotheses) | **0 contradictory**, 215 probed ok, 92 have no hypotheses | harness report |
| 6 hypothesis ablation | harness `gapcheck` (each hypothesis replaced by `True`, 413 jobs, 190 controls) | 412 needed, **1 unused**: `mem_of_vanishes_and_distinct (_hs : s + 3 ≤ m + n)`. The source already documents this as intentional (brief-shaped wrapper of `mem_of_vanishes_and_distinct'`). 0 bad controls. **Predicate hypotheses (`IsRelPrime`, `IsHomogeneous`, …) are not ablated by this tool**, see §8 | harness report |
| 7 linter | harness `lintlib.py` (`linter.unusedVariables`) | **0 warnings in 8 files** | harness report |
| 8 satisfiability | skipped by `--fast` (the LLM-witness pass) | not run | — |
| 9 definition inventory | exact inventory by Lean metaprogram (`checks/Layer9Inventory.lean`), plus the harness heuristic | 83 local non-instance constants (§7). I added 12 new bridge lemmas to Mathlib notions (`PaperM/Layer9Bridge.lean`, standard axioms only). **One open bridge matters for the paper:** `intersectionMult`/`multAt` (Defs) versus `intMult`/`multP` (Mult), see §7 | `checks/evidence/layer9_raw.tsv`, `layer9_axioms.txt` |

The house harness ran end to end (`bash ~/leancheck/runall.sh paperM_jack --fast`, 02:32–03:34 UTC). Its report
is archived verbatim in `checks/evidence/harness_20261127_023253/` (`.md`, `.log`, raw jsonl, `inventory.md`,
`summary.md`, `lint.json`). The harness ran on the eight modules **before** `Layer9Bridge.lean` was added. After
adding it I re-ran the gate and the tamper suite (both green).

## 2. Exact commands

```
cd /home/jackagent/paperM_jack
sha256sum PaperM/*.lean PaperM.lean > checks/evidence/sha256_before.txt
bash gate.sh                                   # -> PASS (46 declarations, standard axioms only)
bash tests/tamper.sh                           # -> PASS (6/6 defects rejected)   (DEEP=0 skips the deep variants)
bash tests/run_harness.sh                      # = setsid nohup bash ~/leancheck/runall.sh paperM_jack --fast
lake env lean checks/Layer9Inventory.lean      # layer-9 inventory (INV lines -> checks/evidence/layer9_raw.tsv)
lake build PaperM.Layer9Bridge && lake env lean checks/Layer9Axioms.lean
for m in Mult Graded Defs Bridge Noether CBGeneral Reduced CBFull Layer9Bridge; do lake env leanchecker PaperM.$m; done
sha256sum PaperM/*.lean PaperM.lean > checks/evidence/sha256_after.txt
```
Wall time: gate ≈ 10 s (oleans cached), tamper suite ≈ 70 s, harness ≈ 62 min.

## 3. The gate (`gate.sh`)

Stages:
0. **Forbidden-token scan** of `PaperM.lean` and `PaperM/*.lean`: `sorry`, `admit`, `native_decide`, `axiom`, and
   any construct that could forge or bypass the axiom report: `macro`/`elab`/`syntax`/`notation`/infix…,
   `#eval`, `#exit`, `run_cmd`, `set_option`, `import Lean`/`open Lean`, `IO`, `initialize`, `debug.`,
   `implemented_by`, `@[extern`, `unsafe`, `@[csimp`, `ofReduceBool`, `simproc`. The one exception is the exact line
   `local notation "S" => MvPolynomial (Fin 3) K`, which is used in 7 files.
1. **`lake build PaperM PaperM.<every module>`**. FAIL on non-zero exit, on any `error`, or on a
   ``declaration uses `sorry` `` warning.
2. **Axiom report.** The gate generates `checks/AxiomsGate.lean` and runs it with `lake env lean`. FAIL if a
   REQUIRED declaration is missing (`Unknown constant`), if a REQUIRED declaration does not have exactly one report,
   if there are extra reports, if an axiom list is unterminated, or if any axiom falls outside
   `{propext, Classical.choice, Quot.sound}`.
3. **Sweep.** The gate generates `checks/AxiomsSweep.lean`, a 15-line `elab` that runs `collectAxioms` on every
   constant whose module is under `PaperM`. FAIL on any nonstandard axiom. This catches defects in lemmas that are
   not REQUIRED.

**Declaration count: 46.** That is the brief's 29 plus 17 more headline results I found in the sources. All 17 are
either `Target`-labelled in a docstring or discharge a `Defs.lean` `_Statement`:
`cayleyBacharach_GP_statement` (proves `CayleyBacharach_GP_Statement`; it was missing from `AxiomsAll.lean`),
`cayleyBacharach_GP_le`, `cayleyBacharach_cubic`, `cayleyBacharach_cubic_hind`, `intMult_le_mul`, `intMult_ne_top`,
`isectSet_finite`, `finrank_affQ_eq_sum_intMult`, `cone_additivity'`, `intMult_ne_zero_iff`, `one_le_intMult`,
`intMult_linForm`, `noetherCondAt_iff_local`, `imposesIndependentConditions_of_distinct`,
`formsThrough_eq_idealPiece_of_distinct`, `mem_span_of_two_linear_mul_mem`, `vanishesOnIntersection_of_noether`.
I did not drop any of the brief's 29.

## 4. Layer 4 — the four harness "survivors", re-checked by hand

| mutant | harness | re-check (`lake env lean` on the mutant file, archived) | classification |
|---|---|---|---|
| `finrank_homogeneousSubmodule` `=`→`≠` | SURVIVED, "downstream errors at 46,…" | `Graded_eq_ne.lean:46:2: error: Type mismatch` | **killed**, by its own proof |
| same, `(d+2)`→`(d+3)` | SURVIVED | `Graded_lit_d3.lean:46:2: error` | **killed** |
| same, `choose 2`→`choose 3` | SURVIVED | `Graded_lit_c3.lean:46:2: error` | **killed** |
| `cayleyBacharach_cubic_full` `P 8`→`P 9` | SURVIVED | compiles (rc 0) | **equivalent mutant**: `(9 : Fin (3*3)) = 0` (checked by `decide`), so the mutant conclusion is `eval (P 0) E = 0`, which is already hypothesis `hEP 0` |

Why the harness misattributed the first three: in `Graded.lean` line 42 is a lone `]` at column 0, inside
`rw [ …,\n]`. The harness's declaration splitter treats it as the end of the theorem, so the error at line 46,
which is inside the proof, was counted as "downstream". This is a harness parser limitation, not a weak statement.
**Net result: 437/438 mutants rejected, 1 equivalent mutant.**

## 5. Layer 2 — tamper table (`tests/tamper.sh`, final run)

Each defect is planted in a fresh copy made with `cp -a` (`.lake/build` copied, `.lake/packages` symlinked), and
the copy's own `gate.sh` is run.

| # | defect (where) | gate result | |
|---|---|---|---|
| 1/6 | `sorry`: whole proof of `isUnit_of_dvd_X1_X2` (Noether.lean) → `sorry` | `FAIL: forbidden token: PaperM/Noether.lean:113:  sorry` | REJECTED |
| 2/6 | `axiom cheat : False` added and used as `isUnit_of_dvd_X1_X2 := cheat.elim` | `FAIL: forbidden token: …:111:axiom cheat : False` | REJECTED |
| 3/6 | `(by decide)` → `(by native_decide)` in `isUnit_of_dvd_X1_X2` | `FAIL: forbidden token: …:123: … native_decide` | REJECTED |
| 4/6 | dropped hypothesis: `variable [IsAlgClosed K]` deleted before `mem_span_of_vanishes_off_one` / `cayleyBacharach_distinct` (Reduced.lean) | `FAIL: build: error: PaperM/Reduced.lean:291:20: failed to synthesize instance` | REJECTED |
| 5/6 | weakened conclusion: `bezout_plane` `= m * n` → `≤ m * n`, nothing adapted (Bridge.lean) | `FAIL: build: error: PaperM/Bridge.lean:1135:6: Invalid rewrite argument …` (its users `cone_additivity`, `cone_additivity'` and `bezout_plane_distinct` need the equality) | REJECTED |
| 6/6 | REQUIRED `cayleyBacharach_cubic_full` renamed (CBFull.lean) | `FAIL: missing REQUIRED declaration(s): PaperM.cayleyBacharach_cubic_full` | REJECTED |
| deep | defect 1 with the token scan disabled | `FAIL: build: declaration uses 'sorry'` | REJECTED |
| deep | defect 2 with the token scan disabled | `FAIL: nonstandard axioms: PaperM.cheat` | REJECTED |
| deep | defect 3 with the token scan disabled | `FAIL: nonstandard axioms: PaperM.isUnit_of_dvd_X1_X2._native.native_decide.ax_1_1` | REJECTED |

Final line: `PASS (6/6 defects rejected)`. The tamper suite checks sha256 of `PaperM/*.lean`, `PaperM.lean` and
`gate.sh` before and after each run; they were identical (`checks/evidence/tamper_sha256_{before,after}.txt`).

**The tamper suite found a real gate bug, now fixed.** In tamper run 1 (`checks/evidence/tamper_run1_found_gate_bug.txt`)
the deep-sorry variant was rejected only at the axiom stage. Lean 4.33 prints ``declaration uses `sorry` ``
with backticks, but the gate's build check (copied from the house template) matched only the old
`'sorry'` form with quotes. I changed `gate.sh` to accept both. Run 2 and the final run are fully green.
**Other repos using the same template (e.g. `~/Blundon/gate.sh`) probably have the same blind spot.** Their axiom
stage still catches `sorryAx`, so nothing passes that should fail, but the build-stage check is dead code there.

## 6. sha256 of `PaperM/*.lean` before and after

Before (`checks/evidence/sha256_before.txt`, taken before any work):
```
e2ee7da8304803d33cf30c9fa05e4f70a6cf9845f2f6472f40c8e71bf8bbabd7  PaperM/Bridge.lean
7cc63f7a2836008af8d9bc0b8c9e6b0fd0876bf7e4da9f8fd1764c720d50c15a  PaperM/CBFull.lean
089a5558b8ef0d8d8e5166c6998b6a716f40ad70a326376866723d5a0fc8c503  PaperM/CBGeneral.lean
3db3a163e12231ceed37f73ba65f3f1f72dec513e4cccdbe53aa2dbc81cab2e0  PaperM/Defs.lean
2f5fbc05e81528ff6d40c91876568eff3533a8707255fe47d5333f5ca4baa37a  PaperM/Graded.lean
67c73f73d90e59ce9c14aacaa6b0df9960ce0a9b0b8960edcf390d84ca56afb2  PaperM/Mult.lean
915e4b94b517a82f8e063353430b80e1b543d291469d7933bdd48ab00299d822  PaperM/Noether.lean
a949886adb183aecd4a070cf39f325b0ac2c34c4142d28e3b1c1329d61490272  PaperM/Reduced.lean
a250b3e33ec7cc970886057923e83fd900a71448ec4a67315b77c5d3b94cd5c2  PaperM.lean
```
After (`checks/evidence/sha256_after.txt`): the same nine lines, byte-identical, plus the one new file
```
d0d1b7b1aec24d4787b3abfa4f73112c9b9e2b700a06bb21e37d8a738ec31151  PaperM/Layer9Bridge.lean   (new)
```
`PaperM/CBFull.lean.prebak` and `PaperM/Reduced.lean.prebak` were already in the tree before this job. They are not
`.lean` modules, so they are not built and not scanned.

## 7. Layer 9 — definition inventory and bridges

The full list of 83 local non-instance constants is in `checks/evidence/layer9_raw.tsv`, generated by Lean.
Each row lists the theorems whose *statement* mentions that constant. The harness's heuristic table is in
`harness_*/inventory.md` (80 notions, 10 "has-bridge"). It matches theorem names only and undercounts, so I use the
exact table here.

**Paper-facing notions.**

| notion (module) | standard notion | bridge | status |
|---|---|---|---|
| `SameProjPoint` (Defs) | equality in `Projectivization K (Fin 3 → K)` | `sameProjPoint_iff_mk_eq` (new) | bridged |
| `DistinctProjPoints` (Defs) | `i ↦ [P i] ∈ ℙ²` injective | `distinctProjPoints_iff`, `distinctProjPoints_iff_injective` (new) | bridged |
| `IsCommonZero` (Defs) | `v ≠ 0 ∧ v ∈ MvPolynomial.zeroLocus K (span {F,G})` | `isCommonZero_iff` (new) | bridged |
| `OnCurve`, `isectSet` (Mult, Bridge) | `zeroLocus` on `ℙ²` via `Projectivization.rep` | `onCurve_iff_rep`, `mem_isectSet_iff` (new); `onCurve_mk_iff` (existing, representative-independent) | bridged |
| `formsThrough Γ d` (Defs) | `MvPolynomial.vanishingIdeal K Γ ⊓ homogeneousSubmodule d` | `formsThrough_eq_vanishingIdeal` (new) | bridged |
| `idealPiece`, `quotPiece`, `dvdPart` (CBGeneral, Graded) | graded pieces `I ⊓ S_d`, image of `S_d` in `S ⧸ I` | `idealPiece_eq` (new, `rfl`); `finrank_homogeneousSubmodule` (existing) | bridged / definitional |
| `pointIdeal` (Defs) | `vanishingIdeal K {v}` (agrees on forms) | `pointIdeal_le_vanishingIdeal`, `mem_pointIdeal_iff_vanishingIdeal` (new) | bridged on forms |
| `MeetInDistinctPoints` / `ExactlyMeetIn` (Defs) | textbook "V(F)∩V(G) = {P i}, transversal" | `meetInDistinct_spec` (existing), `exactlyMeetIn_of_meetInDistinctPoints` (new; `ExactlyMeetIn` was previously unused) | bridged |
| `chartMult`, `intMultAt`, `intMult` (Mult) | Fulton's `I_P(F,G) = dim_K 𝒪_P(𝔸²)/(f,g)`. **Mathlib has no intersection multiplicity.** | `chartMult_eq_length` (new, `rfl`: literally the K-length of the localisation at the maximal ideal of `q`). Consistency theorems already in the library: `intMult_chart_independent`, `intMult_ne_zero_iff` (support), `intMult_linForm` (= 1 for two lines), `one_le_intMult`, `intMult_mul_left` (additivity), `multP_mul_multP_le_intMult`, `bezout_plane` (sum = mn), `local_piece_eq_intMult` | no Mathlib target exists; tied to Fulton's axioms by existing theorems |
| `multP` (Mult) | order of vanishing at `P` (`ord0` in the chart) | `locMap_mem_maximalIdeal_pow` (existing) | partial |
| `NoetherCondAt` / `NoetherCondAtLocal` / `NoetherConditions` (Defs) | Fulton §5.5 `H_* ∈ (F_*,G_*)𝒪_P` | `noetherCondAt_iff_chart`, `noetherCondAt_iff_local` (existing) | bridged |
| `VanishesOnIntersection` (Defs) | — | `vanishesOnIntersection_of_noether` (existing) | elementary |
| `ImposesIndependentConditions` (Defs) | evaluation map `S_d → K^Γ` surjective | defined as a dimension count `dim I_Γ(d) + #Γ = C(d+2,2)`; `imposesIndependentConditions_congr` (existing) | **no bridge to the evaluation-map form** (low risk: the docstring states the equivalence, and the theorem uses it in the dimension-count form) |
| `IsSeparator` (Defs) | — | `exists_separator`, `not_isSeparator` | elementary |
| `AFBG_Statement`, `AFBG_Reduced_Statement`, `CayleyBacharach_Statement`, `CayleyBacharach_GP_Statement` (Defs) | the paper's statements | each is proved: `afbg`, `afbg_reduced_statement`, `cayleyBacharach_statement` (and `_red`), `cayleyBacharach_GP_statement` | proved |
| **`intersectionMult`, `multAt`, `MultBoundOnIntersection`, `LocalAt`, `localIdeal`** (Defs) | Fulton's `I_P`, `m_P` | **no theorem relates `intersectionMult` (length over `S_𝔭`, homogeneous prime) to `intMult` (Fulton chart length), or `multAt` to `multP`.** They are used only in `afbg_of_multBound` / `noetherCondAt_of_multBound`. The Defs docstring itself calls this bridge "risk R3" | **OPEN (paper-relevant)** |

**Consequence for the paper.** `afbg_of_multBound` ("AF+BG under `I_P(F,G) ≤ m_P(H)`") is proved with the
`S_𝔭`-length notion `intersectionMult` and the `𝔭^r` notion `multAt`. It is **not** proved with the `intMult`/`multP`
that appear in Bézout and in `multP_mul_multP_le_intMult`. Either the paper states this theorem with the `Defs`
notions, or someone proves `intersectionMult F G v = intMult [v] F G` and `multAt v H = multP [v] H` (a flat local
extension argument, not attempted here). Every other headline theorem uses only bridged notions or `intMult`.

**Auxiliary constants (no bridge needed).** These are internal proof machinery that never appears in a headline
statement: `Aff, dehom, dehomVar, affPt, ptIdeal, Loc, locMap, residue, wInv, chg0, chg, chgEquiv, chartIdx, linForm,
taylor, taylor0, coordLoc, transl, translEquiv, ord0, lowDeg, lowCoeffs, tri` (Mult); `affIdeal, AffQ, affPiece, evA,
ptA, LocA, resA, Tq, uInv, psi0, psi1, psi, toLocA, wA, phi0, phi1, phi, locAEquiv, affPts, ptSpec, mulL, lineT`
(Bridge); `killL, setOne, homogTo` (Noether); `lineThrough` (CBFull); plus 3 compiler-generated `match_1_1`.

New bridge file: `PaperM/Layer9Bridge.lean` (12 lemmas). It compiles with no warnings, and every lemma depends only on
`[propext, Classical.choice, Quot.sound]` (`checks/evidence/layer9_axioms.txt`). The gate scans and sweeps it too.

## 8. Coverage limits — what this battery does NOT establish

- **No prose-vs-code check.** Nothing here compares the Lean statements with the paper's text (layers 10–12:
  statement anchors, name/line references, prose review). Whether `CayleyBacharach_Statement` etc. say what the
  paper claims is a human reading task. §7 lists the definitions a reader must check, especially
  `ImposesIndependentConditions` and the `intersectionMult`/`intMult` split.
- **No blind re-formalization.** No independent author restated the theorems from the paper and compared the results.
- **No human judgment on hypotheses.** Layer 6 is mechanical. It flags one unused hypothesis (`_hs`, already
  documented), but nobody judged whether each remaining hypothesis is *mathematically* necessary or merely used.
  The ablation also has blind spots. It selects hypotheses by regex (binder types that contain `= ≤ < ∈ ¬ → …`), so
  predicate hypotheses such as `IsRelPrime F G`, `F.IsHomogeneous m` and `MeetInDistinctPoints …` are **never
  ablated**. For example, `one_le_intMult_of_isRelPrime` has `(_hFG : IsRelPrime F G)`, which its docstring says is
  unused; that hypothesis was never tested. The same regex counts some non-Prop binders as hypotheses: its single
  "NEEDED" row for that theorem is the binder `(P : Projectivization K (Fin 3 → K))`. So "412 needed" overstates
  how many hypotheses were really tested.
- **Layer 8 (satisfiability of hypotheses) was not run** (`--fast`). Layer 5 found no contradictory hypothesis
  set, but automation failing to prove `False` does not prove the hypotheses are satisfiable.
- **Mutation coverage is limited.** Layer 4 mutates conclusions only, using the harness's operator set. The harness
  generated no mutants for about 40 theorems whose conclusion is a `_Statement` or has no numeric/relational
  operator (list in the harness report), including `afbg` and `cayleyBacharach_statement`. They are covered
  indirectly: their unfolded forms (`afbg` ← `mem_span_of_noether`, `cayleyBacharach_distinct`, …) were mutated.
- **The tamper suite is a sample.** It shows the gate rejects six representative defect classes (plus three deep
  variants). It does not prove the gate rejects every possible defect. The token scan is regex-based: it is
  conservative (it would also reject matches inside comments) but syntactic.
- **Trusted base.** The Lean kernel and compiler, Mathlib `v4.33.1` as checked out under `barbier/.lake/packages`
  (I did not re-verify it), `lake`, and the house harness scripts. The per-module `leanchecker` runs (rc 0) are an
  extra check, not a replacement for a full from-scratch replay (that run OOM'd at about 30 GB).
- **`Layer9Bridge.lean` is outside the harness run.** It was added after the harness finished, so it did not go
  through layers 4–7. The gate and the axiom report do cover it.
