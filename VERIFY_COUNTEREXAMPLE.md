# Independent verification of the Paper M §2 counterexample

**Result:** The committed file proves the counterexample. Over any field, `H` vanishes at every projective common zero but is outside `(F,G)`. When `(2 : K) ≠ 0`, there are three distinct points with local lengths `2, 1, 1`, in the stated order. No defects found. Below, `CE` means `checks/Counterexample.lean`; line numbers refer to commit `6c87bd4`.

## 1. Loophole scan — sound

Ran the following against the committed blob, comments included:

```sh
git grep -nE 'sorry|admit|axiom |native_decide|set_option|unsafe|implemented_by|@\[implemented_by|extern|opaque|#eval|macro|elab' HEAD -- checks/Counterexample.lean
```

No output (exit 1, no matches); there are no hit lines. Read all 369 lines as well. The sole import is `PaperM` (CE:1); the local notation at CE:198 just abbreviates `MvPolynomial (Fin 3) K`.

## 2. Statements and quantifiers — sound

Read the declarations against `PaperM/Defs.lean`. CE:20–34 uses an arbitrary field, the three specified quadrics in coordinate order `X0,X1,X2`, and `P = [p0,p1,p2]` with representatives `(0,0,1)`, `(1,1,1)`, `(-1,1,1)`.

| Declaration | What its statement actually establishes |
|---|---|
| `H_not_mem` (CE:119–129) | `H ∉ Ideal.span {F,G}` in the polynomial ring, over any field. The map `(X0,X1,X2) ↦ (ε,0,1)` kills both generators, but the `ε` coefficient of the image of `H` is `-1` (CE:106–117). |
| `exactlyMeetIn` (CE:165–169) | The listed points are common zeros and exhaust the projective common zeros, over any field. CE:134–162 proves exhaustion from `y(y-z)=0`: either `x=y=0`, or `y=z ≠ 0` and `x=±y`. |
| `local_lengths` (CE:322–328) | Assuming only `2 ≠ 0` beyond the field structure, both `intMult` and `intersectionMult` take values `2,1,1` at `p0,p1,p2`. |
| `vanishes_but_not_mem` (CE:336–341) | Under `2 ≠ 0`, the listed points are projectively distinct, `F,G,H` evaluate to zero at each, and `H ∉ (F,G)`. Its quantifiers range over the list; this theorem alone does not assert exhaustion. |
| `vanishesOnIntersection_but_not_mem` (CE:345–354) | Over any field, the forms are nonzero homogeneous quadrics, the list is exhaustive, `H` vanishes on the entire intersection, and `H ∉ (F,G)`. No distinctness claim here. |
| `paper_section2_counterexample` (CE:357–366) | Under `2 ≠ 0`, combines projective distinctness, exhaustion, all three `intersectionMult` equalities, universal vanishing, and nonmembership. No geometric premise is assumed. |

`ExactlyMeetIn` is the library predicate, not a CE replacement. `Defs.lean:113–114` requires **both** that every listed vector is a common zero and that every common zero is projectively equal to a listed one. `IsCommonZero` means a nonzero vector with both evaluations zero; `SameProjPoint` means equality up to a **nonzero** scalar (`Defs.lean:29–34`). Thus the predicate gives set equality in `ℙ²(K)`, but does **not** count distinct points. In characteristic two, `p1 = p2`; CE:72–91 separately proves `DistinctProjPoints` under the necessary hypothesis (definition at `Defs.lean:103–104`).

`VanishesOnIntersection` literally quantifies over **every** `v : Fin 3 → K` satisfying `IsCommonZero`, not just `P i` (`Defs.lean:92–93`). CE:172–178 proves it even for unnormalized representatives, using `H(c • P i) = c² H(P i)`. This is set-theoretic vanishing, exactly the condition the counterexample tests.

## 3. Local lengths — sound

Traced the definitions and proof. `PaperM/Mult.lean:39–69,289–305` chooses a nonzero coordinate, dehomogenizes there, localizes the affine polynomial ring at the kernel of evaluation at the chart point, and takes `Module.length K` of its quotient by the two images. The chart-independence theorem applies to the homogeneous forms here. The second notion is the local-ring module length in `PaperM/Defs.lean:69–70`; CE:311–318 transfers the values via the proved homogeneous bridge (`PaperM/DefsBridge.lean:463–468`).

`intMult_congr` (CE:200–209) requires **equality of generated ideals**, not equality of zero sets. Both sides use the same point, chart and `locMap`. By `Ideal.map_span` and `Set.image_pair`, each ideal defining the local quotient is the image of its respective global ideal under this same map. Rewriting by the hypothesis gives the identical quotient and length. No homogeneity premise is needed for that fixed-map argument. `intMult_comm` (CE:211–213) only swaps the generating pair.

* **`I_p0` (CE:243–265):** Additivity splits `G = y(y-z)`; the `y-z` term contributes zero because it misses `p0`. Since `F = -x² + zy`, `(F,y) = (x²,y)` as ideals. Additivity splits `x*x`; CE:258–264 proves the coefficient vectors for `x,y` independent and checks both lines pass through `p0`. Thus `intMult_linForm` gives one for each copy and CE:265 computes `1+1=2`. The invoked library results are proved at `Mult.lean:626–632,819–821`.
* **`I_p1`, `I_p2` (CE:267–309):** The `y` factor misses both points. Modulo `y-z`, `F = (y-x)(y+x)`. At `p1`, `y+x=2` is nonzero and the independent lines `y-x,y-z` meet there. At `p2`, `y-x=2` is nonzero and the independent lines `y+x,y-z` meet there. Each sum has just one contribution of one. CE:328 collects the proved values; none is an input hypothesis.

**Independent calculation:** All points lie in `z=1`, where `(F,G)=(y-x², y(y-1))`. Eliminating `y` gives `K[x]/(x²(x-1)(x+1))` before localization. At `x=0`, both `x-1` and `x+1` are units, leaving a local quotient with basis `1,x`: length two in every characteristic. At `x=1` or `-1` with `2 ≠ 0`, `x²` and the opposite linear factor are units, leaving the residue field `K`: length one each. This also explains precisely why the last two claims need the characteristic restriction.

## 4. Committed-tree build and gate — sound

`git log --oneline -1` returned `6c87bd4 Layer 8.5: formalise the Section 2 counterexample; add the layer-8 fresh-clone receipt to evidence`. Used `git clone --no-local` from the supplied repository into `/tmp/opencode/cev-6c87bd4-verify`, with the same HEAD (`6c87bd4a05cbd305a44c8761a7ed365533c34898`). Linked only the warm `.lake/packages` dependency directory; the clone had no prebuilt Paper M modules. All builds, generated gate files, and subsequent experiments ran in this clone. Exported `PATH="$HOME/.elan/bin:$PATH"`; `lean --version` reported `4.33.1`.

| Command, in execution order | Exit | Observation |
|---|---:|---|
| `lake build` | 0 | Rebuilt Paper M modules and root; `Build completed successfully (8718 jobs).` |
| `lake env lean checks/Counterexample.lean` | 0 | No diagnostics. |
| `lake env lean checks/w_easy.lean` | 0 | Linter warning at `11:2`: try `simp at h0` instead of `simpa using h0`. |
| `lake env lean checks/Satisfiability.lean` | 0 | No diagnostics. |
| `lake env lean checks/SatisfiabilityB.lean` | 0 | No diagnostics. |
| `bash gate.sh` | 0 | `PASS (65 declarations, standard axioms only)` |

## 5. Counterexample axioms — sound

The gate covers the library; the CE declarations were checked separately. Copied CE to `checks/VerifyAxioms.lean` in the clone, appended one `#print axioms` per requested declaration, ran `lake env lean checks/VerifyAxioms.lean` (exit 0), and deleted the temporary file. Output:

```text
'PaperM.CE.vanishes_but_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.vanishesOnIntersection_but_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.paper_section2_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.H_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.local_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaperM.CE.exactlyMeetIn' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Hostile edit — sound (false claim rejected)

Changed only CE:360 in the scratch clone: `intersectionMult F G p0 = 2` → `intersectionMult F G p0 = 3` in `paper_section2_counterexample`. Confirmed the one-line diff and reran `lake env lean checks/Counterexample.lean`. Exit **1**, with the error at the unchanged proof, CE:365:33:

```text
checks/Counterexample.lean:365:33: error: Application type mismatch: The argument
  intersectionMult_p0
has type
  intersectionMult F G p0 = 2
but is expected to have type
  intersectionMult F G p0 = 3
in the application
  And.intro intersectionMult_p0
```

VERDICT: SOUND
DONE
