# Layer 8 — fresh-clone recompilation of the three witness programs

Date: 2026-11-27 (after the Opus 5.5 review of v0.3.2, finding F1/F5: the two named files cover 21 of
the 29 declarations, the other 8 sit in `checks/w_easy.lean`, and nothing had been compiled against the
commit itself).

## What was done

Fresh clone of the pinned commit from the bundle, on jack:

```
git clone /tmp/paperM_jack.bundle ~/l8_fresh
git checkout 9ad60d42cbf8d6818ddb1a5cc787fab4328ef958
lake exe cache get          # Completed successfully in 5434 ms (8689 cached files)
lake build                  # Build completed successfully (8718 jobs)
lake env lean checks/w_easy.lean          # exit 0
lake env lean checks/Satisfiability.lean  # exit 0
lake env lean checks/SatisfiabilityB.lean # exit 0
```

The three check programs were copied into the clone's `checks/` after checkout; the pinned library was
not edited. `git status --porcelain` after the runs shows only the three untracked check files (and the
driver script).

## Hashes of the programs compiled

| file | lines | sha256 |
|---|---|---|
| `checks/w_easy.lean` | 80 | `d3436ff3ab69a828c46c8eddbfa4d00107f5c9dcf5dfceff1135f9928e92922a` |
| `checks/Satisfiability.lean` | 265 | `b928e510ee7caaa87544fdf8d446224e3552127b1b79dcc3c41bff3de13fa771` |
| `checks/SatisfiabilityB.lean` | 130 | `c0deb28a704c5dc38d95628132d4ccc23da83d1b784b102b8c4e4e7760f74dd4` |

## Coverage

- `w_easy.lean`: 8 declarations — `intMult_chart_independent`, `intMult_mul_left`,
  `multP_mul_multP_le_intMult`, `bezout_number`, `cone_additivity`, `bezout_plane`,
  `bezout_plane_distinct`, `local_piece_eq_intMult`. Four of the eight are instantiated over ℚ.
- `Satisfiability.lean`: 21 declarations, `afbg` … `cayleyBacharach_cubic_full`.
- `SatisfiabilityB.lean`: 4 declarations, all already in `Satisfiability.lean`, re-derived by a shorter
  route; compiled separately as well.
- Union: 29 = the `#print axioms` list of `checks/AxiomsAll.lean`. This is the headline list, not every
  hypothesis-bearing lemma the paper cites.

Only output: one style warning in `w_easy.lean` (`simpa using` → `simp at`), no `sorry`, `admit` or
`native_decide` tokens in any of the three files.

## Limits recorded

- The 29 are the `AxiomsAll` headline declarations; several hypothesis-bearing lemmas the paper cites
  (for example `graded_finrank_boundary`, `intMult_linForm`, `exists_homog_cofactors`,
  `cayleyBacharach_cubic_hind`, `imposesIndependentConditions_of_distinct`, `multAt_le_intMult`) are
  used inside witnesses or are not witnessed as targets.
- Where a hypothesis is itself a library theorem, the witness is only as strong as that theorem:
  transversality via `meetInDistinct_spec`, multiplicity one via `intersectionMult_eq_one_iff_intMult_eq_one`
  with `multAt_pos_iff`, and the general-position independence via
  `imposesIndependentConditions_of_distinct` (A) or `imposesIndependentConditions_off_one` (B).
- Every Cayley–Bacharach witness uses `E = F` (or `F + G`), so the off-`P j` vanishing hypothesis is
  discharged by vanishing everywhere. This shows the hypothesis set is inhabited; it does not exercise
  a witness that is nonzero only off `P j`.
