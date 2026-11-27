# STATUS — M4R (reduced case, separators, CB distinct), jack

Last update 2026-11-27 01:11 UTC. **DONE: all targets compile.** Only the standard axioms are used, and there is
no sorry, admit, axiom, native_decide or set_option. Details: REPORT_M4R.md.

Files: PaperM/Reduced.lean (432 lines, new). PaperM.lean imports PaperM.Reduced. Other files are unchanged.
Check: `cd ~/paperM_jack && ~/.elan/bin/lake env lean PaperM/Reduced.lean` (exit 0, no output); `~/.elan/bin/lake build` (succeeds).

Route: T4 is derived WITHOUT the socle lemma (D4), using a 3-variable Koszul argument:
M1·Y, M2·Y ∈ (F,G), with M1, M2 non-proportional linear forms and deg Y + 3 ≤ m+n, gives Y ∈ (F,G).
(The syzygy (M2a − M1c)F = (M1d − M2b)G has degree < n, so it vanishes; then M1 | a and M1 | b.)

- [x] T1 `avoiding_line_exists`, `mem_of_homog_mul_mem` (AF+BG route, any form avoiding V(F,G)),
      `commonZero_eq_smul`, `mem_of_linear_mul_mem`, `mk_mem_nonZeroDivisors`, `exists_nonZeroDivisor_line`
- [x] T2 `vanishingIdeal_eq_span`, `finrank_formsThrough_add`, `eval_eq_zero_of_mem_span`
- [x] Koszul `mem_span_of_two_linear_mul_mem` (any field), with helpers `prime_of_isHomogeneous_one`, `eq_zero_of_dvd_of_lt`, `isHomogeneous_mul_cofactor`
- [x] T4 `cayleyBacharach_distinct`, `cayleyBacharach_statement : CayleyBacharach_Statement K`, `mem_span_of_vanishes_off_one`, `exists_two_lines`
- [x] T3 `exists_separator`, `not_isSeparator`, `choose_le_finrank_formsThrough_add`, `imposesIndependentConditions_off_one` (DESIGN §2.2 corollary)
- [x] PaperM.lean import, lake build, REPORT_M4R.md

M4 status (unchanged, all green): see REPORT_M4.md.
