# STATUS — Paper M layers 1–9 battery (BRIEF_LAYERS_JACK.md), jack

Last update: 2026-11-27 (UTC). Previous M4R status archived in checks/evidence/STATUS_M4R_prev.md.
No file under PaperM/ has been edited (sha256 baseline: checks/evidence/sha256_before.txt).

- [x] D1 `gate.sh` — `bash gate.sh` → `PASS (46 declarations, standard axioms only)`
      (29 brief + 17 extra headline decls; plus a sweep of all 699 PaperM constants). Log: checks/evidence/gate_last.log
- [x] D2 `tests/tamper.sh` — `PASS (6/6 defects rejected)` + 3 deep variants (token stage disabled) also rejected;
      real tree sha256 unchanged. Run 1 exposed a gate bug (v4.33 prints ``declaration uses `sorry` `` with
      backticks; gate matched only quotes) — fixed in gate.sh, run 2 all green. Evidence: checks/evidence/tamper_*
- [x] D3 house harness ran (report ~/leancheck/reports/paperM_jack_20261127_023253.md, archived in
      checks/evidence/harness_20261127_023253/). L4 434/438 (+3 survivors re-checked = killed, 1 equivalent),
      L5 0 contradictory, L6 1 unused (documented `_hs`), L7 0 warnings. L9: new PaperM/Layer9Bridge.lean
      (12 bridge lemmas, standard axioms, NOT imported by PaperM.lean); exact inventory checks/evidence/layer9_raw.tsv.
      Gate re-run after bridge: PASS (46), sweep 716 constants; tamper re-run PASS (6/6).
- [x] D4 `REPORT_LAYERS_1_9.md` — verdict table, commands, sha256 before/after, gate count 46, tamper table,
      layer-4 survivor re-check, layer-9 inventory + bridges, coverage limits.

**ALL FOUR DELIVERABLES DONE.** Open item for the paper (not a battery failure): no bridge between
`intersectionMult`/`multAt` (Defs, used only in `afbg_of_multBound`) and `intMult`/`multP` (Mult); see report §7.
New files: gate.sh, tests/{tamper.sh,run_harness.sh}, checks/{AxiomsGate,AxiomsSweep (generated),Layer9Inventory,
Layer9Axioms}.lean, PaperM/Layer9Bridge.lean (not imported by PaperM.lean), checks/evidence/*, REPORT_LAYERS_1_9.md.
