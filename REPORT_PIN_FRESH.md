# Paper M Pin and Fresh-Clone Report

## Initial Size Inspection

Command: `du -sh .lake checks tests PaperM *.log 2>/dev/null`

```text
363M .lake
1016K checks
16K tests
352K PaperM
192K run_defsbridge.log
228K run_layers_jack.log
36K run_m3b.log
216K run_m3c.log
56K run_m3.log
32K run_m4b.log
188K run_m4.log
172K run_m4r_jack.log
124K run_multbridge.log
4.0K run_pin_fresh.log
```

## Ignore Decisions

The required `.gitignore` entries were installed exactly. `.lake/` is 363 MB and is excluded as required. No other eligible single file or directory larger than 50 MB was found, so no additional exclusion was added. In particular, no `PaperM/*.lean`, `checks/*.lean`, `gate.sh`, `tests/`, or `REPORT_*.md` item was considered eligible for an extra exclusion.

## Pinned Tree

- Commit: pending
- Tracked files: pending
- Module count: pending
- Total Lean line count: pending

## Fresh Clone Verification

- Build wall-clock time: pending
- Gate: pending
- Tamper test: pending
- Axioms check: pending
- `FRESH_SHA256.txt` line count: pending
- Clean status after build and verification: pending

## Deviations

None at report initialization.
