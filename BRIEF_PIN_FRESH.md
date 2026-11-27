# Job A — pin the Paper M tree and prove a clean clone builds and gates

You are running ON jack in `/home/jackagent/paperM_jack` (Lean 4.33.1 + Mathlib, `~/.elan/bin/lake`,
opencode at `~/.npm-global/bin/opencode`). Do not touch the other directories on this machine.

Goal: turn this working tree into an exact pinned repository, and prove that a clean clone of that
commit builds and passes the gate. This is the receipt the paper and the GitHub release will cite.

Steps, in this order. Write files as you go; do not wait until the end.

1. Inspect sizes first: `du -sh .lake checks tests PaperM *.log 2>/dev/null`.
2. Create `.gitignore` containing exactly: `.lake/`, `*.prebak`, `*.bak`, `run_*.log`, `checks/evidence/harness_*/`
   — plus any single file or directory you find larger than 50 MB that is not `PaperM/*.lean`,
   `checks/*.lean`, `gate.sh`, `tests/`, or a `REPORT_*.md` (list what you excluded and why).
3. `git init -q` (if not already a repo); `git add -A`; commit with
   `git -c user.name=jackagent -c user.email=jackagent@localhost commit -q -m "Paper M: Bezout with multiplicities, Max Noether AF+BG, Cayley-Bacharach"`.
   Record `git rev-parse HEAD` and `git ls-files | wc -l`.
4. `git bundle create /tmp/paperM_jack.bundle HEAD` — john will clone exactly this commit from it.
5. Fresh clone: `rm -rf /tmp/paperM_fresh && git clone -q /home/jackagent/paperM_jack /tmp/paperM_fresh`.
   In the clone run `~/.elan/bin/lake exe cache get` (Mathlib cache is in `~/.cache/mathlib`), then
   `~/.elan/bin/lake build`. Record wall-clock time. If `cache get` fails, record the verbatim error and
   continue with `lake build` anyway.
6. In the clone: `bash gate.sh`, `bash tests/tamper.sh`, and
   `~/.elan/bin/lake env lean checks/AxiomsAll.lean`; capture the exact last lines of each.
7. `sha256sum` every file listed by `git ls-files` into `FRESH_SHA256.txt` inside the clone; count lines.
   Verify `git status --porcelain` is empty after the build (it must be — build output is ignored).
8. Write `REPORT_PIN_FRESH.md` at the clone root, then copy it to `/home/jackagent/paperM_jack/REPORT_PIN_FRESH.md`.
   It must contain: commit hash, `git ls-files | wc -l`, module count and total Lean line count, build time,
   the gate line (`PASS (<n> declarations, ...)` or `FAIL: ...`), tamper result, axioms result, the
   `FRESH_SHA256.txt` line count, and every step that deviated from this brief with the verbatim error.
9. Write `/home/jackagent/paperM_jack/STATUS_PINFRESH.md`: `DONE` or `PARTIAL`/`FAILED`, plus the gate line.

Rules: never edit a `.lean` file; never delete evidence; no force-push, no network repositories. Start
`STATUS_PINFRESH.md` and the first half of `REPORT_PIN_FRESH.md` within the first 10 minutes, then append.
Time-box 100 minutes. End your final message with `DONE` or `FAILED: <reason>`.
