#!/bin/bash
cd /home/jackagent/paperM_jack
exec /home/jackagent/.npm-global/bin/opencode run -m genspark-llm-proxy/claude-opus-5-5 --title "PaperM layers 1-9 jack" "You are running ON jack. Work directly in /home/jackagent/paperM_jack; do not ssh anywhere. Read BRIEF_LAYERS_JACK.md and checks/AxiomsAll.lean first, then carry the job out end to end: write gate.sh, tests/tamper.sh, run the house harness if it exists, and REPORT_LAYERS_1_9.md. Never edit a proof file under PaperM/; new files only. Update STATUS.md after each deliverable."
