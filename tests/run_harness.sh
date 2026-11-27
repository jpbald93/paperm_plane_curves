#!/bin/bash
# Launch the house harness for this repo fully detached (survives the calling shell).
# Report: ~/leancheck/reports/paperM_jack_<UTC>.{md,log}; archived copy under checks/evidence/ by hand.
cd "$HOME" && setsid nohup bash "$HOME/leancheck/runall.sh" paperM_jack --fast \
  > /tmp/paperM_runall_console.txt 2>&1 < /dev/null &
echo "launched pid $!"
