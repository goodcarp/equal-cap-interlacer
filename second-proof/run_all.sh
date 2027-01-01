#!/bin/bash
# Runs Programs I to V one after the other. Writes run_*.log (normal run)
# and compares the output of a second run under "python3 -O" with it.
cd "$(dirname "$0")" || exit 1
for p in I II III IV V; do
  nice -n 10 python3 -B program_$p.py > run_$p.log 2>&1
  code=$?
  nice -n 10 python3 -B -O program_$p.py > run_$p.tmp 2>&1
  codeO=$?
  if cmp -s run_$p.log run_$p.tmp; then same="same output"; else same="OUTPUT DIFFERS"; fi
  rm -f run_$p.tmp
  echo "exit $code; under -O: exit $codeO, $same" >> run_$p.log
  echo "program_$p: $(tail -n 1 run_$p.log)"
done
