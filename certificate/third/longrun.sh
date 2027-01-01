#!/bin/sh
# resumable: n already present in run.log are skipped
cd "$(dirname "$0")" || exit 1
exec nice -n 19 python3 -B certificate3.py 3 100 run.log
