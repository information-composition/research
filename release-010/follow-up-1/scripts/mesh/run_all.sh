#!/bin/bash
# Re-run every mesh test.  Usage: scripts/mesh/run_all.sh [OUTDIR]   (default: ./mesh-out)
# Uses the python3 on PATH; it needs the packages in requirements.txt.
# About 1-1.5 h on one core.  The four run_d2.py parts are independent and can run in parallel.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:-mesh-out}"
mkdir -p "$OUT"
rm -f "$OUT"/control.log "$OUT"/d2_*.log "$OUT"/sabotage.log
python3 -I -B "$HERE/run_sabotage.py" "$OUT"                      # sabotage control (~2 min)
python3 -I -B "$HERE/run_control.py" "$OUT"                       # PR #3 positive control (~6-10 min)
for p in L S1 S2 S3; do python3 -I -B "$HERE/run_d2.py" "$OUT" $p; done   # D2 tests
python3 -I -B "$HERE/summarize.py" "$OUT"                         # prints the D2 tables
