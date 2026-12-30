#!/bin/bash
# Compiles every program, runs all computations and all tests, and compares the results with the folder reference/.
#
# usage:  ./run_all.sh [working_folder]        default: a new folder henon-check-DATE in the current folder
#
# The working folder must be outside this folder. If it contains table.bin, list.txt or pairs.txt from an earlier run, they
# are computed again. Environment: THREADS, PYTHON, RUSTC, CXX (see common.sh). The end of the report is
# "ALL FACTS CERTIFIED", or the list of what is not certified or not equal to the reference (see compare.py).
set -eu
START=$(date +%s)
set -- "${1:-$PWD/henon-check-$(date +%Y%m%d-%H%M%S)}"
. "$(dirname "$0")/common.sh"
if [ -n "$(ls "$OUT"/*/*.txt 2>/dev/null)" ]; then echo "$OUT already contains outputs: give a new folder" >&2; exit 2; fi
rm -f "$TABLE" "$LIST" "$PAIRS"
echo "working folder: $WORK"
"$RUSTC" --version
"$PYTHON" -c 'import sys, flint, mpmath, numpy; print("Python", sys.version.split()[0], " python-flint", flint.__version__,
" mpmath", mpmath.__version__, " numpy", numpy.__version__)'

for d in c2c3 c4c6 c5 c7 c8 c9c11 c1 c12 arcs-test; do bash "$HERE/$d/run.sh" "$WORK"; done

echo "== inequalities of the article"
run budget.txt "$PYTHON" "$HERE/budget.py" outputs="$OUT"
run budget_article.txt "$PYTHON" "$HERE/budget.py" paper outputs="$OUT"
bash "$HERE/budget_negative_tests.sh" "$WORK"
run open_interval.txt "$PYTHON" "$HERE/open_interval.py"

echo "== comparison"
echo "sha256 of the table of cones: $( (sha256sum "$TABLE" 2>/dev/null || shasum -a 256 "$TABLE") | cut -c1-64)"
status=0
"$PYTHON" "$HERE/compare.py" "$OUT" "$HERE/reference" | tee "$WORK/report.txt" || true
status=${PIPESTATUS[0]}
echo "total time $(( ($(date +%s) - START) / 60 )) min; report in $WORK/report.txt"
exit "$status"
