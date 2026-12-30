#!/usr/bin/env bash
# Everything from zero: the tables, the facts, the negative tests and the independent checks.
# About 2 hours of CPU time, on N processes. It needs Rust, a C++ compiler, CAPD 6.1 and Python 3 with gmpy2 and numpy.
#
#   CAPD_PREFIX=/path/to/capd N=8 ./run_all.sh            environment: see common.sh and capd/build.sh
#
# The tables in data/ are only used at the end, for the comparison. If the script is stopped, it can be started again with the
# same WORK: the tables of the cells that are complete are kept.
. "$(dirname "$0")/common.sh"
CAPD_PREFIX=${CAPD_PREFIX:?set CAPD_PREFIX to the CAPD 6.1 install prefix}
echo "working folder: $WORK, processes: $N"
cd "$WORK"
start=$SECONDS
clock() { printf '   %-22s %5d s\n' "$1" $((SECONDS - start)); }

echo "== build"
rust facts
rust orbits
BIN=$WORK/bin CAPD_PREFIX=$CAPD_PREFIX "$CODE/capd/build.sh"
clock "programs"

echo "== tables of the 15360 cells: cells and det, 10 parts each"
mkdir -p cells det lines
# one part: PROGRAM NUMBER; the file gets its final name only when it is complete
part() {
  local o=$1/part_$2.txt
  [ -f "$o" ] && return
  "bin/$1" $(($2 * 1536)) $(($2 * 1536 + 1536)) > "$o.tmp" && mv "$o.tmp" "$o"
}
export -f part
for k in 0 1 2 3 4 5 6 7 8 9; do echo "cells $k"; echo "det $k"; done | xargs -P "$N" -n 2 bash -c 'part "$0" "$1"'
clock "cells, det"

echo "== critical orbits"
RAYON_NUM_THREADS=$N target/release/lines lines 384 7 78 "$CODE/data/starts.txt" > lines.log
clock "lines"

echo "== distance of the leaves"
target/release/thin pairs cells det > pairs.txt
rm -f pairs.part.*
split -l 60 pairs.txt pairs.part.
ls pairs.part.?? | xargs -P "$N" -I{} bash -c 'bin/sep 3.0 < {} > {}.sep'
cat pairs.part.??.sep > sep.txt
clock "sep"

echo "== facts"
facts_programs
echo "== negative tests"
WORK=$WORK "$CODE/negative_tests.sh"
echo "== independent checks"
WORK=$WORK N=$N "$CODE/run_checks.sh"
echo "== comparison with reference/ and data/"
"$PYTHON" -I "$CODE/compare.py" all "$OUT" "$CODE" "$WORK"
echo "FULL RUN PASSED: the facts (F1) to (F11) are verified from zero, and the inequalities of the text hold"
