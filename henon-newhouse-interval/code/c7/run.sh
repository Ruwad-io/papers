#!/bin/bash
# Fact (C7), and the last sentence of (C5)(3).     usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
need "$LIST" c4c6
rust c7
c7() { "$BIN/c7" "$TABLE" 3e-17 "$THREADS" "$LIST" "$@"; }
# With DBG=1 the program also prints one line for each passage of some kinds; the orbit tests use them.
DETAILS='^passage|^end1|^split|^ZERO|^SHORT|^\(2\) step'
part() { STEP=4 OFFSET=$1 DBG=1 c7 "$WIDTHS_FILE" > "$WORK/c7_$1.txt" && grep -vE "$DETAILS" "$WORK/c7_$1.txt"; }
for d in 0 1 2 3; do run c7_$d.txt part $d; done
grep -hE '^passage|^end1' "$WORK"/c7_[0-3].txt | sort > "$WORK/passages.txt"
# negative tests, on a part of the bands: larger half-widths; one half-width 1.065e-7 for all folds; 5000 instead of 4000
# in (2); 1e-6 instead of 1e-4, and |D|<=4e-4 instead of 5e-4, in (4); |D|<=2e-4 at the tip instead of 3.2e-4 in (6). The
# time for one band is limited to 10 s, so the number of undecided bands varies from run to run.
export TMAX=10
STEP=3 refused larger_widths.txt c7 "$HERE/larger_widths.txt"
echo "9 9 1" > "$WORK/no_widths.txt"
STEP=12 refused one_width.txt c7 "$WORK/no_widths.txt"
STEP=12 refused distance.txt c7 "$WIDTHS_FILE" fac=5000
STEP=4 refused point_near_tip.txt c7 "$WIDTHS_FILE" e4=1e-6
STEP=4 refused D_at_point.txt c7 "$WIDTHS_FILE" dmax=4e-4
STEP=12 refused D_at_tip.txt c7 "$WIDTHS_FILE" dt=2.0e-4
unset TMAX
# true leaves with 90 digits, without intervals: random folds, then the passages with the least margins
k() { local o=$1; shift; together run tests/$o.txt "$PYTHON" "$HERE/check_c7.py" "$LIST" "$WIDTHS_FILE" "$@"; }
for g in 1 2 3 4; do k orbits_$g $g 7; done
for g in 2 3; do k passage4_$g $g 6 "$WORK/passages.txt" passage4; done
for g in 4 5 6; do k end1_$g $g 8 "$WORK/passages.txt" end1; done
finish
