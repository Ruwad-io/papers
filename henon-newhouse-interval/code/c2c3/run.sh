#!/bin/bash
# Facts (C2) and (C3), except (C2)(5), second part (../c4c6/return_time.rs).
# usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
rust c2 norms blocks
run c2.txt "$BIN/c2" 12 0.055,0.0434,0.055 0.00302 60 "$TABLE"
run norms.txt "$BIN/norms" 8 96 57 "$THREADS"
run margin_q.txt "$PYTHON" "$HERE/margin_q.py"
B=3000000
run blocks_1.txt "$BIN/blocks" "$TABLE" 1 "$THREADS" $B
run blocks_2.txt "$BIN/blocks" "$TABLE" 2 "$THREADS" $B
run blocks_a.txt "$BIN/blocks" "$TABLE" a "$THREADS" $B
run blocks_b.txt "$BIN/blocks" "$TABLE" b "$THREADS" $B aarr=96
run blocks_v.txt "$BIN/blocks" "$TABLE" v "$THREADS" $B
run blocks_d_0.113.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.113 fixed=1
run blocks_d_0.25.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.25 fixed=1 pl=0.1
# the same with 12 preimages instead of 40: only condition (H) for k<=12 is used for the slope of the leaf, and only the
# fact that the point and its first 12 preimages are in the cells
run blocks_1_past12.txt "$BIN/blocks" "$TABLE" 1 "$THREADS" $B past=12
run blocks_2_past12.txt "$BIN/blocks" "$TABLE" 2 "$THREADS" $B past=12
run blocks_a_past12.txt "$BIN/blocks" "$TABLE" a "$THREADS" $B past=12
run blocks_b_past12.txt "$BIN/blocks" "$TABLE" b "$THREADS" $B aarr=96 past=12
run blocks_d_0.113_past12.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.113 fixed=1 past=12
run blocks_d_0.25_past12.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.25 fixed=1 pl=0.1 past=12
# a second program for (C2), and the recurrences of blocks.rs with 80 digits
run tests/table.txt "$PYTHON" "$HERE/check_table.py" "$TABLE"
refused table.txt "$PYTHON" "$HERE/check_table.py" "$TABLE" narrow
run tests/formulas.txt "$PYTHON" "$HERE/check_formulas.py"
# long orbits in double precision, without intervals
"$CXX" -O3 -std=c++17 -o "$BIN/check_orbits" "$HERE/check_orbits.cpp"
for g in 1 2 3; do together run tests/orbits_$g.txt "$BIN/check_orbits" "$TABLE" $g 8; done
finish
bash "$HERE/negative_tests.sh" "$WORK"
