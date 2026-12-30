#!/bin/bash
# Facts (C9), (C10), (C11).     usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
need "$LIST" c4c6
rust fold_list c9 c9_virtual c10 c11
run fold_list.txt "$BIN/fold_list" "$TABLE" 3e-17 "$THREADS" "$WORK/folds.txt"
run c11.txt "$BIN/c11" "$TABLE" 1e-12 "$THREADS"
# (C9)(1),(2). The runs with bands of half-thickness 3e-17 leave 20 undecided cells, all on one line and at step 52; the
# last run repeats this line with thinner bands and leaves none.
for d in 0 1 2 3; do STEP=4 OFFSET=$d run c9_$d.txt "$BIN/c9" "$TABLE" 3e-17 "$THREADS"; done
BAND=-0.0689115342216395 run c9_one_line.txt "$BIN/c9" "$TABLE" 3e-18 "$THREADS"
# (C9)(3)
run c9_virtual.txt "$BIN/c9_virtual" "$TABLE" 3e-17 "$THREADS" virt=1.065e-7 s0=1.19e-6 zmin=4e-3
# (C10). With H'=1.065e-7 for all folds that are met, one line fails. The last runs repeat it with a smaller H' at the step
# 64, where it meets the fold x'=0.0191540975 of half-width 3.98e-8.
for d in 0 1 2 3; do
  WIDTHS=$WIDTHS_FILE STEP=4 OFFSET=$d run c10_$d.txt "$BIN/c10" "$TABLE" 3e-17 "$THREADS" 450
done
R=-0.0071740165776829415
BAND=$R run c10_one_line.txt "$BIN/c10" "$TABLE" 3e-17 "$THREADS" 450 jr=64 hr=4.2e-8
BAND=$R run c10_one_line_largest.txt "$BIN/c10" "$TABLE" 3e-17 "$THREADS" 450 jr=64 hr=6.4e-8
# negative tests: 45 steps instead of 65; arcs at distance 5e-3 from the folds; .0005 instead of .012 in eta; 5000 half-widths
# instead of 500 in the forbidden zones; z >= .05 instead of .004 for the extended lines
STEP=20 refused c11_steps.txt "$BIN/c11" "$TABLE" 1e-12 "$THREADS" 45
STEP=20 refused c11_distance.txt "$BIN/c11" "$TABLE" 1e-12 "$THREADS" 65 5e-3
STEP=400 refused c9_eta.txt "$BIN/c9" "$TABLE" 3e-17 "$THREADS" eta=5e-4
STEP=200 refused c10_zones.txt "$BIN/c10" "$TABLE" 3e-17 "$THREADS" 450 n=5000
refused c9_virtual.txt "$BIN/c9_virtual" "$TABLE" 3e-17 "$THREADS" virt=1.065e-7 s0=1.19e-6 zmin=5e-2
# points of true leaves with 60 digits, without intervals
run tests/orbits.txt "$PYTHON" "$HERE/check_c10.py" "$LIST" 8
