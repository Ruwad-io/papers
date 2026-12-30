#!/bin/bash
# Fact (C5), and the facts (C6) and (C9)(3) for the extended lines with the final half-widths.
# usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
need "$LIST" c4c6
rust c5 gap c7/c7 c4c6/c6 c9c11/c9_virtual
# 1. the pairs (line, step) at which a tip is just before the point where D vanishes on the prolongation
for d in 0 1 2 3; do
  STEP=4 OFFSET=$d WIDTHS=$WIDTHS_FILE run c5_$d.txt "$BIN/c5" "$TABLE" 3e-17 "$THREADS" "$LIST" "$WORK/pairs_$d.txt"
done
cat "$WORK"/pairs_[0-3].txt > "$PAIRS"
# 2. distance between the leaf and its prolongation; length of the image; points inside the half-hole
run gap.txt "$BIN/gap" "$TABLE" "$PAIRS"
run gap_image.txt "$BIN/gap" "$TABLE" "$PAIRS" img=0.3
run gap_half_hole.txt "$BIN/gap" "$TABLE" "$PAIRS" s22=2e-8 s31=1e-11 slope=3.0e-15
# 3. (C5)(4), young tips. young_?: all tips at a passage with |D|<=9.5e-4 at the steps 22 to 37. young_bound_?: |D| at the
#    tip if the point at distance 2e-8 is at |D|<=8.5e-4. gap_young: slope, length and the graph through v and u, for the
#    points that start between 1e-11 and 2e-8. gap_young_half_hole: second derivative from 2e-8 on
for d in 0 1 2 3; do
  STEP=4 OFFSET=$d WIDTHS=$WIDTHS_FILE run young_$d.txt "$BIN/c5" "$TABLE" 3e-17 "$THREADS" "$LIST" "$WORK/young_$d.txt" \
    young=9.5e-4
  STEP=4 OFFSET=$d run young_bound_$d.txt "$BIN/c7" "$TABLE" 3e-17 "$THREADS" "$LIST" "$WIDTHS_FILE" \
    d0=8.5e-4 dt=9.4e-4 last=37
done
cat "$WORK"/young_[0-3].txt | sort > "$WORK/young.txt"
G="k3=1 slope=6.0e-12 join=1.05e-4"
run gap_young.txt "$BIN/gap" "$TABLE" "$WORK/young.txt" s22=1e-11 s31=1e-11 end=2e-8 $G
run gap_young_half_hole.txt "$BIN/gap" "$TABLE" "$WORK/young.txt" s22=2e-8 s31=1e-11
# 4. (C6) and (C9)(3) for the extended lines, with the least half-width. Their list of virtual folds is made in another way
#    and contains more lines than the list of step 1.
run c6_virtual.txt "$BIN/c6" "$TABLE" 3e-17 "$THREADS" 1e-11 3.01e-4 virt=3.59e-8
run c9_virtual.txt "$BIN/c9_virtual" "$TABLE" 3e-17 "$THREADS" virt=3.59e-8 s0=1.19e-6 zmin=4e-3
# (C6)(8), model curves: the same with the error 2e-4 instead of 6.5e-5 in the second derivative, up to 3.6e-4 for (C6). The article
# does not use c9_larger_error
run c6_larger_error.txt "$BIN/c6" "$TABLE" 3e-17 "$THREADS" 1.1e-6 3.01e-4 virt=3.59e-8 k2err=2.0e-4
run c6_larger_error_far.txt "$BIN/c6" "$TABLE" 3e-17 "$THREADS" 3.0e-4 3.6e-4 virt=3.59e-8 k2err=2.0e-4
run c9_larger_error.txt "$BIN/c9_virtual" "$TABLE" 3e-17 "$THREADS" virt=3.59e-8 s0=1.19e-6 zmin=4e-3 k2err=2.0e-4
# negative tests: start too close to the fold; v too close to the fold
refused gap.txt "$BIN/gap" "$TABLE" "$PAIRS" sm=0.01
refused gap_half_hole.txt "$BIN/gap" "$TABLE" "$PAIRS" s22=1e-9 s31=1e-11 slope=3.0e-15
refused gap_young_start.txt "$BIN/gap" "$TABLE" "$WORK/young.txt" s22=1e-12 s31=1e-12 end=2.0001e-8 slope=6.0e-12
refused gap_young_end.txt "$BIN/gap" "$TABLE" "$WORK/young.txt" s22=1e-11 s31=1e-11 end=1.2e-8 $G
# negative tests of the orbit test: a list from which the steps 31 and 49 are removed; distances multiplied by 1.01
awk '$14!=31&&$14!=49' "$PAIRS" > "$WORK/pairs_removed.txt"
awk '($14==31||$14==49)&&!v[$1]++{print $2,$3,$4,$5,$6,0,0,0,0,0}' "$PAIRS" > "$WORK/bands_removed.txt"
together refused pairs_removed.txt "$PYTHON" "$HERE/check_c5.py" "$WORK/bands_removed.txt" "$WORK/pairs_removed.txt" 11 0 14
awk '{$15*=1.01;$16*=1.01;print}' OFMT=%.17g CONVFMT=%.17g "$PAIRS" > "$WORK/pairs_wrong.txt"
together refused values_changed.txt "$PYTHON" "$HERE/check_c5.py" "$LIST" "$WORK/pairs_wrong.txt" 6 18 0
# true curves with 90 digits, without intervals; neighbours: folds at less than 3e-8 from a fold of the pairs
awk 'NR==FNR{x[int($2*3e7)]=1;next}{k=int($1*3e7);if(k in x||(k-1) in x||(k+1) in x)print}' "$PAIRS" "$LIST" > "$WORK/neighbours.txt"
for g in 1 2 3 4; do together run tests/orbits_$g.txt "$PYTHON" "$HERE/check_c5.py" "$LIST" "$PAIRS" $g 27 9; done
for g in 1 2 3; do
  together run tests/neighbours_$g.txt "$PYTHON" "$HERE/check_c5.py" "$WORK/neighbours.txt" "$PAIRS" 1$g 0 60
done
finish
