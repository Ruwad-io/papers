#!/bin/bash
# The same as run_all.sh on a part of the boxes, in a few minutes. (C1), (C2), (C3), (C4), (C12) and the inequalities of the
# article are verified completely; for (C5) to (C11) only a sample of the bands is computed, so these facts are not proved.
#
# usage:  ./run_quick.sh [working_folder]      default: a new folder henon-quick-DATE in the current folder
set -eu
START=$(date +%s)
set -- "${1:-$PWD/henon-quick-$(date +%Y%m%d-%H%M%S)}"
. "$(dirname "$0")/common.sh"
if [ -n "$(ls "$OUT"/*/*.txt 2>/dev/null)" ]; then echo "$OUT already contains outputs: give a new folder" >&2; exit 2; fi
echo "working folder: $WORK"
for d in c1 c2c3 c4c6 c5 c7 c8 c9c11 c12; do mkdir -p "$OUT/$d"; done
rust c2c3/c2 c2c3/blocks c2c3/norms c4c6/c4 c4c6/c6 c4c6/return_time c4c6/margins c5/c5 c5/gap c7/c7 c8/c8 c9c11/c9 c9c11/c9_virtual \
  c9c11/c10 c9c11/c11

echo "== (C1), (C2), (C3), (C4), (C12), complete"
together run c1/thickness.txt "$PYTHON" "$HERE/c1/thickness.py"
together run c1/c1.txt "$PYTHON" "$HERE/c1/c1.py"
run c2c3/c2.txt "$BIN/c2" 12 0.055,0.0434,0.055 0.00302 60 "$TABLE"
together run c12/c12.txt "$PYTHON" "$HERE/c12/c12.py" "$TABLE"
together run c12/speed.txt "$PYTHON" "$HERE/c12/speed.py"
together run c2c3/norms.txt "$BIN/norms" 8 96 57 "$THREADS"
together run c2c3/margin_q.txt "$PYTHON" "$HERE/c2c3/margin_q.py"
finish
for m in 1 2 a; do
  run c2c3/blocks_$m.txt "$BIN/blocks" "$TABLE" $m "$THREADS" 3000000
  run c2c3/blocks_${m}_past12.txt "$BIN/blocks" "$TABLE" $m "$THREADS" 3000000 past=12
done
run c2c3/blocks_b.txt "$BIN/blocks" "$TABLE" b "$THREADS" 3000000 aarr=96
run c2c3/blocks_b_past12.txt "$BIN/blocks" "$TABLE" b "$THREADS" 3000000 aarr=96 past=12
run c2c3/blocks_v.txt "$BIN/blocks" "$TABLE" v "$THREADS" 3000000
run c2c3/blocks_d_0.113.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.113 fixed=1
run c2c3/blocks_d_0.25.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.25 fixed=1 pl=0.1
run c2c3/blocks_d_0.25_past12.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.25 fixed=1 pl=0.1 past=12
run c2c3/blocks_d_0.113_past12.txt "$BIN/blocks" "$TABLE" d "$THREADS" 200000 k0=0.113 fixed=1 past=12
run c4c6/return_time.txt "$BIN/return_time" "$TABLE" 7
LIST=$LIST.tmp run c4c6/c4.txt "$BIN/c4" "$TABLE" 3e-17 "$THREADS"
sort "$LIST.tmp" > "$LIST"; rm "$LIST.tmp"
run c4c6/c4_long.txt "$BIN/c4" "$TABLE" 3e-17 "$THREADS" l=5.2e-4 kc=1 k2=1
run c4c6/c4_3.6e-4.txt "$BIN/c4" "$TABLE" 3e-17 "$THREADS" l=3.6e-4
run c4c6/margins_near.txt "$BIN/margins" near "$TABLE" "$THREADS" 1e-3 .275 .455 .118 .24 8 8

echo "== (C5) to (C11), one band out of STEP"
STEP=40 run c4c6/c6_A.txt "$BIN/c6" "$TABLE" 1e-12 "$THREADS" 2e-7 3.01e-4
STEP=40 run c4c6/c6_B.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 1e-9 2e-7
STEP=400 run c4c6/c6_C0.txt "$BIN/c6" "$TABLE" 1e-16 "$THREADS" 1e-11 1e-9
STEP=100 run c4c6/c6_larger_error.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 2e-8 3.01e-4 k2err=2.0e-4
run c4c6/c6_larger_error_far.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 3.0e-4 3.6e-4 k2err=2.0e-4
STEP=60 WIDTHS=$WIDTHS_FILE run c5/c5_0.txt "$BIN/c5" "$TABLE" 3e-17 "$THREADS" "$LIST" "$PAIRS"
run c5/gap.txt "$BIN/gap" "$TABLE" "$PAIRS"
run c5/gap_half_hole.txt "$BIN/gap" "$TABLE" "$PAIRS" s22=2e-8 s31=1e-11 slope=3.0e-15
STEP=60 WIDTHS=$WIDTHS_FILE run c5/young_0.txt "$BIN/c5" "$TABLE" 3e-17 "$THREADS" "$LIST" "$WORK/young.txt" young=9.5e-4
run c5/gap_young.txt "$BIN/gap" "$TABLE" "$WORK/young.txt" s22=1e-11 s31=1e-11 end=2e-8 k3=1 slope=6.0e-12 \
  join=1.05e-4
run c5/gap_young_half_hole.txt "$BIN/gap" "$TABLE" "$WORK/young.txt" s22=2e-8 s31=1e-11
STEP=200 run c5/young_bound_0.txt "$BIN/c7" "$TABLE" 3e-17 "$THREADS" "$LIST" "$WIDTHS_FILE" d0=8.5e-4 dt=9.4e-4 last=37
STEP=400 run c7/c7_0.txt "$BIN/c7" "$TABLE" 3e-17 "$THREADS" "$LIST" "$WIDTHS_FILE"
run c8/families.txt "$BIN/c8" "$TABLE" 3e-17 "$THREADS" "$WORK/families.txt" sb=0
FAM=$WORK/families.txt LIST=$LIST STEP=100 run c8/c8_c.txt "$BIN/c8" "$TABLE" 1e-15 "$THREADS" "$WORK/edges.txt" \
  src=1 sa=1e-6 sb=1e-5 gm=5e4 zu=6 lm=0.05 rs=1.0001 cr=1.04
STEP=300 run c9c11/c9_0.txt "$BIN/c9" "$TABLE" 3e-17 "$THREADS"
WIDTHS=$WIDTHS_FILE STEP=300 run c9c11/c10_0.txt "$BIN/c10" "$TABLE" 3e-17 "$THREADS" 450
STEP=20 run c9c11/c11.txt "$BIN/c11" "$TABLE" 1e-12 "$THREADS"

echo "== two negative tests"
STEP=3 refused quick_blocks.txt "$BIN/blocks" "$TABLE" 1 "$THREADS" 2000 garr=2.48
STEP=20 refused quick_c11.txt "$BIN/c11" "$TABLE" 1e-12 "$THREADS" 45

echo "== inequalities of the article"
run budget.txt "$PYTHON" "$HERE/budget.py"
run budget_article.txt "$PYTHON" "$HERE/budget.py" paper
run open_interval.txt "$PYTHON" "$HERE/open_interval.py"

echo "== comparison"
status=0
"$PYTHON" "$HERE/compare.py" "$OUT" "$HERE/reference/quick" | tee "$WORK/report.txt" || true
status=${PIPESTATUS[0]}
echo "total time $(($(date +%s) - START)) s; report in $WORK/report.txt"
exit "$status"
