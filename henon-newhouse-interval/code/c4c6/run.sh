#!/bin/bash
# Facts (C4) and (C6), the past of a leaf at the arrivals of (C3), the least time between two passages (C2)(5), and the
# induction on the blocks.     usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
rust c4 c6 c3_past return_time margins
run c3_past_1.txt "$BIN/c3_past" "$TABLE" 1 "$THREADS"
run c3_past_2.txt "$BIN/c3_past" "$TABLE" 2 "$THREADS"
run return_time.txt "$BIN/return_time" "$TABLE" 7
LIST=$LIST.tmp run c4.txt "$BIN/c4" "$TABLE" 3e-17 "$THREADS"
sort "$LIST.tmp" > "$LIST"; rm "$LIST.tmp"       # the threads write the bands in any order
run c4_long.txt "$BIN/c4" "$TABLE" 3e-17 "$THREADS" l=5.2e-4 kc=1 k2=1      # curvature up to 5.2e-4 from the fold
run c4_3.6e-4.txt "$BIN/c4" "$TABLE" 3e-17 "$THREADS" l=3.6e-4     # the bounds of (C4)(2) up to 3.6e-4 from the fold
run margins_near.txt "$BIN/margins" near "$TABLE" "$THREADS" 1e-3 .275 .455 .118 .24 8 8
run margins_short.txt "$BIN/margins" short "$TABLE" "$THREADS" 3e-17 2e-8 40
run c6_A.txt "$BIN/c6" "$TABLE" 1e-12 "$THREADS" 2e-7 3.01e-4
run c6_B.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 1e-9 2e-7
for d in 0 1 2; do STEP=3 OFFSET=$d run c6_C$d.txt "$BIN/c6" "$TABLE" 1e-16 "$THREADS" 1e-11 1e-9; done
run c6_virtual.txt "$BIN/c6" "$TABLE" 3e-17 "$THREADS" 1e-11 3.01e-4 virt=1.065e-7
# (C6)(8), model curves: error 2e-4 instead of 6.5e-5 in the second derivative, d from 2e-8 to 3.6e-4 (extended lines: ../c5/run.sh)
run c6_larger_error.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 2e-8 3.01e-4 k2err=2.0e-4
run c6_larger_error_far.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 3.0e-4 3.6e-4 k2err=2.0e-4
run induction.txt "$PYTHON" "$HERE/induction.py" "$OUT" "$OUT/../c2c3"

# negative tests: one hypothesis is made weaker or one bound stronger
c6B() { local n=$1; shift; refused "$n.txt" "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 1e-9 2e-7 "$@"; }
c6A() { local n=$1; shift; refused "$n.txt" "$BIN/c6" "$TABLE" 1e-12 "$THREADS" 2e-7 3.01e-4 "$@"; }
c6B c6_transit trans=20                 # transit only at the steps <=20 instead of 31
c6B c6_stop_ratio dst=100               # vector at a stop >= 1/100 instead of 1/5900
c6B c6_first_stop d22=100               # largest vector / vector at a stop <= 100 instead of 8200
c6B c6_stop_zone stop=1e-4              # stops only at |D|<1e-4
c6B c6_derivative der=30 rest=1e-5      # derivative and old part of the curvature
c6A c6_exit_growth gfin=6               # growth at the exit >= 6 instead of 1.3
c6A c6_parabola za=0.005                # |zA-1|<=.005 instead of .3
STEP=10 refused c6_steps.txt "$BIN/c6" "$TABLE" 1e-16 "$THREADS" 1e-11 1e-9 nmax=80     # 80 steps instead of 94
STEP=100 refused c6_larger_error.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 2e-8 3.01e-4 k2err=3   # error 3 instead of 2e-4
c4n() { local n=$1; shift; refused "$n.txt" "$BIN/c4" "$TABLE" 3e-17 "$THREADS" "$@"; }
c4n c4_shape k2=4e-5
c4n c4_slope k1=0.2
c4n c4_recent reg=1e-4
c4n c4_past rr=30
refused margins_near.txt "$BIN/margins" near "$TABLE" "$THREADS" 1e-3 .2874 .455 .118 .24 8 8
refused return_time.txt "$BIN/return_time" "$TABLE" 8
# the same kind of run with stronger bounds that are still true: they show the margin
run tests/stronger_derivative.txt "$BIN/c6" "$TABLE" 1e-14 "$THREADS" 1e-9 2e-7 der=30
run tests/stronger_exit_growth.txt "$BIN/c6" "$TABLE" 1e-12 "$THREADS" 2e-7 3.01e-4 gfin=2

# true curves with 50 digits, without intervals: folds of the list at random, then starts that lead to a stop
for g in 1 2 3; do together run tests/orbits_$g.txt "$PYTHON" "$HERE/check_c4c6.py" "$TABLE" "$LIST" $g 350; done
together run tests/orbits_stops.txt "$PYTHON" "$HERE/check_c4c6.py" "$TABLE" "$HERE/starts_of_stops.txt" 9 1000
finish
