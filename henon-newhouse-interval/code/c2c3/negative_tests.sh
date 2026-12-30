#!/bin/bash
# Negative tests for (C2) and (C3): each run must leave undecided cases or faults.
# usage: ./negative_tests.sh working_folder     (after run.sh, which starts it)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
rust c2 blocks
# one cell out of three, at most 2000 bands for each cell
b() { local n=$1; shift; STEP=3 refused "$n.txt" "$BIN/blocks" "$TABLE" "$1" "$THREADS" 2000 "${@:2}"; }
b arrival_growth 1 garr=2.48         # growth at the arrivals: 2.48 instead of 2.46
b steps 1 nmax=20                    # at most 20 steps instead of 36
b thresholds 1 thr=2e-5 stop=2e-5    # the statement for |D|>=2e-5 instead of 2.54e-4
b arrival_growth_2 2 garr=2.3        # mode 2: 2.3 instead of 2.2
b exit_growth 1 gfin5=40             # growth at the exit: 40 instead of 5
b domination 1 dfin=1.5              # largest vector / last vector: 1.5 instead of 8.7
b derivative_arrival a aarr=70       # |A|<=70 at the arrivals instead of 80
b derivative_next a afin=30          # |A|<=30 at the next arrival in Z instead of 60
b past 1 past=8                      # 8 preimages instead of 12
b derivative_D d thr=0.1             # bounds for dD/dx up to |D|=.1 instead of 1e-3
# a wrong constant in the map: the derivative -2.8 x is replaced by -2.9 x
M=$WORK/wrong_constant
mkdir -p "$M"
sed 's/q(14, 5)/q(145, 50)/' "$HERE/interval.rs" > "$M/interval.rs"
if cmp -s "$HERE/interval.rs" "$M/interval.rs"; then echo "FAILED: the constant was not found in interval.rs" >&2; exit 1; fi
cp "$HERE/blocks.rs" "$M/"
"$RUSTC" -O --edition 2021 -o "$BIN/blocks_wrong" "$M/blocks.rs"
STEP=3 refused wrong_constant.txt "$BIN/blocks_wrong" "$TABLE" 1 "$THREADS" 500
# a zone Z that is too small: the cones do not exist
refused zone.txt "$BIN/c2" 12 0.055,0.042,0.042 0.00302 60 "$M/table.bin"
