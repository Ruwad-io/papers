#!/bin/bash
# Fact (C8).     usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
need "$LIST" c4c6
rust c8
D=$WORK/edges
mkdir -p "$D"
# families of folds, made from the thinnest bands
run families.txt "$BIN/c8" "$TABLE" 3e-17 "$THREADS" "$D/families.txt" sb=0
export FAM=$D/families.txt LIST
G="gm=5e4 zu=6 lm=0.05 rs=1.0001 cr=1.04"
# true lines, by ranges of the distance d; the bands are thinner when d is small
run c8_a.txt "$BIN/c8" "$TABLE" 1e-14 "$THREADS" "$D/a.txt" src=1 sa=1e-4 $G
run c8_b.txt "$BIN/c8" "$TABLE" 1e-14 "$THREADS" "$D/b.txt" src=1 sa=1e-5 sb=1e-4 $G
run c8_c.txt "$BIN/c8" "$TABLE" 1e-15 "$THREADS" "$D/c.txt" src=1 sa=1e-6 sb=1e-5 $G
run c8_d.txt "$BIN/c8" "$TABLE" 1e-16 "$THREADS" "$D/d.txt" src=1 sa=1e-7 sb=1e-6 $G
run c8_e.txt "$BIN/c8" "$TABLE" 1e-16 "$THREADS" "$D/e.txt" src=1 sb=1e-7 $G
# extended lines of (C5)
run c8_v.txt "$BIN/c8" "$TABLE" 3e-17 "$THREADS" "$D/v.txt" src=2 $G
# the numbers Y_k
run chains.txt "$PYTHON" "$HERE/chains.py" "$D"/{a,b,c,d,e,v}.txt widths="$WIDTHS_FILE" kmax=24 show=24 chain=8
# every band of (C4) is in a family; negative test: the family 34 is removed
run covered.txt "$PYTHON" "$HERE/families.py" "$D/families.txt" "$LIST"
awk '!($1=="F" && $2==34)' "$D/families.txt" > "$D/without_34.txt"
refused family_removed.txt "$PYTHON" "$HERE/families.py" "$D/without_34.txt" "$LIST"
# true leaves with 90 digits, without intervals
A=("$D"/{a,b,c,d,e}.txt)
k() { "$PYTHON" "$HERE/check_c8.py" "$LIST" "$WIDTHS_FILE" "$1" 60 6 "${@:2}"; }
for g in 1 2 3 4; do together run tests/orbits_$g.txt k $g "${A[@]}"; done
# negative tests of this test: lower bounds x 1.3; edges to the families 16 and 41 removed
for f in a b c d e; do
  awk '$1=="A"{$7=$7*1.3}{print}' "$D/$f.txt" > "$D/wrong_$f.txt"
  awk '!($1=="A" && ($4==16 || $4==41))' "$D/$f.txt" > "$D/removed_$f.txt"
done
together refused lower_bounds.txt k 1 "$D"/wrong_{a,b,c,d,e}.txt
for g in 1 3; do together refused edges_removed_$g.txt k $g "$D"/removed_{a,b,c,d,e}.txt; done
finish
