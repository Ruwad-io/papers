#!/bin/bash
# Test of the sections on arcs, tips and distortion on true orbits of S+, with 330 digits. It proves nothing.
# usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
need "$PAIRS" c5
need "$OUT/../c8/chains.txt" c8
run tip.txt "$PYTHON" "$HERE/tip.py" "$TABLE"
k() { "$PYTHON" "$HERE/arcs_test.py" "$1" 60 6 "$OUT/tip.txt" "$WIDTHS_FILE" "$OUT/../c8/chains.txt" "$PAIRS" .5; }
for g in 1 2 3 4 5 6 7 8 9 10 11 12; do together run tests/orbits_$g.txt k $g; done
# negative test: the step 22 is removed from the list of (C5)
WITHOUT="22" together refused step_22.txt k 1
finish
