#!/bin/bash
# Fact (C1): the thin set.     usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
together run thickness.txt "$PYTHON" "$HERE/thickness.py"
together run c1.txt "$PYTHON" "$HERE/c1.py"
# negative tests: a larger ratio than the true one; two bounds that are too strong
together refused thickness.txt "$PYTHON" "$HERE/thickness.py" 0.0084
together refused xmin.txt "$PYTHON" "$HERE/c1.py" xmin=0.17
together refused dlog.txt "$PYTHON" "$HERE/c1.py" dlog=20
# periodic orbits and leaves with 60 digits, without intervals
for g in 1 2 3; do together run tests/orbits_$g.txt "$PYTHON" "$HERE/check_c1.py" $g 40; done
finish
