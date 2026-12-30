#!/bin/bash
# Fact (C12) and the speed of the tangency.     usage: ./run.sh working_folder     (see ../common.sh)
. "$(dirname "$0")/../common.sh"
need "$TABLE" c2c3
together run c12.txt "$PYTHON" "$HERE/c12.py" "$TABLE"
together run speed.txt "$PYTHON" "$HERE/speed.py"
# negative tests: S' too short, S+ too long, one sign of the past changed, future vector too long
together refused half_length.txt "$PYTHON" "$HERE/c12.py" "$TABLE" sp=5.7e-34
together refused segment.txt "$PYTHON" "$HERE/c12.py" "$TABLE" rs=6e-33
together refused signs.txt "$PYTHON" "$HERE/c12.py" "$TABLE" signs=+-+-+-+--------++--+-
together refused future.txt "$PYTHON" "$HERE/c12.py" "$TABLE" bet=1e105
# true leaves with 150 digits, without intervals
for g in 1 2 3; do together run tests/orbits_$g.txt "$PYTHON" "$HERE/check_c12.py" $g; done
finish
