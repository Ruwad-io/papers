#!/bin/sh
# Runs every test script of paper J (Python 3, numpy and scipy for test_amplitude) and writes
# the complete output to tests/OUTPUT.txt.  Usage, from the paper folder: sh tests/run_all.sh
cd "$(dirname "$0")" || exit 1
out=OUTPUT.txt
: > "$out"
status=0
for t in test_rs_template test_five_occurrences test_transfers test_closure test_amplitude test_referee; do
    echo "===== tests/$t.py =====" >> "$out"
    if python3 "$t.py" >> "$out" 2>&1; then r=ok; else r=FAILED; status=1; fi
    echo "===== tests/$t.py: exit $r =====" >> "$out"
    echo "$t: $r"
done
echo "===== overall: $( [ $status = 0 ] && echo ALL PASSED || echo SOME FAILED ) =====" >> "$out"
exit $status
