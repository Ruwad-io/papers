#!/bin/sh
# Regenerate every number of the paper.  Usage: sh run_all.sh   (Python 3, python-flint, mpmath)
set -e
cd "$(dirname "$0")"
for s in 1 2 3 4; do python3 test_onehead.py $s 60; done > test_onehead_output.txt
python3 twoheads.py   > twoheads_output.txt
python3 multihead.py 24 > multihead_output.txt
python3 certify.py    > certify_output.txt
python3 recheck.py 160 > recheck_output.txt
python3 floatcert.py  > floatcert_output.txt
python3 far_witness.py > far_witness_output.txt
python3 margin_check.py > margin_check_output.txt
python3 scale_check.py > scale_check_output.txt
python3 robust_check.py > robust_check_output.txt
python3 eleven_check.py > eleven_check_output.txt
python3 figure.py > /dev/null
python3 checks.py     > checks_output.txt
cat checks_output.txt
