#!/bin/bash
# Exact-rational certification of rho_N, N=1..5 (outputs in out/certify_N*.txt).  Run trueseries first
# (python3 make_true.py 13) so that out/true_13_13.pkl exists.
cd "$(dirname "$0")"
python3 certify.py 1 24 13 1/25  0.95 1/35  7/100 exact 0.95                                       > out/certify_N1.txt 2>&1 &
python3 certify.py 2 24 13 3/100 0.75 1/52  7/100 exact 0.875,0.75                                 > out/certify_N2.txt 2>&1 &
python3 certify.py 3 24 13 7/400 0.6  1/104 6/100 exact 0.8666666666666667,0.7333333333333334,0.6 > out/certify_N3.txt 2>&1 &
python3 certify.py 4 24 13 11/1000 0.45 1/210 7/100 exact 0.8625,0.725,0.5875,0.45               > out/certify_N4.txt 2>&1 &
wait
python3 certify.py 5 24 13 3/500 0.3 1/570 7/100 exact 0.7731080764630133,0.6314129827864136,0.5104422667098995,0.40122862400493464,0.3 > out/certify_N5.txt 2>&1
