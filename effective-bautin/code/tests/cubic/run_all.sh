#!/bin/sh
# Reproduces every certificate (about 6 min on one core).
set -e
cd "$(dirname "$0")"
python3 ideal_check.py   > ideal_check_output.txt     # GB, membership v6..v12, radicality (C-real frame)
python3 darboux_check.py > darboux_output.txt         # component X consists of centres
python3 region1.py 20    > region1_output.txt         # exact division, region I, k<=20 -> region1_norms_K20.json
python3 region2.py 20    > region2_output.txt         # exact division, region II       -> region2_norms_K20.json
python3 hnorms.py 21     > hnorms_output.txt          # exact norms of H_j, QH_j (j<=42) -> hnorms_reg*.json
python3 cert.py          > cert_output.txt            # all final inequalities (arb intervals)
python3 num_check.py     > num_check_output.txt       # numerical sanity checks (not part of the proof)
