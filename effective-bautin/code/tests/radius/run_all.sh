#!/bin/sh
# Rebuilds every certificate of this folder (about 3 minutes on one core).
set -e
cd "$(dirname "$0")"
for f in full c0 res; do python3 lyap.py $f 30 > log_lyap_${f}30.txt; done      # exact Lyapunov norms
python3 exact.py 8 > log_exact8.txt                                               # exact jets, transformation
python3 check_consistency.py 30 | tee check_consistency_output.txt                # exact cross-checks
python3 cert.py 52 120 30 8 512 | tee cert_output_main.txt                        # MAIN CERTIFICATE (arb)
python3 check_jets.py 8 | tee check_jets_output.txt                               # numerical sanity (non rigorous)
python3 true_radius.py 300 | tee true_radius_output.txt                           # numerical study (non rigorous)
grep -q "ALL CHECKS PASSED" cert_output_main.txt && grep -q "ALL CHECKS PASSED" check_consistency_output.txt && echo "run_all: ALL CHECKS PASSED"
