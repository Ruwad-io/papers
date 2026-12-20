#!/bin/sh
# Runs every verification of article K and stores the outputs (about 3 minutes).
set -e
cd "$(dirname "$0")"
python3 orig_verifier_trci_bautin.py > OUTPUT_orig_verifier.txt   # the notebook's own script (copied unchanged)
python3 t1_focal_values.py 30 > t1_output.txt                      # focal values, exact decomposition, norms
python3 t2_bounds.py note > t2_output_note.txt                     # notebook constants, independent check
python3 t2_bounds.py main > t2_output_main.txt                     # constants of Theorems 1.1 and 1.3
python3 t4_three_cycles.py > t4_output.txt                         # numerical example (non-rigorous)
python3 t5_first_order.py > t5_output.txt                          # numerical check of Lemma 5.2 (non-rigorous)
python3 t6_separation.py > t6_output.txt                         # separation radius 1/120 (Thm 1.1(2))
echo "all checks passed"
