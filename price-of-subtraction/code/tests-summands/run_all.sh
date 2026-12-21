#!/bin/sh
# Part II: runs the test scripts t1-t11 and writes OUTPUT.txt (about 7 minutes). Needs python3 with numpy and sympy.
# Tests are tests, not proofs.
cd "$(dirname "$0")" || exit 1
OUT=OUTPUT.txt
{
  echo "### Output of the Part II test scripts ($(python3 --version 2>&1))."
  for t in t1_walk_wire.py t2_normalization.py t3_formula_shift.py t4_subdivision.py t5_constants.py t6_face.py t7_subtraction.py t8_independent_walk.py t9_counting.py t10_empty_blocks.py t11_count_girth.py; do
    echo; echo "===== python3 $t"
    python3 $t 2>&1
    echo "----- exit code $?"
  done
} > "$OUT"
echo "scripts with exit code 0: $(grep -c '^----- exit code 0' "$OUT") of $(grep -c '^=====' "$OUT")"
