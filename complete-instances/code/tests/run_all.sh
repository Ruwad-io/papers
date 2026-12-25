#!/bin/sh
# Run every check of the paper from the paper folder:  sh tests/run_all.sh > tests/OUTPUT.txt 2>&1
cd "$(dirname "$0")/.." || exit 1
status=0
for t in test_gadget test_nearly_complete_nae test_padding test_geometry_reduction test_embedding_odd \
         test_counting_lemma test_counting_general test_values test_expansion test_pg_solver test_type_solver test_quarter; do
  echo "===== tests/$t.py"
  start=$(date +%s)
  if python3 "tests/$t.py"; then r=PASS; else r=FAIL; status=1; fi
  echo "----- $t: $r ($(( $(date +%s) - start )) s)"
done
echo "===== overall: $( [ $status -eq 0 ] && echo ALL PASS || echo FAILURES )"
exit $status
