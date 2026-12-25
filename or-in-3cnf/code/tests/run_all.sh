#!/bin/sh
# Run the checks of the paper:  sh tests/run_all.sh > tests/OUTPUT.txt 2>&1
# Needs Python 3 with python-sat and ortools (pip install python-sat ortools).
# PY may point to a venv interpreter, e.g. PY=../venv/bin/python sh tests/run_all.sh
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}
status=0
run() { echo "===== $*"; start=$(date +%s)
  if $PY "$@"; then r=PASS; else r=FAIL; status=1; fi
  echo "----- $1: $r ($(( $(date +%s) - start )) s)"; }
run test_lemmas.py
run test_constructions.py
run test_referee.py
run wmax_cpsat.py 5 300
run synth_projection.py or 7 3
run synth_projection.py or 8 4
run min_clauses_unique.py 4 1
run min_clauses_unique.py 5 2
run count_clauses_1e6.py
echo "===== long runs (h=6,7 for W_3; min aux table; n=5,h=3 clauses) are recorded in"
echo "      out_h6.txt, out_w6_13.txt (W_3(6)=12), out_h7.txt, out_w7_15.txt, out_w7_15_referee.txt (W_3(7)=14), min_aux_table_output.txt, out_u53.txt"
echo "===== overall: $( [ $status -eq 0 ] && echo ALL PASS || echo FAILURES )"
exit $status
