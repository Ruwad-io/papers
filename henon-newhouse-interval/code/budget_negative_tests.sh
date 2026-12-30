#!/bin/bash
# Negative tests of budget.py: each wrong constant must make at least one inequality fail.
# usage: ./budget_negative_tests.sh working_folder     (see common.sh; the outputs of the working folder are used)
. "$(dirname "$0")/common.sh"
for m in Hmax=1.08e-7 C94=104 c7=3990 ratio=0.0083 NB=390 E=1.05e5 eta=0.0155 zmin=9e-4 h142=1e28 Gam=1e17; do
  refused "budget_${m%%=*}.txt" "$PYTHON" "$HERE/budget.py" outputs="$OUT" $m
done
