#!/bin/bash
# Part I: runs every test script; each output goes to <script>_output.txt. Needs python3 with numpy.
set -e
cd "$(dirname "$0")"
for t in ref1d_tests ref8_tests verif_1c verif_1d_scie verif_piste1b; do
  echo "== $t.py"; python3 $t.py > ${t}_output.txt
done
