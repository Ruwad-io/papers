#!/bin/bash
# Chaîne de blocs : LP du tube translaté (Bernstein tensoriel en s pour (I)(O)) pour plusieurs centres rc, h = 0,5.
cd "$(dirname "$0")"
for rc in "$@"; do
  for f in "u+ 4" "u- 4" "s+ 3" "s- 3"; do
    set -- $f
    python3 lorenz_lp_tube.py $1 $2 $rc 0.5 5 > log_chaine_${1}_rc${rc}.txt 2>&1
  done
done
echo FIN
