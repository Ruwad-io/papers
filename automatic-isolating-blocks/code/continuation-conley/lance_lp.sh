#!/bin/bash
# Usage : bash lance_lp.sh face degre "mode r1 r2" ...
f=$1; d=$2; shift 2
for a in "$@"; do set -- $a; nohup python3 lorenz_lp_robuste.py $f $d $1 $2 $3 > log_lp_${f}_$1_$2_$3.txt 2>&1 & done
