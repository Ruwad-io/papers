#!/bin/sh
# Runs every test of paper H and writes OUTPUT.txt.
# Needs nauty's geng (https://pallini.di.uniroma1.it, or `brew install nauty`, `apt install nauty`);
# set GENG if it is not on the PATH as `geng` (Debian names it `nauty-geng`). Flags: -q quiet, -d1 minimum degree >= 1.
set -e
GENG=${GENG:-$(command -v geng || command -v nauty-geng)}
cd "$(dirname "$0")"
gcc -O2 -o t2c_count_parity t2c_count_parity.c
gcc -O2 -o t4c_sigma_min t4c_sigma_min.c
gcc -O2 -o t6_even_min t6_even_min.c
{
echo "=== t1_reductions.py";      python3 t1_reductions.py
echo "=== t2_equality.py";        python3 t2_equality.py
echo "=== t2c_count_parity (C): bound N >= F(n) and extremal counts, all graphs n<=9 (no line COUNTEREXAMPLE = pass)"
for k in 2 3 4 5 6 7 8 9; do "$GENG" -q $k -d1 | ./t2c_count_parity; done
echo "=== t3_cutrank_identity.py"; python3 t3_cutrank_identity.py
echo "=== t4_lc_sigma.py";        python3 t4_lc_sigma.py
echo "=== t4c_sigma_min (C): min over sigma in {X,Y,Z}^n vs {X,Y}^n, n<=7"
for k in 2 3 4 5 6 7; do "$GENG" -q $k -d1 | ./t4c_sigma_min; done
echo "=== t5_algorithms.py";      python3 t5_algorithms.py
echo "=== t6_even_min (C): min e(G)=Q(G;4)/2^n vs L(n), n<=10 (no line VIOLATION = pass)"
for k in 2 3 4 5 6 7 8 9 10; do "$GENG" -q $k -d1 | ./t6_even_min; done
echo "=== t7_entropy.py";         python3 t7_entropy.py
echo "=== t8_weighted.py (exploration, Question 8.3)"; python3 t8_weighted.py
} 2>&1 | tee OUTPUT.txt
