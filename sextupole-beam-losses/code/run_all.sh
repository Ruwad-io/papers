#!/usr/bin/env bash
# Runs every program used in the proofs, from nothing, then the separate checks. About 1 hour on four cores (40 minutes for the proofs), 8 GB of memory.
# usage: bash code/run_all.sh [output directory]   (default: output/ next to code/)
set -euo pipefail
C="$(cd "$(dirname "$0")" && pwd)"; O="${1:-$C/../output}"; mkdir -p "$O"/bin "$O"/theorem12 "$O"/theorem3; O="$(cd "$O" && pwd)"; B="$O/bin"
export OPENBLAS_NUM_THREADS=1
for p in make_invariants verify_invariants lower_bound make_functions gradient_bound contact simulate; do g++ -O3 -march=native -fopenmp "$C/$p.cpp" -o "$B/$p" -lquadmath; done
g++ -O3 -march=native -fopenmp -DDD=170 "$C/make_functions.cpp" -o "$B/make_functions_170" -lquadmath

echo "== Theorems 1 and 2: tunes 0.28, 0.31, round collimator a = 0.09"
cd "$O/theorem12"
"$B/make_invariants" 0.28 0.31 30 18 2> make.log
"$B/verify_invariants" 0.28 0.31 0.0928 0.09 520 | tee verify.log
"$B/lower_bound" 0.0928 1500 0.0015 | tee -a verify.log
drift() { awk -v s="$1" -v g="$2" '/^DEL1/{a=$2}/^DEL2/{b=$2}END{printf "E1=%s%.6f E2=%s%.6f\n",g,a/s/s*1.00001+1e-6,g,b/s/s*1.00001+1e-6}' maj.txt; } # the drift must be a little larger than delta/sigma^2
rare() { # sigma, then the parameters z of the functions tried
  local s=$1; shift; env $(drift $s "") "$B/make_functions_170" cor.txt 0.00763 0 8 "$@" > /dev/null; mv fam.txt "famH_$s.txt"; python3 "$C/theorem1_rare.py" 0.00763 $s "famH_$s.txt" 1e8 | tee -a rare.log; }
Z="0 -24 -20 -16 -13 -10 -8 -6 -4 -2 2.5 3.5 4.5 5.5 6.6 7.6 8.7 9.7 10.7 11.8 13 14 15 16.2 17.3 18.5 19.9 20.5 22 23.5 25.2 27.3 30.5 34"
enclosure() { # sigma, numbers of turns
  local s=$1; shift
  env $(drift $s "") "$B/make_functions" cor.txt 0.00763 0 6 $Z > /dev/null; mv fam.txt "famP_$s.txt"
  env $(drift $s "-") "$B/make_functions" cor.txt 0.00763 0 6 $Z > /dev/null; mv fam.txt "famM_$s.txt"
  python3 "$C/theorem2.py" 0.00763 $s "famP_$s.txt" "famM_$s.txt" "$@" | tee -a enclosures.log; }
rm -f rare.log enclosures.log
rare 1e-6 -50 -43 -17; rare 1.5e-6 -28 -25; rare 2e-6 -17 -15
enclosure 1e-6 4e8 1e9; enclosure 1.5e-6 4e8 1e9; enclosure 2e-6 4e8

echo "== Theorem 3: tunes 0.31, 0.32, horizontal collimator a = 0.045, sigma = 5e-7"
cd "$O/theorem3"
"$B/make_invariants" 0.31 0.32 44 22 2> make.log
DUMP=1 "$B/verify_invariants" 0.31 0.32 0.0669 0.045 200 | tee verify.log
"$B/lower_bound" 0.0669 700 0.0018 | tee -a verify.log
"$B/gradient_bound" 0.0669 0.001946025 0.001792125 0.005 7 8 1e-4 0.002 | tee -a verify.log
for i in $(seq 0 19); do "$B/contact" 0.31 0.32 0.0669 0.045 0.962 0.885 0.002 5e-7 3.2 250 0.0002 110 20 $i 0.002 | grep -E 'PARAM|packet'; done > contact.txt
export NO_COLLIMATOR=1
for n in 3e8 3.4e8 4e8 5e8; do DUMP=c_$n.pkl PEN=.25 KK=34 NB=300 DEG=180 QG=1.15 LS=1.15 KU=16 PENTE=.35 NU=300 python3 "$C/theorem3.py" 0.00194805 5e-7 0.001792125 0.045 250 0.002 $n -v | tee result_$n.txt; done

echo "== Separate checks (not used in the proofs)"
{ python3 "$C/check_delta.py" 1; python3 "$C/check_delta.py" 2; python3 "$C/check_one_turn.py"
  for n in 3e8 3.4e8 4e8 5e8; do echo "n=$n"; python3 "$C/check_combination.py" c_$n.pkl; done
  echo "with lam falsified by 1e-4:"; python3 "$C/check_combination.py" c_4e8.pkl 1e-4; } | tee checks.log
rm -f r1.bin r2.bin
(cd "$O/theorem12"; "$B/make_functions" cor.txt 0.00763 0 6 2.5 > /dev/null; mv fam.txt fam_nodrift.txt
  { python3 "$C/check_invariants.py" res 60; for s in 1e-3 1e-4 1.5e-6; do python3 "$C/check_invariants.py" $s 1 fam_nodrift.txt; done; } | tee checks.log)
"$B/simulate" 4.5e-5 60000 6000000 | tee simulation.txt
echo "All programs finished."
