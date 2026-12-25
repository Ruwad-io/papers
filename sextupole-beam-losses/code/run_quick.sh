#!/usr/bin/env bash
# Last step of the proof of Theorem 3 only, from the data of data/theorem3 (about 5 minutes on four cores).
# The fingerprints tie these data together, but the bounds of maj.txt, grad.txt and contact.txt are proved by run_all.sh.
set -euo pipefail
C="$(cd "$(dirname "$0")" && pwd)"; T="$(mktemp -d)"; cp "$C"/../data/theorem3/* "$T"; cd "$T"; gunzip -k inv.txt.gz
export OPENBLAS_NUM_THREADS=1 NO_COLLIMATOR=1 PEN=.25 KK=34 NB=300 DEG=180 QG=1.15 LS=1.15 KU=16 PENTE=.35 NU=300
for n in 3e8 3.4e8 4e8 5e8; do python3 "$C/theorem3.py" 0.00194805 5e-7 0.001792125 0.045 250 0.002 $n; done
