#!/bin/sh
# Runs every program used in the proofs (about two minutes in total).
# Needs Python 3 with numpy, scipy, sympy, python-flint (and matplotlib for the figure).
set -e
cd "$(dirname "$0")"
for p in no_period_3_5 trap stable_arc alternating periodic branch_points big_horseshoe tangency resonance; do
  echo "== $p.py"
  python3 $p.py
done
python3 figure.py "$(mktemp -d)/fig1.pdf"
echo "All programs finished."
