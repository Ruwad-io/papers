# Code for "Limit cycles in the whole plane near a line of quadratic double centers"

`sh run_all.sh` runs both certificates and compares them with the stored outputs.

Used in the proof (Proposition 8, Section 7), interval arithmetic with `python-flint`:
- `certificate_A.py`: Delta>0 for 0<x<=7 (about 7 minutes on 4 cores). Output `certificate_A.txt`.
- `certificate_B.py`: S>0 for x>=7. Run `certificate_B.py 1 56 7`, `certificate_B.py 2 40 7`, `certificate_B.py 3 30 7` (a few seconds). Output `certificate_B.txt`.

Numerical illustrations, not used in any proof (`numpy`, `scipy`):
- `prescribed.py`, `coefficients.py`, `random_scan.py` (with `common.py`): the case P=1.
- `four_cycles.py [eps]`: four limit cycles for P=1.8.
