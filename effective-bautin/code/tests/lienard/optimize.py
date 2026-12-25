import os
"""Float exploration of parameters for certify.run (not part of the proof)."""
import sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify import run
from fractions import Fraction as Fr
N = int(sys.argv[1]); G = int(sys.argv[2]); G0 = int(sys.argv[3])
best = (0, None)
def maxrho(R0, radii, TR0):
    lo, hi = 0.0, float(R0) * radii[-1]
    for _ in range(14):
        mid = (lo + hi) / 2
        r = run(N, G, G0, Fr(R0), Fr(1, 2), max(Fr(mid).limit_denominator(10**12), Fr(1, 10**12)), Fr(TR0), FLOAT=True, radii=radii, quiet=True)
        if r['ok']: lo = mid
        else: hi = mid
    return lo
for R0 in [float(x) for x in sys.argv[4].split(',')]:
    for qN in [float(x) for x in sys.argv[5].split(',')]:
        for p in [1.0, 0.7, 0.5]:   # radii R_i/R0 = 1 - (1-qN)*(i/N)^p
            radii = [1 - (1 - qN) * (i / N) ** p for i in range(1, N + 1)] if N > 0 else []
            for TR0 in [0.06, 0.07]:
                r = maxrho(Fr(R0).limit_denominator(10**6), radii, TR0)
                if r > best[0]:
                    best = (r, (R0, qN, p, TR0, radii)); print('best', 1/r if r else None, best, flush=True)
print('FINAL', best)
