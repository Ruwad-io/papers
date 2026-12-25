#!/usr/bin/env python3
"""Exploration: funnel (late-phase coordinates) from x=1 for one orthant box; then strict late check."""
import numpy as np, sys, json, time
from ia import I
from try_funnel3 import mkbox, run, late
EQSL = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
p = np.array([-1, 1, -1, 1.0])
def alpha_centre(c):
    out = []
    for tri in EQSL:
        for k in tri:
            i, j = [v for v in tri if v != k]
            out.append(c * (p[i]*p[j] + 1/3))
    return np.array(out)
if __name__ == "__main__":
    a = json.loads(sys.argv[1])
    cal = alpha_centre(a['c'])
    Z = mkbox(np.array(a['cq']), a['rq'], np.array(a['cD']), a['rD'], cal, a['ral'], np.ones(4), a['rB'])
    t0 = time.time(); alive, noread, Z = run(Z, a['X1'], a['X0'], a.get('hrel', 0.02), verbose=True)
    print('alive', alive, 'noread', noread, round(time.time()-t0, 2))
    if alive[0]:
        out = late(Z, a['X0']); print('late', out['ok'], out.get('why'), out.get('margins'))
