#!/usr/bin/env python3
"""Exploration: funnel from X1 for a box (centres/radii from argv), then strict late check at X0."""
import numpy as np, sys, time, json
from ia import I
from try_funnel import box, run_from
from late_strict import check as late_check
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
a = json.loads(sys.argv[1])
Z = box(a['cs'], a['rs'], a['cD'], a['rD'], a['ral'], a['rB'], a.get('cB', 1.0))
X1, X0 = a['X1'], a['X0']
t0 = time.time()
alive, noread, Z = run_from(Z, X1, X0)
print('alive', alive, 'noread', noread, round(time.time()-t0, 2), 's')
if alive[0]:
    s = I(Z.lo[0:4,0], Z.hi[0:4,0]); D = I(Z.lo[4:8,0], Z.hi[4:8,0]); al = I(Z.lo[8:20,0], Z.hi[8:20,0]); B = I(Z.lo[20:24,0], Z.hi[20:24,0])
    print('s', s); print('D', D); print('al', al.lo.round(5), al.hi.round(5)); print('B', B)
    p = -np.sign(Z.lo[0:4,0])
    if np.all(np.sign(Z.lo[0:4,0]) == np.sign(Z.hi[0:4,0])):
        out = late_check(EQS, 4, X0, s, D, al, B, p)
        print('late ok', out['ok'], out.get('why'), {k: out.get(k) for k in ['kappa','dhat','numax','Mhat0','lam']}, 'margins', out.get('margins'))
