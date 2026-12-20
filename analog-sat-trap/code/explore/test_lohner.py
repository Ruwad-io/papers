#!/usr/bin/env python3
"""Consistency test (not a proof): Taylor-model enclosures must contain floating-point solutions of
the ORIGINAL system (explore_scan.rhs, LSODA) started at sample points of the initial box."""
import sys, time, numpy as np
from ia import I
from lohner import System, initial, run
from explore_scan import rhs, M, N
from explore_late import coords
from scipy.integrate import solve_ivp
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
S = System(EQS, 4)
sig = np.array([-1,1,-1.5,1.5])
c = float(sys.argv[1]); rad = float(sys.argv[2]); X0 = float(sys.argv[3]); hf = float(sys.argv[4]); p = int(sys.argv[5])
cen = (c*sig)[:,None]
z = initial(S, cen, np.full(4, rad))
t0 = time.time()
z, good, n, x = run(S, z, X0, lambda x: hf*x, p, verbose=50)
print("steps", n, "time %.1f" % (time.time()-t0))
rng = np.random.default_rng(1)
ok = True
for k in range(6):
    s0 = c*sig + rad*rng.uniform(-1,1,4) if k else c*sig
    sol = solve_ivp(rhs,(1.0,X0),np.concatenate([s0,np.ones(M)]),method='LSODA',rtol=1e-12,atol=1e-14)
    zz = sol.y[:,-1]; cc = coords(X0, zz, np.sign(sig))
    hs = z[0].hull(); hD = z[1].hull(); ha = z[2].hull(); hB = z[3].hull()
    al_f = np.array([cc['alpha'][(e,EQS[e][0][l])] for e in range(4) for l in range(3)])
    ins = (np.all((hs.lo[:,0]<=zz[:4])&(zz[:4]<=hs.hi[:,0])) and np.all((hD.lo[:,0]<=cc['D'])&(cc['D']<=hD.hi[:,0]))
           and np.all((ha.lo[:,0]<=al_f)&(al_f<=ha.hi[:,0])) and np.all((hB.lo[:,0]<=cc['B'])&(cc['B']<=hB.hi[:,0])))
    ok &= ins
print("hull widths: s", z[0].hull().width().max(), "D", z[1].hull().width().max(), "alpha", z[2].hull().width().max(),
      "B", z[3].hull().width().max())
print("remainders: s", z[0].r.width().max(), "D", z[1].r.width().max(), "alpha", z[2].r.width().max())
print("containment of float solutions:", ok)
