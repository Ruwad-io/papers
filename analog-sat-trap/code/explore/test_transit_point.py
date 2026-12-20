#!/usr/bin/env python3
"""Consistency test (not a proof): the validated enclosure from a point initial condition must contain
the floating-point LSODA solution of the ORIGINAL system (explore_scan.rhs) converted to (s,D,alpha,B)."""
import numpy as np, time
from ia import I
from vfield import Parity
from transit import initial_state, integrate
from explore_scan import rhs, M, N
from explore_late import coords
from scipy.integrate import solve_ivp
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
P = Parity(EQS, 4)
sig = np.array([-1,1,-1.5,1.5]); s0 = 0.3*sig
st = initial_state(P, I(s0[:,None]), 0.0)
t0=time.time()
X0 = 10.0
st, good, n = integrate(P, st, X0, lambda x: 0.01*x, verbose=True)
print("steps", n, "time", time.time()-t0)
sol = solve_ivp(rhs,(1.0,X0),np.concatenate([s0,np.ones(M)]),method='LSODA',rtol=1e-12,atol=1e-14)
z = sol.y[:,-1]
c = coords(X0, z, np.sign(sig))
s = z[:4]
print("s enclosure", st[0].lo[:,0], st[0].hi[:,0], "float", s)
print("D enclosure", st[1].lo[:,0], st[1].hi[:,0], "float", c['D'])
print("B enclosure", st[3].lo[:,0], st[3].hi[:,0], "float", c['B'])
ok = np.all((st[0].lo[:,0]<=s)&(s<=st[0].hi[:,0])) and np.all((st[1].lo[:,0]<=c['D'])&(c['D']<=st[1].hi[:,0]))
# alpha
al_f = np.array([[c['alpha'][(e,EQS[e][0][l])] for l in range(3)] for e in range(4)])
ok &= np.all((st[2].lo[:,:,0]<=al_f)&(al_f<=st[2].hi[:,:,0]))
print("alpha widths", st[2].width().max(), "containment:", ok)
