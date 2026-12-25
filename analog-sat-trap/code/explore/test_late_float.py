#!/usr/bin/env python3
"""Exploration (not a proof): run the late-phase checker on FLOAT states (degenerate intervals) taken
from LSODA solutions, to see at which X0 and data sizes the explicit late-phase lemma closes."""
import sys, numpy as np
from ia import I
from late import check
from explore_scan import rhs, M
from explore_late import coords
from scipy.integrate import solve_ivp
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
sig = np.array([-1,1,-1.5,1.5]); p = np.sign(sig)
for eps in [float(a) for a in sys.argv[1].split(',')]:
    for X0 in [float(a) for a in sys.argv[2].split(',')]:
        sol = solve_ivp(rhs,(1.0,X0),np.concatenate([eps*sig,np.ones(M)]),method='LSODA',rtol=1e-12,atol=1e-14)
        z = sol.y[:,-1]; c = coords(X0, z, p)
        al = np.array([c['alpha'][(e,EQS[e][0][l])] for e in range(4) for l in range(3)])
        out = check(EQS, 4, X0, I(z[:4]), I(c['D']), I(al), I(c['B']), p)
        keys = ['ok','why','sign_margin','dX0','dhat','kappa','cmin','IE','numax','nu0','Mhat0','dal','drift_al','lam']
        print(f"eps={eps} X0={X0}: " + ", ".join(f"{k}={out[k]:.3g}" if isinstance(out.get(k),float) else f"{k}={out.get(k)}" for k in keys if k in out), flush=True)
