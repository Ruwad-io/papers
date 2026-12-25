import numpy as np, sys
from ia import I
from explore_scan import rhs, M
from explore_late import coords
from scipy.integrate import solve_ivp
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
sig = np.array([-1,1,-1.5,1.5]); p = np.sign(sig)
src = open('late.py').read()
src = src.replace("        if growth_ok and drift_ok and dh_ok:\n            break\n", "        print(f'  it={it} dal={dal:.3e} drift_al={float(drift_al.hi):.3e} dB={dB:.2e} driftB={float(drift_B.hi):.2e} Mhat0={Mhat0:.3f} numax={numax:.3e} cmin={cmin:.2e} spread={float(spread.hi):.2e} kappa={kappa:.3f} IE={float(IE.hi):.3e} dX0={dX0:.3f} dneed={dneed:.3f} dhat={dhat:.3f}', flush=True)\n        print('   Gt mid', np.round(Gt.mid()*1e4,3).tolist(), 'width', np.round(Gt.width()*1e4,3).max(), 'w', np.round(ww,3))\n        if growth_ok and drift_ok and dh_ok:\n            break\n")
ns = {}
exec(compile(src, 'late_dbg', 'exec'), ns)
eps = float(sys.argv[1]); X0 = float(sys.argv[2])
sol = solve_ivp(rhs,(1.0,X0),np.concatenate([eps*sig,np.ones(M)]),method='LSODA',rtol=1e-12,atol=1e-14)
z = sol.y[:,-1]; c = coords(X0, z, p)
al = np.array([c['alpha'][(e,EQS[e][0][l])] for e in range(4) for l in range(3)])
out = ns['check'](EQS, 4, X0, I(z[:4]), I(c['D']), I(al), I(c['B']), p)
print(out.get('ok'), out.get('why'), out.get('sign_margin'))
