import sys, numpy as np
sys.path.insert(0, '.')
import lorenz_orbit as lo, lorenz3d as L
fr = L.frames(100)
O, NU, EU, ES = fr['O'], fr['NU'], fr['EU'], fr['ES']
for r in [float(a) for a in sys.argv[1:]]:
    lo.Rr = r
    x0, T, M, sol, err = lo.find_orbit()
    X = sol.sol(np.linspace(0, T, 40001))[:3].T
    am, bm = 0, 0
    for k in range(100):
        d = X - O[k]; near = np.linalg.norm(d, axis=1) < 4.0
        if not near.any(): am = np.inf; continue
        s = d[near] @ NU[k]; i = np.argmin(np.abs(s)); y = d[near][i]
        am = max(am, abs(y @ EU[k])); bm = max(bm, abs(y @ ES[k]))
    print(f'r={r}: T={T:.5f} err={err:.1e}  max|a|={am:.4f} (tube 0.297, zone u des 0.094)  max|b|={bm:.4f} (tube 0.094, zone s des 0.047)', flush=True)
    lo.Rr = 18.0
