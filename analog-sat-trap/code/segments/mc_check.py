
"""Non-rigorous control: float trajectories started in the initial box must stay inside the certified sections.
For each sampled initial point (16 corners of the spin box + random points), integrate with DOP853 and compare, at the
nodes, the group norms of y = M0_k^{-1} Y with the certified radii rho_s[k].  Prints the largest ratio (must be <= 1)."""
import sys, json, itertools, numpy as np
from scipy.integrate import solve_ivp
import certio, build

def run(path, nrand=8, every=20, seed=0):
    z, meta = certio.load(path)
    ts, C = z['ts'], z['C']; n = len(ts) - 1
    rng = np.random.default_rng(seed)
    s0 = np.array(meta['s0']); r = meta['r_s']; d = meta['d_a']
    pts = [s0 + r*np.array(c) for c in itertools.product((-1, 1), repeat=4)] + [s0 + r*rng.uniform(-1, 1, 4) for _ in range(nrand)]
    ks = sorted(set(list(range(0, n, every)) + [n - 1]))
    worst = 0.0; worst_at = None; minmaxneg = np.inf; signs = set()
    for q, sp in enumerate(pts):
        a0 = np.ones(16) if q < 16 else 1 + d*rng.uniform(-1, 1, 16)
        sol = solve_ivp(build.Ff, [0, ts[n]*1.5], np.concatenate([sp, a0]), method='DOP853', rtol=1e-12, atol=1e-15, dense_output=True)
        for k in ks:
            zt = sol.sol(ts[k]); c = C[k]
            Y = np.concatenate([zt[:4] - c[:4], zt[4:]/c[4:] - 1])
            y = np.linalg.solve(z['M0'][k], Y)
            ng = meta['ngroups'][k]; groups = meta['groups_early'] if ng == 5 else meta['groups_late']
            for gi, g in enumerate(groups):
                ratio = np.linalg.norm(y[g])/z['rho_s'][k][gi]
                if ratio > worst: worst, worst_at = ratio, (q, k, gi)
        tt = np.linspace(0, ts[n]*1.5, 4000)
        S = sol.sol(tt)[:4]
        minmaxneg = min(minmaxneg, float((-S).max(axis=0).min()))       # > 0: at every sampled time some spin is negative
        signs.add(tuple(np.sign(S[:, -1]).astype(int).tolist()))
    return dict(cert=path.split('/')[-1], points=len(pts), nodes_checked=len(ks), worst_ratio=float(worst), worst_at=worst_at,
                min_over_time_of_largest_negative_spin=minmaxneg, final_signs=sorted(signs))

if __name__ == '__main__':
    print(json.dumps(run(sys.argv[1])))
