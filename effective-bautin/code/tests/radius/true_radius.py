"""Numerical (non-rigorous) estimate of the radius of convergence, in r, of the half-turn
maps rho(+-pi; r) = u(+-pi; r)/r (hence of the displacement function), lambda = 0, for
normalised parameters.  Taylor coefficients rho_k(theta) are computed on a theta-grid from
rho' = r P rho^2/(1 + r S rho) (order by order, cumulative Simpson integration), and the
radius is estimated by the root test / ratio fits on k in [K/2, K]."""
import numpy as np, sys
from scipy.integrate import cumulative_simpson
K = 70; M = 8001

def coeffs(a, b, c, d, e, sgn):
    t = np.linspace(0, np.pi, M); th = sgn * t
    P = (a + b) * np.cos(th) - c * np.sin(th) + d * np.cos(3 * th) + e * np.sin(3 * th)
    S = (a - b) * np.sin(th) + c * np.cos(th) + e * np.cos(3 * th) - d * np.sin(3 * th)
    rho = [np.ones(M)]
    sq = [np.ones(M)]          # rho^2 coefficients
    inv = [np.ones(M)]         # 1/(1 + r S rho) coefficients
    G = [np.ones(M)]           # rho^2/(1+rS rho)
    out = [1.0]
    for k in range(1, K + 1):
        # F_{k-1} = P * G_{k-1}
        rk = sgn * cumulative_simpson(P * G[k - 1], x=t, initial=0)
        rho.append(rk)
        # update sq_k, inv_k, G_k
        sq.append(sum(rho[i] * rho[k - i] for i in range(k + 1)))
        # y = r S rho -> y_k = S rho_{k-1};  inv_k = - sum_{i=1}^{k} y_i inv_{k-i}
        inv.append(-sum(S * rho[i - 1] * inv[k - i] for i in range(1, k + 1)))
        G.append(sum(sq[i] * inv[k - i] for i in range(k + 1)))
        out.append(rk[-1])
    return np.array(out)

def radius(cs):
    ks = np.arange(len(cs))
    sel = (ks >= K // 2) & (np.abs(cs) > 0)
    # root test on max over the window
    rt = np.abs(cs[sel]) ** (-1.0 / ks[sel])
    # fit log|c_k| = A - k log(rho_c) on upper envelope
    lg = np.log(np.abs(cs[sel]) + 1e-300)
    slope = np.polyfit(ks[sel], np.maximum.accumulate(lg - 0) if False else lg, 1)[0]
    return rt.min(), np.exp(-slope)

if __name__ == "__main__":
    rng = np.random.default_rng(0)
    res = []
    pts = [rng.uniform([-2, -1, -1, -.5, -.5], [2, 1, 1, .5, .5]) for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 200)]
    # corners
    import itertools
    for s in itertools.product([-1, 1], repeat=5):
        pts.append(np.array([2 * s[0], s[1], s[2], .5 * s[3], .5 * s[4]]))
    for p in pts:
        best = np.inf
        for sgn in (1, -1):
            cs = coeffs(*p, sgn)
            r1, r2 = radius(cs)
            best = min(best, r1)
        res.append((best, p))
    res.sort(key=lambda t: t[0])
    print("smallest estimated radii of convergence of rho(+-pi; r):")
    for r, p in res[:8]:
        print(f"  1/{1/r:6.2f}   params a,b,c,d,e = {np.round(p,3)}")
    arr = np.array([r for r, _ in res])
    print(f"median 1/{1/np.median(arr):.2f}, max 1/{1/arr.max():.2f}, n = {len(arr)}")
