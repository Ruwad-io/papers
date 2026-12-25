"""Certificate for Proposition rad:jensen of K (sections/radius.tex).
Usage: python3 jensen5b.py Rinv s0inv [N k G]   (run in a folder holding exact_8.pkl, lyap_*_30.pkl)
1. jensen_base.run_loc (= cert.py up to localisation pass 1, at R = 1/Rinv, s = 1/s0inv) certifies
   e_0..e_3, L, y0, q (Lemmas rad:loc, rad:lambda, rad:inverse, rad:analytic, rad:E, rad:roots).
2. For rho0 = k/400, in ball arithmetic: Abar_0 = 1, Abar_i = rho0^(-2i) + sum_{j<i} e_j Abar_j,
   K(rho0) = sum (1+e_i) Abar_i, t = (q+rho0)/(1+q rho0), n = log K / log(1/t).
3. M = floor(n_min/2), and the script checks in arb that n < 2(M+1) (so 2 mu <= n gives mu <= M).
Upper endpoints of the balls of e_i and q are used (all quantities increase in them)."""
import sys, math
from flint import arb
import jensen_base as J

def jensen_bound(e, q, rho0):
    r2 = rho0 * rho0
    A = [arb(1)]
    for i in (1, 2, 3):
        A.append(r2 ** (-i) + sum((e[j] * A[j] for j in range(i)), arb(0)))
    K = sum(((1 + e[i]) * A[i] for i in range(4)), arb(0))
    t = (q + rho0) / (1 + q * rho0)
    if not (t < 1):
        return None
    n = K.log() / (1 / t).log()
    return n, K, t

def best(e, q, grid=400):
    bestv = None
    for k in range(1, grid):
        rho0 = arb(k) / grid
        r = jensen_bound(e, q, rho0)
        if r is None:
            continue
        nup = r[0].mid() + r[0].rad()          # exact upper endpoint (arf), compared exactly
        if bestv is None or nup < bestv[0]:
            bestv = (arb(nup), k, grid, r)
    return bestv

if __name__ == "__main__":
    a = sys.argv[1:]
    Rinv, s0inv = int(a[0]), int(a[1])
    N = int(a[2]) if len(a) > 2 else 30
    k = int(a[3]) if len(a) > 3 else 8
    G = int(a[4]) if len(a) > 4 else 512
    print(f"R = 1/{Rinv}, s0 = 1/{s0inv}, N = {N}, k = {k}, G = {G}")
    try:
        out, e, loc, ok = J.run_loc(Rinv, s0inv, N, k, G, verbose=False)
    except Exception as exc:                    # a failed hypothesis may raise: fail closed
        print("FAILED with exception:", type(exc).__name__, exc); ok = False; out = {}
    for name, c in J.CHECKS:
        print(("   ok   " if c else "   FAIL ") + name)
    if not ok:
        print("SOME CHECK FAILED"); sys.exit(1)
    for kk in ("L", "y0", "q"):
        v = out[kk]; print(f"  {kk:4s} = {float(v.mid()):.6g} (+/- {float(v.rad()):.1e})")
    for i in range(4):
        print(f"  e{i}   = {float(e[i].mid()):.6g} (+/- {float(e[i].rad()):.1e})")
    eu = {i: arb(e[i].mid() + e[i].rad()) for i in range(4)}
    qu = arb(out["q"].mid() + out["q"].rad())
    nb, kk, grid, (n, K, t) = best(eu, qu)
    mult = math.floor(float(nb.mid())) // 2
    margin_ok = nb < 2 * (mult + 1)
    print(f"  rho0 = {kk}/{grid}, Kmax = {float(K.mid()):.6g}, t = {float(t.mid()):.6g}")
    print(f"  zeros of D~ in |s|<=q : n <= {float(nb.mid()):.6f}")
    print(f"  check n < 2(M+1) in ball arithmetic: {margin_ok}")
    if not margin_ok:
        print("SOME CHECK FAILED"); sys.exit(1)
    print(f"  RESULT: total multiplicity of limit cycles meeting |z| <= 1/{s0inv} is <= {mult}")
    print("ALL CHECKS PASSED")
