"""Piste 5b : borne explicite (Jensen) du nombre de cycles limites, comptes avec multiplicite,
qui rencontrent |z| <= s0 pour un champ quadratique normalise (forme de l'article K).
Usage : python3 jensen.py Rinv s0inv [N k G]
Reutilise le certificat de pistes/5-hilbert16-effectif/rayon (e_i, L, localisation q, analyticite),
puis : D~(s) = sum_i parts_i, |c_0| >= A_0, |c_{2i}| >= A_i - sum_{j<i} e_j A_j (triangularite),
sup_{|s|<=1}|D~| <= sum (1+e_i) A_i ; Jensen au point w (|w| = rho0) ou |D~| est maximal sur le cercle.
Nombre de zeros dans |s| <= q : n <= log(Kmax)/log(1/t), t = (q+rho0)/(1+q rho0). Multiplicite <= floor(n/2).
"""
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
        n = r[0]; nu = float(n.mid() + n.rad())
        if bestv is None or nu < bestv[0]:
            bestv = (nu, k, grid, r)
    return bestv

if __name__ == "__main__":
    a = sys.argv[1:]
    Rinv, s0inv = int(a[0]), int(a[1])
    N = int(a[2]) if len(a) > 2 else 30
    k = int(a[3]) if len(a) > 3 else 8
    G = int(a[4]) if len(a) > 4 else 512
    print(f"R = 1/{Rinv}, s0 = 1/{s0inv}, N = {N}, k = {k}, G = {G}")
    out, e, loc, ok = J.run_loc(Rinv, s0inv, N, k, G, verbose=False)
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
    nu, kk, grid, (n, K, t) = best(eu, qu)
    mult = math.floor(nu / 2)
    print(f"  rho0 = {kk}/{grid}, Kmax = {float(K.mid()):.6g}, t = {float(t.mid()):.6g}")
    print(f"  zeros of D~ in |s|<=q : n <= {nu:.6f}")
    print(f"  RESULT: total multiplicity of limit cycles meeting |z| <= 1/{s0inv} is <= {mult}")
    print("ALL CHECKS PASSED")
