"""Exact jets of the g_i-components Phi_i(r) = sum_n T_i(v_n) r^n W_n(r) (K-style decomposition).
phi[i][j] = coefficient of r^(2i+j) divided by alpha_i, as polynomial in (a,b,c,d,e,pi), j=0..k."""
import flint, sys, pickle
from fractions import Fraction as Fr
from tseries import Engine
fq = flint.fmpq
ALPHA = {1: fq(-2), 2: fq(-2, 3), 3: fq(-5, 4)}

def lyap_polys(fam, nmax):
    """recompute v_n and T_i(v_n) in family fam (small nmax); return dict n -> T poly as dict over (a,b,c,d,e) exps"""
    names = {"full": ("a", "b", "c", "d", "e"), "c0": ("a", "b", "d", "e"), "res": ("b", "d", "e")}[fam]
    ctx = flint.fmpq_mpoly_ctx.get(names, 'lex')
    G = dict(zip(names, ctx.gens())); Z = ctx.from_dict({})
    b, d, e = G["b"], G["d"], G["e"]; a = G.get("a", 2 * b); c = G.get("c", Z)
    def cmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    zdot = {2: (a, c), 1: (b, Z), 0: (d, e)}; wdot = {0: (a, -c), 1: (b, Z), 2: (d, -e)}
    H = {1: (ctx.from_dict({(0,) * len(names): 1}), Z)}
    out = {}
    for j in range(2, nmax + 2):
        Q = {}
        for l in range(j + 2):
            acc = (Z, Z)
            for k in range(3):
                lp = l + 1 - k
                if lp in H and lp > 0:
                    t = cmul(zdot[k], H[lp]); acc = (acc[0] + t[0] * lp, acc[1] + t[1] * lp)
                lp = l - k
                if lp in H and j - lp > 0:
                    t = cmul(wdot[k], H[lp]); acc = (acc[0] + t[0] * (j - lp), acc[1] + t[1] * (j - lp))
            Q[l] = acc
        if (j + 1) % 2 == 0:
            n = j - 1
            v = Q[(j + 1) // 2]; assert v[1].is_zero(); p = v[0]
            if fam == "res":
                T, r = divmod(p, 5 * b ** 3 * e * (b * b - d * d - e * e))
            elif fam == "c0":
                U, r = divmod(p, b * e * (2 * a + b)); assert r.is_zero()
                U0 = U.compose(*[(2 * b if nm == "a" else G[nm]) for nm in names])
                T, r = divmod(U - U0, a - 2 * b)
            else:
                p0 = p.compose(*[(Z if nm == "c" else G[nm]) for nm in names])
                T, r = divmod(p - p0, b * c)
            assert r.is_zero()
            # map exps to (a,b,c,d,e)
            dd = {}
            for mon, co in T.terms():
                ex = dict(zip(names, [int(x) for x in mon]))
                dd[tuple(ex.get(nm, 0) for nm in "abcde")] = co
            out[n] = dd
        H = {l: (x[1] * fq(-1, 2 * l - j - 1), x[0] * fq(1, 2 * l - j - 1)) for l, x in Q.items() if 2 * l != j + 1}
    return out

def compute(k):
    en = Engine("full")
    actx = en.actx      # vars a,b,c,d,e,pi
    rho = en.rho_series(k)
    ms = list(range(4, 6 + k + 3, 2))
    W = en.weights(rho, ms, k)
    T = {1: lyap_polys("full", 2 + k), 2: lyap_polys("c0", 4 + k), 3: lyap_polys("res", 6 + k)}
    def lift(dd):
        return actx.from_dict({ex + (0,): co for ex, co in dd.items()}) if dd else actx.from_dict({})
    phi = {}
    for i in (1, 2, 3):
        phi[i] = []
        for j in range(k + 1):
            acc = actx.from_dict({})
            for n in range(2 * i, 2 * i + j + 1, 2):
                if n in T[i] and T[i][n]:
                    acc = acc + lift(T[i][n]) * W[n + 2][2 * i + j - n][0]
            phi[i].append(acc * (1 / ALPHA[i]))
        assert phi[i][0] == actx.from_dict({(0,) * 6: 1}), phi[i][0]
    return phi, W, rho, en

if __name__ == "__main__":
    k = int(sys.argv[1])
    phi, W, rho, en = compute(k)
    pickle.dump({i: [str(p) for p in phi[i]] for i in phi}, open(f"jets_{k}.pkl", "wb"))
    for i in (1, 2, 3):
        for j in range(min(k + 1, 3)):
            print(i, j, str(phi[i][j])[:200])
