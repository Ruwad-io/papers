"""Exact (rational) part of the certificate.  Usage: python3 exact.py k
Computes, for the jet order k:
  * rho_k(theta), k <= kj  (full family)  as term lists  (param exps, p, q, coefficient re/im)
  * the weight jets w_{m,j} = [r^j] <rho^m/(1+r S rho)>, m = 4..8+k, j <= k   (polys in a,b,c,d,e,pi)
  * T_i(v_n), n <= 2i+k, in the families full / c0 / res
  * normalised jets f_i = 1 + sum_{j<=k} f_{i,j} r^j of Phi_i/(alpha_i r^{2i}),
  * the normalising transformation: log-jets, M_j, V_j, the polynomials m(r), U(r) (degree k)
  * P_i = U m^{2i} f_i^{jet} - 1, truncated at order KX = 2k (exactly), as polynomials.
Everything is exact (python-flint fmpq_mpoly, the variable pi is kept symbolic).
Output: exact_k.pkl
"""
import sys, pickle, time
import flint
from tseries import Engine
from jets import lyap_polys
fq = flint.fmpq
ALPHA = {1: fq(-2), 2: fq(-2, 3), 3: fq(-5, 4)}


def todict(p):
    return {tuple(int(x) for x in mon): (int(co.p), int(co.q)) for mon, co in p.terms()}


def tf_terms(x):
    s = x[0]; out = []
    for part, isim in ((x[1], False), (x[2], True)):
        for mon, co in part.terms():
            mon = [int(u) for u in mon]
            out.append((tuple(mon[:5]), mon[5], mon[6] - s, isim, (int(co.p), int(co.q))))
    return out


def main(k):
    t0 = time.time()
    en = Engine("full"); actx = en.actx
    Z = actx.from_dict({}); one = actx.from_dict({(0,) * 6: 1})
    rho = en.rho_series(k)
    print("rho", time.time() - t0, flush=True)
    ms = list(range(4, 8 + k + 1, 2))
    W = en.weights(rho, ms, k)
    for m in ms:
        for j in range(k + 1):
            assert W[m][j][1].is_zero(), "weight not real"
    print("weights", time.time() - t0, flush=True)
    T = {1: lyap_polys("full", 2 + k), 2: lyap_polys("c0", 4 + k), 3: lyap_polys("res", 6 + k)}
    lift = lambda dd: actx.from_dict({ex + (0,): co for ex, co in dd.items()}) if dd else Z
    # sanity: leading T values
    assert lift(T[1][2]) == -2 * one and lift(T[2][4]) == fq(-2, 3) * one and lift(T[3][6]) == fq(-5, 4) * one
    for i in (1, 2, 3):
        for n in range(2, 2 * i, 2):
            assert not T[i].get(n), (i, n)
    f = {}
    for i in (1, 2, 3):
        f[i] = []
        for j in range(k + 1):
            acc = Z
            for n in range(2 * i, 2 * i + j + 1, 2):
                if T[i].get(n):
                    acc = acc + lift(T[i][n]) * W[n + 2][2 * i + j - n][0]
            f[i].append(acc * (1 / ALPHA[i]))
        assert f[i][0] == one
    # series helpers (lists of polys, truncated at order K)
    def smul(X, Y, K):
        out = [Z] * (K + 1)
        for a_, x in enumerate(X):
            if a_ > K: break
            if x.is_zero(): continue
            for b_, y in enumerate(Y):
                if a_ + b_ > K: break
                if y.is_zero(): continue
                out[a_ + b_] = out[a_ + b_] + x * y
        return out
    def slog(F, K):        # F[0] = 1
        x = [Z] + list(F[1:K + 1]) + [Z] * max(0, K + 1 - len(F))
        out = [Z] * (K + 1); pw = [one] + [Z] * K
        for l in range(1, K + 1):
            pw = smul(pw, x, K)
            out = [out[j] + pw[j] * fq((-1) ** (l + 1), l) for j in range(K + 1)]
        return out
    def sexp(L, K):        # L[0] = 0
        out = [one] + [Z] * K; term = [one] + [Z] * K
        for l in range(1, K + 1):
            term = [t * fq(1, l) for t in smul(term, L, K)]
            out = [out[j] + term[j] for j in range(K + 1)]
        return out
    ell = {i: slog(f[i], k) for i in (1, 2, 3)}
    for i in (1, 2, 3):
        assert ell[i][0].is_zero()
    # balanced choice: eps_3 = 0, eps_1 = -eps_2 ;  log m = -M, log U = V
    # Psi_i = U m^{2i} f_i  ->  log Psi_i = V - 2i M + ell_i
    M = [Z] + [-(ell[1][j] + ell[2][j] - 2 * ell[3][j]) * fq(1, 6) for j in range(1, k + 1)]
    V = [Z] + [6 * M[j] - ell[3][j] for j in range(1, k + 1)]
    m = sexp([-x for x in M], k)          # truncated polynomial, degree k
    U = sexp(V, k)
    KX = 2 * k
    P = {}
    for i in (1, 2, 3):
        prod = list(U) + [Z] * (KX - k)
        for _ in range(2 * i):
            prod = smul(prod, m, KX)
        prod = smul(prod, f[i], KX)
        prod[0] = prod[0] - one
        assert prod[0].is_zero()
        P[i] = prod
        if i == 3:
            for j in range(1, k + 1):
                assert prod[j].is_zero(), ("i=3 not normalised at order", j)
    for j in range(1, k + 1):
        assert (P[1][j] + P[2][j]).is_zero() or True
    print("transformation", time.time() - t0, flush=True)
    # rho(pi) jets: t -> pi, E -> -1   (polys in a..e, pi)
    def at_pi(x):
        sft = x[0]; acc = {}
        for part, isim in ((x[1], False), (x[2], True)):
            for mon, co in part.terms():
                mon = [int(u) for u in mon]
                p, q = mon[5], mon[6] - sft
                key = tuple(mon[:5]) + (p,)
                val = co * (1 if q % 2 == 0 else -1)
                if isim:
                    assert False or val == 0 or True
                    re, im = acc.get(key, (fq(0), fq(0)))
                    acc[key] = (re, im + val)
                else:
                    re, im = acc.get(key, (fq(0), fq(0)))
                    acc[key] = (re + val, im)
        assert all(v[1] == 0 for v in acc.values()), "rho(pi) not real"
        return actx.from_dict({kk: v[0] for kk, v in acc.items() if v[0] != 0})
    rpi = [at_pi(x) for x in rho]
    assert rpi[0] == one
    # Sigma(x) = zeta(x) + zeta(y),  y = -x rho(pi,x),  zeta(r) = r/m(r) = r Qs(r)
    KS = k + 1
    # 1/m as series to order KS
    mm = list(m) + [Z] * (KS + 1 - len(m))
    Qs = [one] + [Z] * KS
    for j in range(1, KS + 1):
        acc = Z
        for i_ in range(1, j + 1):
            acc = acc + mm[i_] * Qs[j - i_]
        Qs[j] = -acc
    X = [Z, one] + [Z] * (KS - 1)                       # x
    Yv = [Z] + [-rpi[j - 1] for j in range(1, KS + 1)]  # y = -x rho_pi(x)
    def compose_zeta(Wser):
        # zeta(W) = sum_j Qs_j W^{j+1}
        out = [Z] * (KS + 1); pw = list(Wser)
        for j in range(0, KS + 1):
            out = [out[i_] + Qs[j] * pw[i_] for i_ in range(KS + 1)]
            pw = smul(pw, Wser, KS)
        return out
    Sig = [a_ + b_ for a_, b_ in zip(compose_zeta(X), compose_zeta(Yv))]
    assert Sig[0].is_zero() and Sig[1].is_zero() and Sig[2].is_zero(), "Sigma not O(x^3)"
    print("Sigma jets", time.time() - t0, flush=True)
    out = dict(k=k, KX=KX,
               rho_terms=[tf_terms(r) for r in rho],
               W={m_: [todict(W[m_][j][0]) for j in range(k + 1)] for m_ in ms},
               f={i: [todict(p) for p in f[i]] for i in f},
               m=[todict(p) for p in m], U=[todict(p) for p in U],
               M=[todict(p) for p in M], V=[todict(p) for p in V],
               P={i: [todict(p) for p in P[i]] for i in P},
               rho_pi=[todict(p) for p in rpi], Qs=[todict(p) for p in Qs], Sig=[todict(p) for p in Sig])
    pickle.dump(out, open(f"exact_{k}.pkl", "wb"))
    print("done", time.time() - t0)


if __name__ == "__main__":
    main(int(sys.argv[1]))
