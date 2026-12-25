"""Exact Lyapunov recursion (python-flint, exact rationals) for the three families
   full : z' = i z + A z^2 + b z w + C w^2, A=a+ic, C=d+ie          (vars a,b,c,d,e)
   c0   : same with c=0                                              (vars a,b,d,e)
   res  : same with c=0, a=2b                                        (vars b,d,e)
Outputs (pickled): for each family and n: norms of v_n and T_i(v_n) (i=1 full, i=2 c0,
i=3 res), the polynomials T_i(v_n), and exact norms of the coefficients of H_j and Q H_j.
Norm = weighted l1 norm with weights a:2, b:1, c:1, d:1/2, e:1/2; a complex coefficient
counts |Re|+|Im|.
Usage: python3 lyap.py family NMAX
"""
import sys, time, pickle
from fractions import Fraction as Fr
import flint
fq = flint.fmpq

FAM = sys.argv[1]; NMAX = int(sys.argv[2])
names = {"full": ("a", "b", "c", "d", "e"), "c0": ("a", "b", "d", "e"), "res": ("b", "d", "e")}[FAM]
ctx = flint.fmpq_mpoly_ctx.get(names, 'lex')
G = dict(zip(names, ctx.gens()))
zero = ctx.from_dict({})
b = G["b"]; d = G["d"]; e = G["e"]
a = G.get("a", 2 * b)
c = G.get("c", zero)
W = {"a": Fr(2), "b": Fr(1), "c": Fr(1), "d": Fr(1, 2), "e": Fr(1, 2)}
wts = [W[nm] for nm in names]

SCALE = [G[nm] * fq(wts[k].numerator, wts[k].denominator) for k, nm in enumerate(names)]
def norm(p):
    """weighted l1 norm, exact"""
    if p.is_zero():
        return Fr(0)
    q = p.compose(*SCALE)
    s = fq(0)
    for co in q.coeffs():
        s += abs(co)
    return Fr(int(s.p), int(s.q))

def cnorm(x):  # complex pair
    return norm(x[0]) + norm(x[1])

# complex numbers as pairs (re, im) of polynomials
def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def cadd(x, y):
    return (x[0] + y[0], x[1] + y[1])
def cscale(x, s):
    return (x[0] * s, x[1] * s)

A = (a, c); Ab = (a, -c); B = (b, zero); Cc = (d, e); Cb = (d, -e)
zdot = {2: A, 1: B, 0: Cc}      # coefficient attached to k (see K, Lemma 3.2)
wdot = {0: Ab, 1: B, 2: Cb}

def QH(H, j):
    """H: dict l -> complex coefficient of z^l w^(j-l). Return dict for Q H (degree j+1)."""
    out = {}
    for l in range(j + 2):
        acc = (zero, zero)
        for k in range(3):
            lp = l + 1 - k
            if 0 <= lp <= j and lp in H and lp > 0:
                acc = cadd(acc, cscale(cmul(zdot[k], H[lp]), lp))
            lp = l - k
            if 0 <= lp <= j and lp in H and j - lp > 0:
                acc = cadd(acc, cscale(cmul(wdot[k], H[lp]), j - lp))
        if not (acc[0].is_zero() and acc[1].is_zero()):
            out[l] = acc
    return out

g1 = b * c
g2 = b * e * (2 * a + b) * (a - 2 * b)
g3 = b ** 2 * e * (2 * a + b) * (b * b - d * d - e * e)

def T_of(p):
    if FAM == "res":
        q, r = divmod(p, 5 * b ** 3 * e * (b * b - d * d - e * e))
        assert r.is_zero()
        return q
    if FAM == "c0":
        U, r = divmod(p, b * e * (2 * a + b)); assert r.is_zero()
        U0 = U.compose(*[(2 * b if nm == "a" else G[nm]) for nm in names])
        T2, r = divmod(U - U0, a - 2 * b); assert r.is_zero()
        T3, r = divmod(U0, b * (b * b - d * d - e * e)); assert r.is_zero()
        assert g2 * T2 + g3 * T3 == p
        return T2
    p0 = p.compose(*[(zero if nm == "c" else G[nm]) for nm in names])
    T1, r = divmod(p - p0, b * c); assert r.is_zero()
    return T1

t0 = time.time()
H = {1: (ctx.from_dict({(0,) * len(names): 1}), zero)}
res = {"v": {}, "T": {}, "Tpoly": {}, "Hn": {}, "Hvec": {}, "QHn": {}, "QHvec": {}}
res["Hn"][2] = Fr(1); res["Hvec"][2] = {1: Fr(1)}
j = 2
while j <= NMAX:
    Q = QH(H, j)
    qv = {l: cnorm(x) for l, x in Q.items()}
    res["QHvec"][j] = qv; res["QHn"][j] = sum(qv.values())
    if (j + 1) % 2 == 0:
        n = j - 1
        v = Q.get((j + 1) // 2)
        if v is not None:
            assert v[1].is_zero(), "v_n not real"
            p = v[0]
            res["v"][n] = norm(p)
            if p.is_zero():
                res["T"][n] = Fr(0); res["Tpoly"][n] = "0"
            else:
                Tp = T_of(p)
                res["T"][n] = norm(Tp); res["Tpoly"][n] = str(Tp)
            print(f"{FAM} n={n} |v|={float(res['v'][n]):.4e} |T|={float(res['T'][n]):.4e}  t={time.time()-t0:.1f}", flush=True)
    # H_{j+1}
    newH = {}
    for l, x in Q.items():
        if 2 * l == j + 1:
            continue
        m = 2 * l - j - 1
        # h = -x/(i m) = i x / m  -> (re, im) = (-x_im/m, x_re/m)
        newH[l] = (x[1] * fq(-1, m), x[0] * fq(1, m))
    H = newH
    j += 1
    hv = {l: cnorm(x) for l, x in H.items()}
    res["Hvec"][j] = hv; res["Hn"][j] = sum(hv.values())
pickle.dump(res, open(f"lyap_{FAM}_{NMAX}.pkl", "wb"))
print("done", time.time() - t0)
