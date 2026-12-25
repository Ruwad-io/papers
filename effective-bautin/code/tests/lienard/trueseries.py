"""Exact (rational + powers of 2*pi) computation of the Taylor coefficients of the displacement map
d(r0; a) = r(2pi; r0, a) - r0 of the Lienard system x' = y - F(x), y' = -x,  F = sum_k a_k x^k,
in polar coordinates x = r cos(phi), y = -r sin(phi):
    dr/dphi = f(r, phi) = - r c^2 G(r c) / (1 + s c G(r c)),   G(x) = F(x)/x,  c = cos phi, s = sin phi.
Series in r0 and in the a_k, truncated at grade alpha_1 + n <= G0 (n = power of r0).
Functions of phi are stored as dicts {(p, k): z} meaning z * phi^p * e^{i k phi}, z gaussian rational.
"""
from fractions import Fraction as Fr
from math import factorial

# gaussian rationals as tuples (re, im)
def cm(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def ca(a, b): return (a[0]+b[0], a[1]+b[1])
ZERO = (Fr(0), Fr(0))

def fmul(A, B):
    C = {}
    for (p, k), z in A.items():
        for (q, l), w in B.items():
            key = (p+q, k+l)
            v = cm(z, w)
            if key in C: C[key] = ca(C[key], v)
            else: C[key] = v
    return {k: v for k, v in C.items() if v != ZERO}

def fadd(A, B):
    C = dict(A)
    for k, v in B.items():
        C[k] = ca(C[k], v) if k in C else v
    return {k: v for k, v in C.items() if v != ZERO}

def fscale(A, z): return {k: cm(v, z) for k, v in A.items()}

def finteg(A):
    """int_0^phi"""
    C = {}
    def acc(key, v):
        C[key] = ca(C[key], v) if key in C else v
    for (p, k), z in A.items():
        if k == 0:
            acc((p+1, 0), (z[0]/(p+1), z[1]/(p+1)))
        else:
            # int_0^phi t^p e^{ikt} dt = sum_{j=0}^p (-1)^j p!/(p-j)! phi^{p-j} e^{ik phi}/(ik)^{j+1} - (-1)^p p!/(ik)^{p+1}
            ik = (Fr(0), Fr(k))
            def inv(w):  # 1/w
                d = w[0]*w[0]+w[1]*w[1]
                return (w[0]/d, -w[1]/d)
            invik = inv(ik)
            pw = invik
            for j in range(p+1):
                coef = Fr((-1)**j * factorial(p), factorial(p-j))
                acc((p-j, k), cm(z, (pw[0]*coef, pw[1]*coef)))
                if j < p: pw = cm(pw, invik)
            pw2 = (Fr(1), Fr(0))
            for _ in range(p+1): pw2 = cm(pw2, invik)
            coef = Fr(-(-1)**p * factorial(p))
            acc((0, 0), cm(z, (pw2[0]*coef, pw2[1]*coef)))
    return {k: v for k, v in C.items() if v != ZERO}

C1 = {(0, 1): (Fr(1, 2), Fr(0)), (0, -1): (Fr(1, 2), Fr(0))}          # cos
S1 = {(0, 1): (Fr(0), Fr(-1, 2)), (0, -1): (Fr(0), Fr(1, 2))}         # sin
ONE = {(0, 0): (Fr(1), Fr(0))}

def fpow(A, n):
    R = ONE
    for _ in range(n): R = fmul(R, A)
    return R

# multivariate series: dict key (alpha tuple len K, n) -> phifunc ; grade = alpha[0] + n
def grade(key): return key[0][0] + key[1]

def smul(X, Y, G0):
    Z = {}
    for kx, fx in X.items():
        gx = grade(kx)
        for ky, fy in Y.items():
            if gx + grade(ky) > G0: continue
            key = (tuple(a+b for a, b in zip(kx[0], ky[0])), kx[1]+ky[1])
            v = fmul(fx, fy)
            Z[key] = fadd(Z[key], v) if key in Z else v
    return {k: v for k, v in Z.items() if v}

def sadd(X, Y):
    Z = dict(X)
    for k, v in Y.items():
        Z[k] = fadd(Z[k], v) if k in Z else v
    return {k: v for k, v in Z.items() if v}

def rhs_series(K, G0):
    """f(r,phi) as series: key (alpha, n) -> trig poly, for F with coefficients a_1..a_K."""
    # G(rc) = sum_i a_i r^{i-1} c^{i-1}; Q = sum_k (-sc)^k G^{k+1}; f = - r c^2 Q
    def unit(i):
        al = [0]*K; al[i-1] = 1
        return tuple(al)
    Gs = {}
    for i in range(1, K+1):
        if (1 if i == 1 else 0) + (i-1) + 1 > G0 + 1: continue
        Gs[(unit(i), i-1)] = fpow(C1, i-1)
    sc = fmul(S1, C1)
    msc = fscale(sc, (Fr(-1), Fr(0)))
    # grade of term in f: alpha_1 + n where n counts total r power (incl. leading r)
    Q = {}; P = {((0,)*K, 0): ONE}
    for k in range(0, G0+1):
        P = smul(P, Gs, G0)    # G^{k+1}  (grade counted with n = r-power, leading r added later)
        if not P: break
        term = {key: fmul(v, fpow(msc, k)) for key, v in P.items()}
        Q = sadd(Q, term)
    c2 = fpow(C1, 2)
    f = {}
    for (al, n), v in Q.items():
        key = (al, n+1)
        if grade(key) <= G0:
            f[key] = fscale(fmul(v, c2), (Fr(-1), Fr(0)))
    return f

def solve(K, G0, verbose=False):
    f = rhs_series(K, G0)
    zero_al = (0,)*K
    r0 = {(zero_al, 1): ONE}
    r = dict(r0)
    # powers of r needed: n up to G0
    for it in range(G0):
        pows = {1: r}
        maxn = max(n for (_, n) in f)
        for n in range(2, maxn+1):
            pows[n] = smul(pows[n-1], r, G0)
        comp = {}
        for (al, n), T in f.items():
            base = {(al, 0): T}
            comp = sadd(comp, smul(base, pows[n], G0))
        new = dict(r0)
        for key, v in comp.items():
            new = sadd(new, {key: finteg(v)})
        if verbose: print('iter', it, len(new))
        if new == r: break
        r = new
    return r

def at_2pi(phifunc):
    """value at phi=2pi as polynomial in pi: dict p -> rational (coefficient of pi^p)"""
    out = {}
    for (p, k), z in phifunc.items():
        # phi^p e^{ik 2pi} = (2pi)^p
        out[p] = out.get(p, (Fr(0), Fr(0)))
        out[p] = ca(out[p], (z[0]*2**p, z[1]*2**p))
    for p, z in out.items():
        assert z[1] == 0, ('imaginary part', p, z)
    return {p: z[0] for p, z in out.items() if z[0] != 0}

def displacement(K, G0, verbose=False):
    r = solve(K, G0, verbose)
    d = {}
    for key, v in r.items():
        val = at_2pi(v)
        if key == ((0,)*K, 1):
            val = {p: c - (1 if p == 0 else 0) for p, c in val.items()}
            val = {p: c for p, c in val.items() if c != 0}
        if val: d[key] = val
    return d
