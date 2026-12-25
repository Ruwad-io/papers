"""Independent recomputation of the focal values v_n of the quadratic focus
    z' = i z + A z^2 + b z zbar + C zbar^2,  A = a + i c, C = d + i e  (b real),
their exact decomposition v_n = g1 T1 + g2 T2 + g3 T3 with
    g1 = b c, g2 = b e (2a+b)(a-2b), g3 = b^2 e (2a+b)(b^2-d^2-e^2),
and the weighted l1 norms (weights 2,1,1,1/2,1/2 for a,b,c,d,e).

Written independently of verifier_trci_bautin.py: the recurrence is indexed by
(l, m) exponents of z^l w^m, the decomposition uses the explicit formulas of the
paper (difference in c, exact division, divided difference in a, substitution
a = 2b), and every decomposition is checked by multiplying back.
Output: tests/focal_norms.json  (norms as exact fractions).
"""
import json, sys, time
from fractions import Fraction as F
from sympy import QQ_I, QQ
from sympy.polys.rings import ring

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14   # largest even n
Rg, a, b, c, d, e = ring("a,b,c,d,e", QQ_I)
I = QQ_I(0, 1)
A = a + I * c
C = d + I * e
Abar = a - I * c
Cbar = d - I * e
# z' = A z^2 + b z w + C w^2 ;  w' = Abar w^2 + b z w + Cbar z^2

def setmode(mode):
    """mode 1: all variables; 2: c = 0; 3: c = 0 and a = 2b."""
    global zdot, wdot
    AA = a if mode == 2 else (2 * b if mode == 3 else A)
    AAbar = a if mode == 2 else (2 * b if mode == 3 else Abar)
    zdot = {(2, 0): AA, (1, 1): b, (0, 2): C}
    wdot = {(0, 2): AAbar, (1, 1): b, (2, 0): Cbar}


def lie(H):
    """Q H for H = {(l,m): coeff}."""
    out = {}
    for (l, m), h in H.items():
        if l:
            for (p, q), co in zdot.items():
                key = (l - 1 + p, m + q)
                out[key] = out.get(key, Rg.zero) + l * co * h
        if m:
            for (p, q), co in wdot.items():
                key = (l + p, m - 1 + q)
                out[key] = out.get(key, Rg.zero) + m * co * h
    return out


def focal_values(nmax):
    H = {(1, 1): Rg.one}
    v = {}
    j = 2
    while j < nmax + 1:
        QH = lie(H)            # degree j+1
        j += 1
        newH = {}
        for (l, m), coef in QH.items():
            if l == m:
                continue
            # J = i(z d/dz - w d/dw):  J z^l w^m = i(l-m) z^l w^m ;  J H_j = -QH + diag
            newH[(l, m)] = -coef * (QQ_I(0, -1)) / (l - m)   # -coef / (i (l-m))
        if j % 2 == 1:         # QH had degree j (even) -> diag coefficient is v_{j-1}
            pass
        diag = QH.get(((j) // 2, (j) // 2)) if j % 2 == 0 else None
        if diag is not None:
            v[j - 2] = diag
        H = newH
    return v


def realpoly(p):
    for mon, co in p.items():
        assert co.y == 0, ("non-real coefficient", mon, co)
    return p


def norm(p):
    s = F(0)
    for (i, jj, k, l, m), co in p.items():
        s += (abs(F(int(co.x.numerator), int(co.x.denominator))) +
              abs(F(int(co.y.numerator), int(co.y.denominator)))) * F(2) ** (i - l - m)
    return s


g1 = b * c
g2 = b * e * (2 * a + b) * (a - 2 * b)
g3 = b ** 2 * e * (2 * a + b) * (b * b - d * d - e * e)


def decompose_mode(p, mode, prev):
    """mode 3: p = v(2b,b,0,d,e) -> T3 ; mode 2: p = v(a,b,0,d,e) -> T2 (using T3);
    mode 1: full -> T1 (using T2, T3)."""
    if mode == 3:
        return p.exquo(5 * b ** 3 * e * (b * b - d * d - e * e))
    if mode == 2:
        U = p.exquo(b * e * (2 * a + b))
        T3 = prev[3]
        T2 = (U - U.compose(a, 2 * b)).exquo(a - 2 * b)
        assert U.compose(a, 2 * b) == b * (b * b - d * d - e * e) * T3
        assert g2 * T2 + g3 * T3 == p
        return T2
    T1 = (p - p.compose(c, Rg.zero)).exquo(b * c)
    assert g1 * T1 + g2 * prev[2] + g3 * prev[3] == p
    return T1


def decompose(p):
    p0 = p.compose(c, Rg.zero)
    diff = p - p0
    T1 = diff.exquo(b * c)
    U = p0.exquo(b * e * (2 * a + b))
    U0 = U.compose(a, 2 * b)
    T2 = (U - U0).exquo(a - 2 * b)
    T3 = U0.exquo(b * (b * b - d * d - e * e))
    assert g1 * T1 + g2 * T2 + g3 * T3 == p
    return T1, T2, T3


if __name__ == "__main__":
    t0 = time.time()
    limits = {3: NMAX, 2: max(2, NMAX - 8), 1: max(2, NMAX - 14)}
    T = {}
    full = {}
    for mode in (3, 2, 1):
        setmode(mode)
        v = focal_values(limits[mode])
        for n in sorted(v):
            p = realpoly(v[n])
            prev = {i: T.get((n, i)) for i in (2, 3)}
            T[(n, mode)] = decompose_mode(p, mode, prev)
            if mode == 1:
                full[n] = norm(p)
            print(f"mode {mode} n={n:2d} |T{mode}(v_n)| = {float(norm(T[(n, mode)])):.6g}"
                  f"   ({time.time()-t0:.1f}s)", flush=True)
            if n == 2 * mode:
                print(f"   leading T{mode}(v_{n}) =", T[(n, mode)])
    out = {f"{n},{i}": str(norm(t)) for (n, i), t in T.items()}
    out.update({f"{n},v": str(x) for n, x in full.items()})
    json.dump(out, open(__file__.replace("t1_focal_values.py", "focal_norms.json"), "w"), indent=1)
