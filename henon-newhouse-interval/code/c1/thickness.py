"""Fact (C1), second part: thickness of the thin Cantor set.

STATEMENT. Let K_2 be the set of complete orbits (x_t) in Q with x_t>0 for odd t. Its unstable leaves cross each
vertical line x=x_0, x_0 in WINDOW=[-0.086,-0.066], in a Cantor set. A leaf is given by the signs s_k of
x_{-2k}, k>=1, and its ordinate is Y=b x_{-1}. For every node w (a finite word of signs), every x_0 in WINDOW
and c=+,-:
    |Y(w c + +oo) - Y(w c - +oo)| >= THRESHOLD * |Y(w + - +oo) - Y(w - - +oo)|.
Left: a lower bound of the length of the child c. Right: an upper bound of the gap. No order of the leaves is
assumed.

METHOD.
1. Boxes by context (the R symbols on each side), mapped into themselves by x_t = s_t sqrt((1+b
   x_{t-1}-x_{t+1})/a); the orbits exist by the theorem of Schauder.
2. The same for the ratios rho_t=delta_t/delta_{t-1} of the differences of two orbits.
3. A tree over the symbols close to the node; the other symbols are unknown.
4. A factor for the common future of the four orbits.

ERROR TERMS. Ball arithmetic (python-flint, 80 bits). The constants of the common future are computed in
floating point and multiplied by 1.0000001 or more at each operation; the constant itself by 1.01.

USAGE.  thickness.py [THRESHOLD] [R]      default: 0.00834 4.  THRESHOLD=0.0084 must fail (negative test).
OUTPUT. The last line ends with "failures 0", the least lower bound that was found, and CERTIFIED.

c1.py, ../c12/c12.py and ../c12/speed.py import the boxes of this file.
"""

import itertools, math, sys, time, random
from flint import arb, ctx

ctx.prec = 80
a = arb(7) / 5
b = arb(3) / 10
P_ = __name__ == "__main__"
THRESHOLD = arb(sys.argv[1] if P_ and len(sys.argv) > 1 else "0.00834")
R = int(sys.argv[2]) if P_ and len(sys.argv) > 2 else 4
WINDOW = ("-0.086", "-0.066")
lo = lambda q: q.lower()
hi = lambda q: q.upper()


# the ball [l,h]
def I(l, h):
    l, h = arb(l), arb(h)
    return ((l + h) / 2).mid() + arb(0, 1) * ((h - l) / 2 + abs((l + h) / 2 - ((l + h) / 2).mid())).upper()


X0 = I(*WINDOW)


# intersection of two balls; keeps the smaller one of the two representations
def ov(p, q):
    l = max(lo(p), lo(q), key=float) if float(lo(p)) != float(lo(q)) else (lo(q) if bool(lo(q) >= lo(p)) else lo(p))
    h = min(hi(p), hi(q), key=float) if float(hi(p)) != float(hi(q)) else (hi(q) if bool(hi(q) <= hi(p)) else hi(p))
    if bool(l > h):
        raise ArithmeticError("empty")
    r = I(l, h)
    return r if bool(r.rad() < p.rad()) else p


# hull of a list of balls
def uni(L):
    r = L[0]
    for q in L[1:]:
        r = r.union(q)
    return r


# x_t from its two neighbours: s sqrt((1+b x_{t-1}-x_{t+1})/a)
def root(s, xm, xp):
    q = (1 + b * xm - xp) / a
    if not bool(lo(q) > 0):
        q = I(arb(0), hi(q))
    r = I(lo(q).sqrt(), hi(q).sqrt())
    return r if s > 0 else -r


# symbols: 1, -1, 2 = time 0, 3 = later than time 0. A context is written from the past to the future.
def futures(n):  # sequences of n symbols in the future
    out = [()]
    for _ in range(n):
        out = [f + (z,) for f in out for z in ((3,) if f and f[-1] in (2, 3) else (1, -1, 2))]
    return out


PASTS = {n: list(itertools.product((1, -1), repeat=n)) for n in range(0, R + 2)}
PC = [p + f for p in PASTS[R + 1] for f in futures(R)]  # contexts of an even time: length 2R+1, centre R
OC = [p + f for p in PASTS[R] for f in futures(R)]  # contexts of an odd time: length 2R, between R-1 and R


# possible symbols after the symbol s
def followers(s):
    return (3,) if s in (2, 3) else (1, -1, 2)


# new box of an even time
def f_even(c, O):
    return root(c[R], O[c[:-1]], O[c[1:]])


# new box of an odd time
def f_odd(c, E):
    xm = uni([E[(z,) + c] for z in (1, -1)])
    xp = X0 if c[R] == 2 else uni([E[c + (z,)] for z in followers(c[-1])])
    return root(1, xm, xp)


random.seed(5)


# approximate orbit with the signs s, in floating point: used only to choose the first boxes
def orbit_approx(s, x0, it=70):
    n = len(s)
    S = [0] + [1 if t % 2 else s[t // 2 - 1] for t in range(1, 2 * n + 1)]
    x = [x0] + [0.63 * S[t] for t in range(1, 2 * n + 1)] + [0.63]
    for _ in range(it):
        for t in range(1, 2 * n + 1):
            x[t] = S[t] * math.sqrt(max((1 + 0.3 * x[t + 1] - x[t - 1]) / 1.4, 0))
    return x


# first boxes, from samples of approximate orbits
def hulls():
    E = {}
    O = {}
    for c in PC:
        k0 = [i for i, z in enumerate(c) if z == 2]
        for rep in range(12):
            if k0:
                av = []
            else:
                av = [random.choice((1, -1)) for _ in range(5)] if rep > 3 else [(1, -1)[rep & 1]] * 5
            ps = [(1, -1)[rep >> 1 & 1]] * 6 if rep <= 3 else [random.choice((1, -1)) for _ in range(6)]
            word = [z for z in c if z in (1, -1)] + av  # past -> future
            s = (ps + word)[::-1]
            x = orbit_approx(s, (-0.086, -0.066)[rep % 2], 40)
            nf = len(av) + (sum(1 for z in c[R + 1 :] if z in (1, -1)))
            k = nf + 1  # the centre is the symbol number k, counted from time 0
            v = x[2 * k]
            h = E.setdefault(c, [v, v])
            h[0] = min(h[0], v)
            h[1] = max(h[1], v)
            v = x[2 * k + 1]
            q = c[:-1]
            h = O.setdefault(q, [v, v])
            h[0] = min(h[0], v)
            h[1] = max(h[1], v)
            if k == 1:
                q = c[1:]
                v = x[1]
                h = O.setdefault(q, [v, v])
                h[0] = min(h[0], v)
                h[1] = max(h[1], v)
    return E, O


t0 = time.time()
E0, O0 = hulls()
print(
    "contexts",
    len(PC),
    len(OC),
    "missing",
    sum(c not in O0 for c in OC),
    "time %.1f s" % (time.time() - t0),
    flush=True,
)
m = 1e-4
E = {c: I(v[0] - m, v[1] + m) for c, v in E0.items()}
O = {c: I(O0[c][0] - m, O0[c][1] + m) for c in OC}


# true if every box is mapped into itself
def test(E, O):
    return all(E[c].contains(f_even(c, O)) for c in PC) and all(O[c].contains(f_odd(c, E)) for c in OC)


def inflate(p, q, l):  # hull of p and q, enlarged by 60 % of the overflow
    if p.contains(q):
        return p
    A, B = float(lo(p)), float(hi(p))
    C, D = float(lo(q)), float(hi(q))
    l[0] = max(l[0], A - C, D - B)
    return I(A - 1.6 * max(A - C, 0) - 1e-9, B + 1.6 * max(D - B, 0) + 1e-9)


hist = []
for it in range(80):
    l = [0.0]
    E2 = {c: inflate(E[c], f_even(c, O), l) for c in PC}
    O = {c: inflate(O[c], f_odd(c, E), l) for c in OC}
    E = E2
    hist.append(l[0])
    if l[0] == 0.0 or l[0] > 0.05:
        break
print("overflows", "%.1e " * min(len(hist), 10) % tuple(hist[:10]), "... %.1e" % hist[-1], flush=True)
inv = test(E, O)
show = lambda t: print(
    t,
    "|even| [%.4f,%.4f]" % (min(float(lo(abs(v))) for v in E.values()), max(float(hi(abs(v))) for v in E.values())),
    "odd [%.4f,%.4f]" % (min(float(lo(v)) for v in O.values()), max(float(hi(v)) for v in O.values())),
    "time %.1f s" % (time.time() - t0),
    flush=True,
)
show(f"invariant {inv} after {it} rounds:")
assert inv
for _ in range(12):
    E = {c: ov(E[c], f_even(c, O)) for c in PC}
    O = {c: ov(O[c], f_odd(c, E)) for c in OC}
show("tightened:")


# the ratio rho at an odd time
def ro_odd(c, RE):
    r = arb(0) if c[R] == 2 else uni([RE[c + (z,)] for z in followers(c[-1])])
    return b / (2 * a * O[c] + r)


# the ratio rho at an even time
def ro_even(c, RO):
    return b / (2 * a * E[c] + RO[c[1:]])


RO = {c: b / (2 * a * O[c]) for c in OC}
RE = {c: ro_even(c, RO) for c in PC}
for it in range(60):
    nO = {c: ro_odd(c, RE) for c in OC}
    nE = {c: ro_even(c, RO) for c in PC}
    if all(RO[c].contains(nO[c]) for c in OC) and all(RE[c].contains(nE[c]) for c in PC):
        break
    RO = {c: RO[c].union(nO[c]) * (1 + arb(0, 1e-7)) for c in OC}
    RE = {c: RE[c].union(nE[c]) * (1 + arb(0, 1e-7)) for c in PC}
else:
    raise SystemExit("rho not invariant")
M = lambda v: float(hi(abs(v)))
Ko = max(map(M, RO.values()))
Ke = max(map(M, RE.values()))
rm = min(float(lo(abs(v))) for v in list(RO.values()) + list(RE.values()))
KK = max(max(M(RE[c] * RO[c[1:]]) for c in PC), max(M(RE[c] * RO[c[:-1]]) for c in PC))
print(
    "rho: rounds",
    it,
    "max odd %.4f even %.4f, product of two neighbours %.4f, min %.4f" % (Ko, Ke, KK, rm),
    "time %.1f s" % (time.time() - t0),
    flush=True,
)
G = KK * KK / 0.09
mm = max(Ko, Ke, 1.0)
g = mm * mm / 0.3
assert KK < 1 and G < 1
# Common future, j steps above the time tau: differences d_j<=d mm KK^{(j-1)/2}; e=|rho^P-rho^G| satisfies
# e_t<=(|rho rho'|/b)(2a d_t+e_{t+1}); two neighbouring factors give at most G, a single factor at most g.
r = math.sqrt(KK)
Ce = 2.8 * (mm / r) * g * (1 + g / math.sqrt(G)) / (1 - math.sqrt(G))
Cfut = 1.01 * Ce / (1 - r) / (rm - 0)
assert rm > 0
print("constant of the common future %.3g" % Cfut)
T = 6


# boxes for the orbit with the symbols w c u; ex: w is the whole future, else its future is unknown
def orbit(w, c, u, ex, X0=X0):
    s = list(w) + [c, u] + [1] * T
    n = len(s)

    def words(k):  # contexts of the even time -2k: past known, future s_{k-1},..,s_1, then unknown
        p = tuple(s[j - 1] if j <= n else 1 for j in range(k + R, k - 1, -1))
        f = tuple(s[j - 1] for j in range(k - 1, max(k - 1 - R, 0), -1))
        q = R - len(f)
        if q == 0:
            return [p + f]
        if ex:
            return [p + f + (2,) + (3,) * (q - 1)]
        return [p + f + z for z in futures(q)]

    X = [None] * (2 * n + 2)
    if ex:
        X[0] = X0
    else:
        p = tuple(s[j - 1] for j in range(R, 0, -1)) if n >= R else None
        X[0] = X0.union(uni([E[p + z] for z in futures(R + 1) if z[0] != 2]))
    for k in range(1, n + 1):
        L = words(k)
        X[2 * k] = uni([E[z] for z in L])
        X[2 * k - 1] = uni([O[z[1:]] for z in L])
    X[2 * n + 1] = O[(1,) * (2 * R)]
    for _ in range(8):
        for t in list(range(1, 2 * n + 1)) + list(range(2 * n, 0, -1)):
            X[t] = ov(X[t], root(1 if t % 2 else s[t // 2 - 1], X[t + 1], X[t - 1]))
    return X


REtop = uni(list(RE.values()) + [arb(0)])


def ratios(w, ex, win=X0):
    """Lower bound for the two ratios child/gap. At the common times -1..-(2n+1) the four orbits have the same symbols."""
    Y = {(c, u): orbit(w, c, u, ex, win) for c in (1, -1) for u in (1, -1)}
    n = len(w)
    p = tuple(w[j - 1] for j in range(R, 0, -1)) if n >= R else None
    r0 = arb(0) if ex else (uni([arb(0)] + [RE[p + z] for z in futures(R + 1) if z[0] != 2]) if p else REtop)
    B = 2 * n + 2  # time -B: first symbol that differs
    H = [uni([Y[k][t] for k in Y]) for t in range(B + 1)]
    # d[t] >= difference at -t between any two of the four orbits: d_t=|rho_t| d_{t-1}
    r = r0
    rh = [M(r0)]
    for t in range(1, B):
        r = b / (2 * a * H[t] + r)
        rh.append(M(r))
    d = [0.0] * (B + 1)
    d[B] = max(float(hi(abs(Y[k][B] - Y[l][B]))) for k in Y for l in Y)
    for t in range(B - 1, -1, -1):
        d[t] = rh[t] * d[t + 1] * 1.0000001

    # |difference of two orbits at time -2k| / |difference at time 0|, and the list of the ratios
    def D(P, Q, k):
        r = r0
        pr = arb(1)
        L = []
        for t in range(1, 2 * k):
            r = b / (a * (P[t] + Q[t]) + r)
            if t < B:
                L.append(r)
            else:
                pr *= abs(r)
        return abs(P[2 * k] - Q[2 * k]) * pr, L

    gp, LG = D(Y[1, -1], Y[-1, -1], n + 1)
    out = []
    for c in (1, -1):
        en, LP = D(Y[c, 1], Y[c, -1], n + 2)
        q = en / gp
        e = 0.0 if ex else min(Ce * d[0], 2 * M(r0))
        f = arb(1) if ex else 1 + arb(0, 1) * arb(min(math.expm1(min(Cfut * d[0], 50)), 0.999) * 1.0001)
        if not ex and Cfut * d[0] > 0.6:
            f = arb(0, 1) * 1 + 1  # not useful in this case: failure, the word is made longer
        for t in range(1, B):
            u, v = LP[t - 1], LG[t - 1]
            e = M(u) * M(v) / 0.3 * (2.8 * d[t] + e) * 1.0000001
            m = min(float(lo(abs(u))), float(lo(abs(v))))
            z = u / v if m > 0 else None
            w1 = 1 + arb(0, 1) * arb(e / m * 1.0000001) if m > 0 else None
            if m <= 0:
                return [arb(0), arb(0)]
            f *= w1 if float(w1.rad()) < float(z.rad()) else z
        out.append(q * f)
    return out


# the tree of the nodes: a node is closed when both ratios are above the threshold
def main():
    queue = [((), False, WINDOW, 0)]
    nb = closed = left = depth = shift = 0
    least = (9, None)
    while queue:
        w, ex, (l, h), k = queue.pop()
        nb += 1
        depth = max(depth, len(w))
        try:
            q = ratios(w, ex, I(l, h))
            good = all(bool(z > THRESHOLD) for z in q)
        except (ArithmeticError, ZeroDivisionError):
            q = []
            good = False
        if good:
            closed += 1
            least = min(
                least,
                (min(float(lo(z)) for z in q), ("".join("+" if z > 0 else "-" for z in w), ex)),
                key=lambda z: z[0],
            )
            continue
        if ex and k < 8:
            c = (arb(l) + arb(h)) / 2
            c = c.mid()
            queue += [(w, True, (l, c), k + 1), (w, True, (c, h), k + 1)]
            shift += 1
            continue
        if ex or len(w) >= 14:
            left += 1
            print("FAILURE", "".join("+" if z > 0 else "-" for z in w), ex, k, [z.str(6) for z in q], flush=True)
            if left > 3:
                break
            continue
        queue += [((1,) + w, False, WINDOW, 0), ((-1,) + w, False, WINDOW, 0), (w, True, WINDOW, 0)]
    print(
        "nodes",
        nb,
        "leaves",
        closed,
        "splits of x0",
        shift,
        "largest length",
        depth,
        "failures",
        left,
        "least lower bound %.6f at %s" % least,
        "THRESHOLD",
        THRESHOLD.str(5, radius=False),
        "CERTIFIED" if not left else "NOT DECIDED",
        "time %.0f s" % (time.time() - t0),
    )


if P_:
    main()
