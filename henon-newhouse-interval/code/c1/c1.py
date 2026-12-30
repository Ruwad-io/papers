#!/usr/bin/env python3
"""Fact (C1), first and third part, in ball arithmetic (python-flint).

STATEMENT. K_2 is the set of complete orbits (x_t) in Q with x_t>0 for odd t.
1. |x_t| >= 0.155 on K_2.
2. For each sequence of signs of the x_t, t even, there is one orbit and only one, and it stays in Q (full
   shift).
3. The unstable slopes m and the stable directions are invariant and separated; the products of the stretches
   show that K_2 is a hyperbolic set of F^2.
4. For two leaves phi, psi of K_2 over x_0 in [-0.086,-0.066]: |d/dx ln|phi-psi|| <= 300 (the printed bound is
   smaller).

METHOD. Boxes by context, i.e. by the signs at the R2=6 even times before and after; fixed points of interval
maps on these boxes; for part 4 the boxes of thickness.py.

ERROR TERMS. Ball arithmetic; bounds that are kept as floats are multiplied by 1+1e-12.

USAGE.  c1.py [key=value ...]     xmin (0.155), dlog (300): required bounds; rounds (40).
        Negative tests: xmin=0.17 and dlog=20 must fail.
OUTPUT. One line "yes ..." or "NO ..." for each inequality, and "C1 (REST) CERTIFIED".
"""

import sys, itertools, math

sys.argv, ARG = sys.argv[:1], sys.argv[1:]
OPT = dict(xmin="0.155", dlog="300", rounds="40")
for z in ARG:
    k, v = z.split("=")
    assert k in OPT, k
    OPT[k] = v
    print("parameter changed:", z)
from thickness import *

EC = [0]
check = lambda c, t: (print("yes " if c else "NO  ", t), EC.__setitem__(0, EC[0] + (not c)))
f4 = lambda z: "%.4f" % float(z)
mag = lambda v: float(hi(abs(v)))


def mig(v):  # lower bound of |v|, always >0: otherwise the computation stops
    z = float(lo(abs(v)))
    assert z > 0 and math.isfinite(z), ("box that contains 0", v)
    return z


# ---- 1. Contexts without time 0 (symbols 1,-1 only): outer boxes, decreasing, starting from |x|<=1.33
R2 = 6
S = lambda n: list(itertools.product((1, -1), repeat=n))
# context of an even time: length 2*R2+1, centre R2; of an odd time: length 2*R2, between R2-1 and R2
P0 = S(2 * R2 + 1)
I0 = S(2 * R2)
A = {c: I("0", "1.33") if c[R2] > 0 else I("-1.33", "0") for c in P0}
B = {c: I("0", "1.33") for c in I0}


# x_t from its two neighbours
def root_box(s, xm, xp):
    q = (1 + b * xm - xp) / a
    h = hi(q)
    if bool(h < 0):
        return None  # context without any orbit
    l = lo(q)
    r = I(l.sqrt() if bool(l > 0) else arb(0), h.sqrt())
    return r if s > 0 else -r


# one round of the outer boxes
def capture(A, B):
    nA = {}
    nB = {}
    for c in P0:
        z = root_box(c[R2], B[c[:-1]], B[c[1:]])
        nA[c] = ov(A[c], z)
    for c in I0:
        z = root_box(1, A[(1,) + c].union(A[(-1,) + c]), nA[c + (1,)].union(nA[c + (-1,)]))
        nB[c] = ov(B[c], z)
    return nA, nB


for it in range(int(OPT["rounds"])):
    A, B = capture(A, B)
mp_, Mp, mi_, Mi = (
    min(map(mig, A.values())),
    max(map(mag, A.values())),
    min(map(mig, B.values())),
    max(map(mag, B.values())),
)
print("outer boxes (all of K2): |even| [%.5f,%.5f] odd [%.5f,%.5f]" % (mp_, Mp, mi_, Mi))
check(min(mp_, mi_) >= float(OPT["xmin"]), "|x_k|>=%s on K2: %.5f" % (OPT["xmin"], min(mp_, mi_)))
# Existence: the boxes E,O of thickness.py, for the contexts without time 0, are mapped into themselves (compact
# convex set, product topology: Schauder)
words2 = lambda n: list(itertools.product((1, -1), repeat=n))


# true if q is contained in p, up to e
def inside(p, q, e=1e-12):
    return float(lo(p)) <= float(lo(q)) + e and float(hi(q)) <= float(hi(p)) + e


INV = inv
inv = (
    INV
    and all(inside(E[c], root(c[R], O[c[:-1]], O[c[1:]])) for c in words2(2 * R + 1))
    and all(
        inside(O[c], root(1, E[(1,) + c].union(E[(-1,) + c]), E[c + (1,)].union(E[c + (-1,)])))
        for c in words2(2 * R)
    )
)
check(inv, "one orbit for each sequence of signs: boxes of thickness.py mapped into themselves")
# these orbits are in Q: (x_t, 0.3 x_{t-1}) is on the right side of the four edges, context by context
QS = [QQ for QQ in (("-1.33", "0.42"), ("1.32", "0.133"), ("1.245", "-0.14"), ("-1.06", "-0.5"))]
mq = 9.0


# distance to the closest edge of Q, positive inside
def side_of_Q(X, Y):
    r = 9.0
    for i in range(4):
        (p, q), (u, v) = [tuple(map(arb, z)) for z in (QS[i], QS[(i + 1) % 4])]
        r = min(r, float(lo((X - p) * (v - q) - (Y - q) * (u - p)) / ((u - p) ** 2 + (v - q) ** 2).sqrt()))
    return r


mq = min(
    min(side_of_Q(A[c], b * B[c[:-1]]) for c in P0),
    min(side_of_Q(B[c], b * A[(z,) + c]) for c in I0 for z in (1, -1)),
)
check(mq > 0, "these orbits stay in Q, at a distance >= %.4f from its boundary" % mq)


# ---- 2 and 3. Slopes. Unstable m_t=dy/dx: m_{t+1}=0.3/(m_t-2.8x_t). Stable, inverse r_t=dx_t/dx_{t-1}:
# r_t=0.3/(2.8x_t+r_{t+1}), because dx_{t+1}=-2.8x_t dx_t+0.3 dx_{t-1}
# inflates the boxes U until step_map(U) is inside U
def fixed_point(init, step_map, what):
    U = init()
    for it in range(300):
        V = step_map(U)
        if all(U[k].contains(V[k]) for k in V):
            for _ in range(15):
                U = step_map(U)  # image of the boxes: still invariant, and thinner
            return U
        U = {k: U[k].union(V[k]) * (1 + arb(0, 1e-7)) for k in V}
    raise SystemExit("NO   " + what + ": not invariant")


un = lambda f, L: uni([f(z) for z in L])
pm = (1, -1)


# m at the even times (key: context of an even time) and at the odd times
# one step for the unstable slopes
def step_m(U):
    V = {}
    for c in P0:
        V["p", c] = b / (U["i", c[:-1]] - 2 * a * B[c[:-1]])  # preceding odd time: context c[:-1]
    for c in I0:
        V["i", c] = un(
            lambda z: b / (U["p", (z,) + c] - 2 * a * A[(z,) + c]), pm
        )  # preceding even time: (z,)+c, centre R2
    return V


ini = lambda f: lambda: {**{("p", c): f(("p", c)) for c in P0}, **{("i", c): f(("i", c)) for c in I0}}
MU = fixed_point(ini(lambda k: arb(0)), step_m, "unstable slopes")


# stable: r_t=dx_t/dx_{t-1}=0.3/(2.8x_t+r_{t+1})
# one step for the stable directions
def step_r(U):
    V = {}
    for c in P0:
        V["p", c] = b / (2 * a * A[c] + U["i", c[1:]])
    for c in I0:
        V["i", c] = un(lambda z: b / (2 * a * B[c] + U["p", c + (z,)]), pm)
    return V


RS = fixed_point(ini(lambda k: arb(0)), step_r, "stable directions")
# along the unstable direction dx_{t+1}/dx_t=m_t-2.8x_t; along the stable one dx_t/dx_{t-1}=r_t; slope of the stable
# one at t: 0.3 dx_{t-1}/dx_t=0.3/r_t
Lp = {c: -math.log(mag(1 / (MU["p", c] - 2 * a * A[c]))) for c in P0}
Li = {c: -math.log(mag(1 / (MU["i", c] - 2 * a * B[c]))) for c in I0}
Sp = {c: -math.log(mag(RS["p", c])) for c in P0}
Si = {c: -math.log(mag(RS["i", c])) for c in I0}


def cumulative(
    P, Q, n
):  # minimum over all paths of n periods (2 steps) of the sum of the logarithms, prefixes included
    W = {c: 0.0 for c in P0}
    worst = []
    for _ in range(n):
        X = {c: P[c] + W[c] for c in P0}
        Y = {c: Q[c] + min(X[c + (z,)] for z in pm) for c in I0}
        W = {c: Y[c[1:]] for c in P0}
        # W[c]: sum starting at the time after the even time of context c
        worst.append(min(Y.values()) - 1e-9)
    return worst


u = cumulative(Lp, Li, 12)
s = cumulative(Sp, Si, 12)
print("log of the stretch over 1..12 periods, unstable:", " ".join("%.2f" % z for z in u))
print("                                      stable   :", " ".join("%.2f" % z for z in s))
nu = next((k + 1 for k, z in enumerate(u) if z > 0), 0)
ns = next((k + 1 for k, z in enumerate(s) if z > 0), 0)
check(
    nu > 0 and ns > 0,
    "unstable vectors stretched and stable vectors contracted after %d and %d periods of F^2, by a factor >=%.3f and >=%.3f"
    % (nu, ns, math.exp(u[nu - 1]), math.exp(s[ns - 1])),
)
# separation: stable slope 0.3/r=2.8x+r_{t+1}, unstable slope m: |2.8x+r-m|>0
sep = min(
    min(mig(2 * a * A[c] + RS["i", c[1:]] - MU["p", c]) for c in P0),
    min(mig(2 * a * B[c] + un(lambda z: RS["p", c + (z,)], pm) - MU["i", c]) for c in I0),
)
check(sep > 0, "stable and unstable directions are separated: difference of the slopes >= %.4f" % sep)
# Uniqueness: two orbits with the same symbols have a bounded difference d_t, and d_t=|r| d_{t-1} (secants in the
# same convex boxes): contraction towards the future and towards the past
check(
    ns > 0 and s[-1] > 0,
    "uniqueness: the difference of two orbits with the same signs is multiplied by <=%.2e over 12 periods"
    % math.exp(-s[-1]),
)
x = (arb(-7) / 10 + (arb(49) / 100 + 4 * a).sqrt()) / (2 * a)
check(
    A[(1,) * (2 * R2 + 1)].contains(x) and B[(1,) * (2 * R2)].contains(x),
    "p, x=%s, is the orbit with constant signs +" % x.str(8, radius=False),
)
# ---- 4. Leaves over WINDOW: boxes E,O of thickness.py (time 0 = symbol 2); slopes along the leaves, then
# derivative of the logarithm of the difference
PE = [c for c in PC if 2 not in c[: R + 1] and 3 not in c[: R + 1]]  # even times <0 (centre = true symbol)
OE = [c for c in OC if 2 not in c[:R] and 3 not in c[:R]]  # odd times <0


# one step for the slopes of the leaves
def step_n(U):
    V = {}
    for c in PE:
        V["p", c] = b / (U["i", c[:-1]] - 2 * a * O[c[:-1]])
    for c in OE:
        V["i", c] = un(lambda z: b / (U["p", (z,) + c] - 2 * a * E[(z,) + c]), pm)
    return V


N = fixed_point(
    lambda: {**{("p", c): arb(0) for c in PE}, **{("i", c): arb(0) for c in OE}}, step_n, "slopes of the leaves"
)
print(
    "slopes along the leaves: even times <=%.4f, odd times <=%.4f"
    % (max(mag(N["p", c]) for c in PE), max(mag(N["i", c]) for c in OE))
)


# L_t=|m_{-t}-m'_{-t}|/|x_{-t-1}-x'_{-t-1}|.  m_{-t}=0.3/(m_{-t-1}-2.8x_{-t-1}): L_t<=(|m
# m'|/0.3)(2.8+L_{t+1}/|r_{-t-1}|), r_s=(x_s-x'_s)/(x_{s-1}-x'_{s-1}).
# The old symbols of the two leaves may differ: only the key c[R:] (symbol of the time and its future) is kept, with
# the hull over the old symbols.
def hull_old(L, D):
    H = {}
    for c in L:
        k = c[R:]
        H[k] = H[k].union(D(c)) if k in H else D(c)
    return H


HE, HO, ME, MO = (
    hull_old(PE, lambda c: E[c]),
    hull_old(OE, lambda c: O[c]),
    hull_old(PE, lambda c: N["p", c]),
    hull_old(OE, lambda c: N["i", c]),
)
KE, KO = list(HE), list(HO)


def step_s(U):  # secants: r_s=0.3/(1.4(x_s+x'_s)+r_{s+1}), r=0 at time 0 (same x_0)
    V = {("p", k): b / (2 * a * HE[k] + U["i", k[1:]]) for k in KE}
    for k in KO:
        V["i", k] = b / (
            2 * a * HO[k]
            + (
                arb(0)
                if k[0] == 2
                else un(lambda z: U["p", k + (z,)], [z for z in followers(k[-1]) if k + (z,) in HE])
            )
        )
    return V


SE = fixed_point(lambda: {**{("p", k): arb(0) for k in KE}, **{("i", k): arb(0) for k in KO}}, step_s, "secants")
LP = {k: 0.0 for k in KE}
LI = {k: 0.0 for k in KO}
plus = 1 + 1e-12


# (|m m'|/0.3)/|r| = |1.4(x+x')+r'|/(|2.8x-m||2.8x'-m'|) <= max |1+(r'+m)/(2.8x-m)| . max 1/|2.8x-m|, maxima over
# the contexts with the same key (all quantities at time -t-1)
# the two factors of the recurrence for L_t, by key
def factors(L, KL, name, X, after):
    me, F = {}, {}
    for c in L:
        k = c[R:]
        u = 2 * a * X[c] - N[name, c]
        r1 = after(k)
        me[k] = max(me.get(k, 0.0), mag(b / u))
        f = mag(1 + (r1 + N[name, c]) / u)
        F[k] = max(F.get(k, 0.0), f)
    return me, {k: F[k] * me[k] / 0.3 * plus for k in KL}


me, Fe = factors(PE, KE, "p", E, lambda k: SE["i", k[1:]])
mo, Fo = factors(
    OE,
    KO,
    "i",
    O,
    lambda k: (
        arb(0) if k[0] == 2 else un(lambda z: SE["p", k + (z,)], [z for z in followers(k[-1]) if k + (z,) in HE])
    ),
)
for it in range(400):
    nI = {}
    for k in KO:  # preceding even time: same signs z, or opposite signs (|dm|<=|m|+|m'|, |dx|=|x|+|x'|)
        q = [(z,) + k for z in pm]
        same = max(me[j] ** 2 / 0.3 * 2.8 + Fe[j] * LP[j] for j in q)
        other = me[q[0]] * me[q[1]] / 0.3 * (2.8 + sum(mag(ME[j]) for j in q) / sum(mig(HE[j]) for j in q))
        nI[k] = max(same, other) * plus
    nP = {k: (mo[k[:-1]] ** 2 / 0.3 * 2.8 + Fo[k[:-1]] * nI[k[:-1]]) * plus for k in KE}
    done = all(nI[k] <= LI[k] for k in KO) and all(nP[k] <= LP[k] for k in KE)
    if done or max(nP.values()) > 1e9:
        break
    LI = {k: max(LI[k], nI[k] * (1 + 1e-7)) for k in KO}
    LP = {k: max(LP[k], nP[k] * (1 + 1e-7)) for k in KE}
# at time 0: m_0=0.3/(m_{-1}-2.8x_{-1}), y_0=0.3 x_{-1}, common x_0: odd keys that begin with 2
K = max((mo[k] ** 2 / 0.3 * 2.8 + Fo[k] * LI[k]) / 0.3 * plus for k in KO if k[0] == 2)
print("derivative of the logarithm of the difference: %d rounds, %s" % (it, "fixed point" if done else "DIVERGES"))
assert math.isfinite(K) and K > 0
check(done and K <= float(OPT["dlog"]), "|d/dx ln|phi-psi|| <= %.3f (required: %s)" % (K, OPT["dlog"]))
print("C1 (REST)", "CERTIFIED" if not EC[0] else "FAILURE %d" % EC[0], "time %.0f s" % (time.time() - t0))
