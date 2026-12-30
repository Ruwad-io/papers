#!/usr/bin/env python3
"""Fact (C12), the five parts, in ball arithmetic (python-flint).

STATEMENT. C_0 is the set of the leaves of K_2 with the 21 signs s0 at the times -2,-4,...,-42. T is the tip of
the fold of one of them, S+ = T+[-rs,rs]x{0}, S' = T+[-sp,sp]x{0}.
(1) each leaf of C_0 has one fold near c_0, and the ordinates of the tips are in an interval of half-length ra;
(2) (3) the images of T+(beta+alpha sigma_1,alpha), |alpha|<=ra, |beta|<=rs, at the times 1..142: |x|>.12,
    distance to the orbit of T, length of the horizontal vector, cells and cone at time 139, curvature, direction
    sigma;
(4) all tips are in S' up to the displacement along the contracted direction;
(5) two leaves of C_0 whose tips are at a distance >=1e-3 at time 142.

METHOD. A leaf at the abscissa x0 has two parameters: xi=x_{-43} and mu=slope at x_{-43}, taken in the invariant
boxes of ../c1/thickness.py. C_0 is cut into 2^pr pieces by pr more signs, S+ into n pieces. Each difference is
written as (derivative on the box) x (increment), never as a difference of two wide balls. Future: a vector
v_142 with |h_142||beta_142|<=bet gives a sigma that differs from the reference sigma by at most 0.3^141
(bet+cot)/|h_142|^2.

ERROR TERMS. Ball arithmetic, 1100 bits.

USAGE.  c12.py table.bin [key=value ...]     bet, rs, ra, sp, rx, signs, n, pr: see OPT.  table.bin is written
        by ../c2c3/c2.rs.
        Negative tests: sp=5.7e-34, rs=6e-33, signs=+-+-+-+--------++--+-, bet=1e105.
OUTPUT. One line "yes ..." or "NO ..." for each inequality, and "C12 CERTIFIED".
"""

import os, sys, struct, math

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "c1"))
sys.argv, ARG = sys.argv[:1], sys.argv[1:]
from thickness import *

ctx.prec = 1100
a = arb(7) / 5
b = arb(3) / 10
OPT = dict(
    bet="2.4e22", rs="5.07e-33", ra="1.01e-33", sp="5.8e-34", rx="1e-32", signs="+-+-+-+--------++--++", n=60, pr=3
)
for z in ARG[1:]:
    k, v = z.split("=")
    OPT[k] = int(v) if k in ("n", "pr") else v
    print("parameter changed:", z)
BET = arb(OPT["bet"])
RS = arb(OPT["rs"])
RA = arb(OPT["ra"])
SP = arb(OPT["sp"])
RX = arb(OPT["rx"])
U = arb(0, 1)
det = b
ok = True


# prints one inequality
def report(name, c, info=""):
    global ok
    c = bool(c)
    ok &= c
    print(("yes  " if c else "NO   ") + name + (": " + info if info else ""), flush=True)


up_ = lambda q: abs(q).upper()
dn_ = lambda q: abs(q).lower()
fl = lambda q: "%.4e" % float(q)
s0 = [1 if z == "+" else -1 for z in OPT["signs"]]
n = len(s0)
B = 2 * n + 1  # B=43: time of the parameter xi
sg = lambda s, t: 1 if t % 2 else s[t // 2 - 1]


# improves the boxes of the orbit X with the signs s
def tighten(X, s, N, rounds, fixed=()):
    for it in range(rounds):
        for t in (range(1, N) if it % 2 else range(N - 1, 0, -1)):
            q = (1 + b * X[t + 1] - X[t - 1]) / a
            if bool(q > 0):
                q = sg(s, t) * q.sqrt()
                if float(q.rad()) < float(X[t].rad()):
                    X[t] = q
    return X


def leaf(x0, tail):  # explicit leaf: signs s0+tail, then +; X[t]=x_{-t}
    s = s0 + list(tail) + [1] * 170
    m = len(s) - R
    Z = [x0]  # starting boxes: certified contexts of thickness.py
    for k in range(1, m + 1):
        f = [s[j - 1] for j in range(k - 1, max(k - 1 - R, 0), -1)]
        f += ([2] + [3] * R)[: R - len(f)] if len(f) < R else []
        z = tuple(s[j - 1] for j in range(k + R, k - 1, -1)) + tuple(f)
        Z += [O[z[1:]], E[z]]
    N = 2 * m
    C = [z.mid() for z in Z]

    def solve_tridiagonal(J, r, e0, eN):  # e_{t-1}+J_t e_t-b e_{t+1}=-r_t
        la = [arb(0)]
        ga = [e0]
        for t in range(1, N):
            q = J[t] + la[-1]
            ga.append(-(r[t] + ga[-1]) / q)
            la.append(b / q)
        e = [None] * N + [eN]
        for t in range(N - 1, -1, -1):
            e[t] = la[t] * e[t + 1] + ga[t]
        return e

    res = lambda: [None] + [C[t - 1] - 1 + a * C[t] ** 2 - b * C[t + 1] for t in range(1, N)]
    for _ in range(12):
        g = solve_tridiagonal([None] + [2 * a * C[t] for t in range(1, N)], res(), arb(0), arb(0))
        C = [(p + q).mid() for p, q in zip(C, g)]
    e = solve_tridiagonal(
        [None] + [a * (Z[t] + C[t]) for t in range(1, N)], res(), x0 - C[0], Z[N] - C[N]
    )  # exact difference: J_t=a(X_t+C_t), X_t in its box
    return [p + q for p, q in zip(C, e)]


def slopes(X, mu, h):  # M[k]: slope at x_{-k}, M[h]=mu
    M = [None] * (h + 1)
    M[h] = mu
    for k in range(h - 1, -1, -1):
        M[k] = b / (-2 * a * X[k + 1] + M[k + 1])
    return M


# --- future: tube T+(beta+alpha*sig, alpha)
def forward(P, sig, be, al, N=142):
    """Central orbit c_j, then on the rectangle: x_j, h_j=image of (1,0), v_j=image of (sig,1); indices 1..N"""
    c = [None, P[0]]
    cy = [None, P[1]]
    for j in range(1, N):
        c.append(1 - a * c[j] ** 2 + cy[j])
        cy.append(b * c[j])
    h = [None, (arb(1), arb(0))]
    v = [None, (sig, arb(1))]
    x = [None]
    y = [None]
    for j in range(1, N + 1):
        x.append(c[j] + be * h[j][0] + al * v[j][0])
        y.append(cy[j] + be * h[j][1] + al * v[j][1])
        if j < N:
            g = -2 * a * x[j]
            h.append((g * h[j][0] + h[j][1], b * h[j][0]))
            v.append((g * v[j][0] + v[j][1], b * v[j][0]))
    return c, cy, x, y, h, v


def backward(x, N=142):  # inverse slopes of the reference direction, vertical at time N
    S = [None] * (N + 1)
    S[N] = arb(0)
    for k in range(N - 1, 0, -1):
        S[k] = 1 / (b * S[k + 1] + 2 * a * x[k])
    return S


def dsig(S, x, d, N=142):  # derivative of S_1 for a displacement d_k of the orbit
    r = arb(0)
    for k in range(N - 1, 0, -1):
        r = -S[k] ** 2 * (b * r + 2 * a * d[k][0])
    return r


def blur(h):  # difference of sigma that comes from the direction of v_142 (reference: vertical)
    H = h[0] ** 2 + h[1] ** 2
    return ((b**141) * (BET + abs(h[1] / h[0])) / H).upper()


nor = lambda h: (h[0] ** 2 + h[1] ** 2).sqrt()
# === 1. central leaf, fold c_T, tip T
c = arb("-0.0690833686590574868861694214997928").mid()


# the function D at the abscissa x0 of the central leaf
def D(x0, Z=None):
    Z = leaf(x0, ()) if Z is None else Z
    M = slopes(Z, arb(0, "0.7"), len(Z) - 2)
    P = (1 - a * x0**2 + b * Z[1], b * x0)
    for sig in (arb("0.2878"),):
        _, _, x, _, h, _ = forward(P, sig, arb(0), arb(0))
        S = backward(x)
    return (M[0] - b * (S[1] + U * blur(h[142]))) / (2 * a) - x0, Z, M, P, S


for _ in range(9):
    d_, *_r = D(c)
    c = (c + d_).mid()
d_, ZT, MT, P, ST = D(c)
rT = 2 * up_(d_)
cT = c + U * rT  # dD/dx in [-1.1,-0.9] (verified below): the zero is at a distance less than 2|D|
ZT = leaf(cT, ())
MT = slopes(ZT, arb(0, "0.7"), len(ZT) - 2)
T = (1 - a * cT**2 + b * ZT[1], b * cT)
_, _, x, _, h, _ = forward(T, arb("0.2878"), arb(0), arb(0))
sig1 = backward(x)[1] + U * blur(h[142])
print(
    "fold c_T = %s, radius %.1e; T = (%s, %s); sigma_1 = %s"
    % (
        cT.str(40, radius=False),
        float(cT.rad()),
        T[0].str(14, radius=False),
        T[1].str(14, radius=False),
        sig1.str(14, radius=False),
    )
)
xiT = ZT[B]
muT = MT[B]
print("central leaf: xi radius %.1e, sigma_1 radius %.1e" % (float(xiT.rad()), float(sig1.rad())))


# === 2. all leaves of C0, |x0-c_T|<=RX, cut by PR more signs; in each piece, an explicit central leaf
# all leaves of C0 with the further signs q
def piece(q):
    s = s0 + list(q)
    n = len(s)
    B = 2 * n + 1

    # contexts of the even time -2k
    def ctxs(k):
        p = [(s[j - 1],) if j <= n else (1, -1) for j in range(k + R, k - 1, -1)]
        f = [s[j - 1] for j in range(k - 1, max(k - 1 - R, 0), -1)]
        f += ([2] + [3] * R)[: R - len(f)] if len(f) < R else []
        return [tuple(z) + tuple(f) for z in itertools.product(*p)]

    X = [cT + U * RX]
    for k in range(1, n + 1):
        L = ctxs(k)
        X += [uni([O[z[1:]] for z in L]), uni([E[z] for z in L])]
    Xi = uni([O[z] for z in OC if all(z[R + i] == s[n - 1 - i] for i in range(R))])
    X = tighten(X[:B] + [Xi], s, B, 250)
    mu = arb(0, "0.7")
    Xi = X[B]
    Z = leaf(cT, q)
    Mc = slopes(Z, arb(0, "0.7"), len(Z) - 2)
    tq = b * (Z[1] - ZT[1])  # t of the central leaf of the piece at c_T
    assert all(X[t].overlaps(Z[t]) for t in range(B + 1)) and bool(abs(Mc[B]) < 0.7)
    lam = [arb(0)]  # e_t=dX_t/dxi (x0 fixed): e_t=lam_t e_{t+1}, e_B=1
    for t in range(1, B):
        lam.append(b / (2 * a * X[t] + lam[-1]))
    e = [arb(0)] * (B + 1)
    e[B] = arb(1)
    for t in range(B - 1, 0, -1):
        e[t] = lam[t] * e[t + 1]
    rr = [arb(0)] * (B + 1)  # d_t=dX_t/dx0 (xi fixed): d_t=rr_t d_{t-1}, d_B=0
    for t in range(B - 1, 0, -1):
        rr[t] = 1 / (-2 * a * X[t] + b * rr[t + 1])
    d = [arb(1)]
    for t in range(1, B + 1):
        d.append(rr[t] * d[-1])
    M = slopes(X, mu, B)

    # derivative of the slope at x0 for a displacement w of the past
    def dM(w):
        r = arb(0)
        for k in range(B - 1, -1, -1):
            r = -(M[k] ** 2 / b) * (-2 * a * w[k + 1] + r)
        return r

    Mxi, Mx = dM(e), dM(d)
    Mmu = arb(1)
    for k in range(B):
        Mmu *= M[k] ** 2 / b
    dxi = Xi - Z[B]
    t_ = tq + b * e[1] * dxi
    pt0 = -2 * a * X[0] + b * d[1] - b * sig1
    var = up_(pt0) * RX  # t(x0,xi)=t(c_T,xi)+(derivative by x0)*(x0-c_T)
    # future; D(x0,xi,mu): displacement of F(q)=b*(sig1,1)dx0+pt0*(1,0)dx0+b e_1 (1,0)dxi
    _, _, x, y, h, v = forward(T, sig1, U * (up_(t_) + var), U * (b * RX))
    S = backward(x)
    sh, sv = dsig(S, x, h), dsig(S, x, v)
    Dx = (Mx - b * (sv * b + sh * pt0)) / (2 * a) - 1
    Dxi = (Mxi - b * sh * b * e[1]) / (2 * a)
    Dmu = Mmu / (2 * a)
    Dc = (Mc[0] - MT[0] - b * sh * tq) / (2 * a)  # D of the central leaf of the piece at c_T, minus D(c_T)=0
    er = up_(Dmu) * arb("1.4") + 2 * blur(h[142]) + 4 * cT.rad()
    return dict(t=t_, var=var, Dx=Dx, shift=-(Dc + Dxi * dxi + U * er) / Dx, sh=sh, sv=sv)


MO = [piece(q) for q in itertools.product((1, -1), repeat=OPT["pr"])]
t_ = uni([z["t"] for z in MO])
shift = uni([z["shift"] for z in MO])
var = max((z["var"] for z in MO), key=float)
tm = up_(t_) + var
Rc = up_(shift) + 2 * cT.rad()
print(
    "%d pieces of C0; abscissas t of the leaves: [%s, %s], effect of x0 <= %.1e"
    % (len(MO), fl(t_.lower()), fl(t_.upper()), float(var))
)
print(
    "derivative of sigma: along h %s, along v %s"
    % (uni([z["sh"] for z in MO]).str(5), uni([z["sv"] for z in MO]).str(5))
)
Dx = uni([z["Dx"] for z in MO])
report("dD/dx in [-1.1,-0.9]", Dx < arb("-0.9") and Dx > arb("-1.1"), Dx.str(6))
D2 = 2 * a * Dx + U * arb("1e-70")
report("Delta'' = 2.8 dD/dx: the tangency is quadratic", D2 < arb("-2.83") and D2 > arb("-2.84"), D2.str(8))
report("radius of c_T justified", up_(d_) / arb("0.9") < rT)
print("folds of the leaves of C0, c-c_T: [%s, %s]" % (fl(shift.lower()), fl(shift.upper())))
report(
    "(1) one fold for each leaf, at distance at most %s from c_T; farther away, D has the sign of c_T-x up to %s"
    % (fl(Rc), fl(RX)),
    Rc < RX,
)
report("(1) ordinates of the tips: 0.3 Rc <= h0", b * Rc <= RA, fl(b * Rc))
report("(1) h0/0.3 > Rc", RA / b > Rc)
# === 3. the segment S+ and the rectangle of (3), cut into pieces
NB = OPT["n"]
mx = arb(9)
dist = arb(0)
hmin = arb(10) ** 99
hmax = arb(0)
ratio = arb(0)
sw = arb(0)
w1 = arb(0)
ds = arb(0)
middle = (9, 0)
bx = []
kap = arb(0)
A_ = arb(0)
r139 = arb(0)
older = [arb(0)] * 20
x3 = arb(9)
co = lambda q, z: q if bool(q > z) else z
ci = lambda q, z: q if bool(q < z) else z
for i in range(NB):
    m = RS * (2 * i + 1 - NB) / NB
    bi = m + U * (RS / NB)
    cc, cy, x, y, h, v = forward((T[0] + m, T[1]), sig1, U * (RS / NB), U * RA)
    S = backward(x)
    H = [None] + [nor(q) for q in h[1:]]
    for j in range(1, 143):
        mx = ci(mx, dn_(x[j]))
    if i == 0:
        CT, CY, *_ = forward(T, sig1, arb(0), arb(0))
    for j in range(1, 143):
        dist = co(dist, ((x[j] - CT[j]) ** 2 + (y[j] - CY[j]) ** 2).sqrt().upper())
    for j in (140, 141, 142):
        x3 = ci(x3, dn_(x[j]))
    hmin = ci(hmin, H[142].lower())
    hmax = co(hmax, H[142].upper())
    for j in range(1, 142):
        ratio = co(ratio, (H[j] / H[142]).upper())
    # admissible directions: v_j=v_j(reference)+eps h_j
    ep = blur(h[142])
    vy = arb(1)
    q = arb(0)
    dsi = up_(dsig(S, x, h)) * RS + up_(dsig(S, x, v)) * RA + ep
    ds = co(ds, dsi)
    for j in range(1, 143):
        vj = (vy**2 * (1 + S[j] ** 2)).sqrt() + U * (ep * H[j])
        pj = b ** (j - 1)
        w1 = co(w1, (vj / pj).upper())
        if j < 142:
            q += 2 * a * H[j] * vj**2 / pj
            vy = vy * b * S[j]
    sw = co(sw, q.upper())
    # horizontal vector: curvature and derivative of the logarithm of the stretch, same points (alpha=0 is enough,
    # the rectangle contains it)
    W = arb(0)
    q2 = (arb(0), arb(0))
    Ws = [None, arb(0)]
    for j in range(1, 139):
        W = -b * W + 2 * a * b * h[j][0] ** 3
        Ws.append(W)
        q2 = (-2 * a * x[j] * q2[0] + q2[1] - 2 * a * h[j][0] ** 2, b * q2[0])
    kap = co(kap, (abs(W) / H[139] ** 3).upper())
    A_ = co(A_, (abs(h[139][0] * q2[0] + h[139][1] * q2[1]) / H[139] ** 3).upper())
    for j in range(1, 139):
        r139 = co(r139, (H[j] / H[139]).upper())
    for k in range(1, 20):
        older[k] = co(older[k], (b**k * abs(Ws[139 - k]) / H[139] ** 3).upper())
    bx.append((x[139], y[139], h[139][1] / h[139][0]))
report("(2)(3) |x|>0.12 at the times 1 to 142", mx > arb("0.12"), fl(mx))
report("(2) |x|>0.5 at the times 140 to 142", x3 > arb("0.5"), fl(x3))
report("(3) distance to the orbit of T <= 9.2e-3", dist <= arb("9.2e-3"), fl(dist))
report("(3) |h_142| >= 1.74e30", hmin >= arb("1.74e30"), fl(hmin))
report("(3) |h_142| <= 1.9e30", hmax <= arb("1.9e30"), fl(hmax))
report("(2) no vector longer than at time 142", ratio <= 1, fl(ratio))
report("(3) sigma up to 1e-6", ds < arb("1e-6"), fl(ds))
report("(3) sum of the terms j<=141 in the derivative of ln|h| <= 3.4", sw <= arb("3.4"), fl(sw))
report("(3) |w_j| <= 1.1", w1 <= arb("1.1"), fl(w1))
# time 139: cells of the table
raw = open(ARG[0], "rb").read()
k_, _, nx, ny, gx, gy, nc = struct.unpack_from("<7i", raw, 0)
hc = 2.0**-k_
TB = {}
for q in range(nc):
    o = 36 + q * 44
    i, j, z = struct.unpack_from("<3i", raw, o)
    TB[i, j] = (z,) + struct.unpack_from("<4d", raw, o + 12)
if not all(xb.is_finite() and yb.is_finite() and pb.is_finite() for xb, yb, pb in bx):
    print("FAILURE: the points at time 139 are not bounded")
    raise SystemExit(1)
nbc = set()
good = True
mg = 9.0
for xb, yb, pb in bx:
    I0, I1 = math.floor(float(xb.lower()) / hc - 1e-9) - gx, math.floor(float(xb.upper()) / hc + 1e-9) - gx
    J0, J1 = math.floor(float(yb.lower()) / hc - 1e-9) - gy, math.floor(float(yb.upper()) / hc + 1e-9) - gy
    for i in range(I0, I1 + 1):
        for j in range(J0, J1 + 1):
            z = TB.get((i, j))
            nbc.add((i, j))
            if z is None or z[0] or not bool(pb > arb(z[1])) or not bool(pb < arb(z[2])):
                good = False
                print("   refused cell", i, j, z, pb.str(5))
                continue
            mg = min(
                mg, math.atan(float(pb.lower())) - math.atan(z[1]), math.atan(z[2]) - math.atan(float(pb.upper()))
            )
report(
    "(2) time 139: cells of the table, outside Z, direction in the cone",
    good,
    "%d cells, x from %.4f to %.4f, margin %.4f rad"
    % (len(nbc), min(float(z[0].lower()) for z in bx), max(float(z[0].upper()) for z in bx), mg),
)
report("(2) time 139: curvature <= 0.06", kap <= arb("0.06"), fl(kap))
report("(2) time 139: derivative of the logarithm <= 0.2", A_ <= arb("0.2"), fl(A_))
report("(2) time 139: no earlier vector is longer", r139 <= 1, fl(r139))
report(
    "induction: curvature older than k steps <= 6.3 x 0.3^k, k<=19",
    all(bool(older[k] <= arb("6.3") * b**k) for k in range(1, 20)),
    "worst ratio " + fl(max(float(older[k] / b**k) for k in range(1, 20))),
)
# === 4. parts (4) and (5)
er = RA * ds
report("(4) |t| + error < half-length of S'", tm + er < SP, fl(tm) + " + " + fl(er))
_, _, _, _, h, _ = forward(T, sig1, U * SP, arb(0))
lp = SP * nor(h[142]).upper()
report("(4) half-length of S' at time 142 <= 1.04e-3", lp <= arb("1.04e-3"), fl(lp))
report("(4) S+ extends beyond S' by at least 7e-3", (RS - SP) * hmin >= arb("7e-3"), fl((RS - SP) * hmin))
best = None
for q in itertools.product((1, -1), repeat=4):
    Zq = leaf(cT, q)
    tq = b * (Zq[1] - ZT[1])
    best = (
        [(tq, q), (tq, q)]
        if best is None
        else [best[0] if bool(best[0][0] < tq) else (tq, q), best[1] if bool(best[1][0] > tq) else (tq, q)]
    )
ec = (best[1][0] - best[0][0]).lower()
print(
    "extreme leaves that were found: t=%s (%s) and t=%s (%s)"
    % (best[0][0].str(6), best[0][1], best[1][0].str(6), best[1][1])
)
report(
    "(5) two leaves at a distance >= 1e-3 at time 142",
    (ec - 2 * var - 2 * er) * hmin >= arb("1e-3"),
    fl((ec - 2 * var - 2 * er) * hmin),
)
print("C12 CERTIFIED" if ok else "FAILURE", "time %.0f s" % (time.time() - t0))
