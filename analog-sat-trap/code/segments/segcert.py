"""Chain of contiguous segments around a reference path, verified without integration (ball arithmetic, Arb).

Tetrahedron instance, state z = (s, a) in R^4 x R^16, field F of tetra.py (autonomous, polynomial).
On the segment k (t in [t_k, t_{k+1}], tau = (t - t_k)/h):
    c(t)   cubic Hermite reference path (float data c0, c1, d0, d1),
    Y      = (s - c_s(t),  a_m / c_m(t) - 1)  in R^20,
    M(t)   cubic Hermite frame (float data M0, M1, D0, D1),   y = M(t)^{-1} Y,
    P_k(t) = { ||y_g||_2 <= rho_g(t) for every group g },   rho_g affine in t (floats rho_s, rho_e).
Exact equations:  Y' = E(t) + A(t,Y) Y,
    E = (F_s(c) - c_s',  (c_m K_m(c_s) - c_m')/c_m),
    A = [[Jss(xi), Jsa(xi) diag(c_a(t))], [gradK(xi'), diag(theta)]],  theta_m = K_m(s) - K_m(c_s(t)) + E_m,
    (xi, xi' on the straight line from c(t) to z), hence
    y' = N E + T y,   N = M^{-1},   T = N (A M - M'),   A = Ac(t) + Delta,
    Ac(t) = A at Y = 0 and theta = 0 (polynomial in tau),  |Delta_ij| <= R_ij (centre/radius arithmetic, class BR).
Inward condition on the face ||y_g|| = rho_g (first-exit lemma), to be checked at t_k and t_{k+1}:
    rho_g' > eps_g + mu_g rho_g + sum_{g' != g} nu_{gg'} rho_{g'},
    eps_g >= sup ||(N E)_g||_2, mu_g >= sup lambda_max(sym T_gg), nu_gg' >= sup ||T_gg'||_2  over the segment.
"""
import numpy as np
from math import comb
from flint import arb, arb_mat, arb_poly, ctx
import tetra
ctx.prec = 200
NS, NA, NZ = tetra.NS, tetra.NA, tetra.NZ
E8 = arb(1) / 8
TAU01 = arb(0.5, 0.5)              # the ball [0, 1]

def fup(x):
    return float(np.nextafter(float(x.upper()), np.inf))
def fdn(x):
    return float(np.nextafter(float(x.lower()), -np.inf))
def usqrt(x):
    """upper bound (arb) of the square root of a quantity known to be >= 0, enclosed by the ball x"""
    return arb(max(fup(x), 0.0)).sqrt()
def hull(lo, hi):
    return lo.union(hi)

def gradK(s):
    G = [[0] * NS for _ in range(NA)]
    for m, cl in enumerate(tetra.CL):
        f = [1 - c * s[v] for v, c in cl]
        for l, (v, c) in enumerate(cl):
            G[m][v] = -c * (f[(l + 1) % 3] * f[(l + 2) % 3] * E8)
    return G

def hermite(c0, c1, d0, d1, h):
    c0, c1, d0, d1 = arb(c0), arb(c1), arb(d0) * h, arb(d1) * h
    D = c1 - c0
    return arb_poly([c0, d0, 3 * D - 2 * d0 - d1, -2 * D + d0 + d1])

def bern(p):
    """(lower, upper) arbs enclosing the range of the arb_poly p on [0,1]: extreme Bernstein coefficients."""
    n = p.degree()
    if n <= 0:
        v = p[0]; return v, v
    a = [p[k] for k in range(n + 1)]
    lo = hi = None
    for i in range(n + 1):
        b = arb(0)
        for k in range(i + 1):
            b += a[k] * comb(i, k) / comb(n, k)
        lo = b if lo is None else lo.min(b)
        hi = b if hi is None else hi.max(b)
    return lo, hi

def sup_abs(p):
    lo, hi = bern(p)
    return max(lo.abs_upper(), hi.abs_upper())

def lammax_upper(S):
    """float mu with lambda_max(X) <= mu for every symmetric real X in the ball matrix S."""
    n = S.nrows()
    if n == 1:
        return fup(S[0, 0])
    Sm = np.array([[float(S[i, j].mid()) for j in range(n)] for i in range(n)])
    Sm = (Sm + Sm.T) / 2
    w, V = np.linalg.eigh(Sm)
    Va = arb_mat(n, n, [arb(float(x)) for x in V.flatten()])
    G = Va.transpose() * S * Va
    W = Va.transpose() * Va
    mu0 = max(fup(G[i, i] + sum((abs(G[i, j]) for j in range(n) if j != i), arb(0))) for i in range(n))
    d = 1e-13 * (1 + abs(mu0))
    for _ in range(60):
        mu = mu0 + d
        ma = arb(mu)
        if all((ma * W[i, i] - G[i, i] - sum((abs(ma * W[i, j] - G[i, j]) for j in range(n) if j != i), arb(0))) > 0 for i in range(n)):
            return mu
        d *= 4
    raise RuntimeError('lammax_upper failed')

def norm2_upper(T):
    """float bound of the spectral norm of every real matrix in the ball matrix T."""
    p, q = T.nrows(), T.ncols()
    if p == 1 or q == 1:
        return fup(usqrt(sum((T[i, j] * T[i, j] for i in range(p) for j in range(q)), arb(0))))
    X = T.transpose() * T if q <= p else T * T.transpose()
    return fup(arb(max(lammax_upper(X), 0.0)).sqrt())

def sub(Mx, rows, cols):
    return arb_mat(len(rows), len(cols), [Mx[i, j] for i in rows for j in cols])

def to_arb_mat(M):
    M = np.asarray(M, float)
    return arb_mat(M.shape[0], M.shape[1], [arb(float(x)) for x in M.flatten()])

def abs_upper_mat(X):
    return arb_mat(X.nrows(), X.ncols(), [arb(fup(abs(X[i, j]))) for i in range(X.nrows()) for j in range(X.ncols())])


class BR:
    """Bound/radius arithmetic: stands for a quantity x0 + d with |x0| <= b, |d| <= r (b, r arbs >= 0).
    Only +, -, * are needed (polynomial expressions); the radius of the result bounds P(x0 + d) - P(x0)."""
    __slots__ = ('b', 'r')
    def __init__(self, b, r): self.b = b; self.r = r
    @staticmethod
    def lift(x):
        return x if isinstance(x, BR) else BR(abs(arb(x)), arb(0))
    def __add__(self, o): o = BR.lift(o); return BR(self.b + o.b, self.r + o.r)
    __radd__ = __add__
    def __sub__(self, o): o = BR.lift(o); return BR(self.b + o.b, self.r + o.r)
    __rsub__ = __sub__
    def __neg__(self): return self
    def __mul__(self, o): o = BR.lift(o); return BR(self.b * o.b, self.b * o.r + self.r * o.b + self.r * o.r)
    __rmul__ = __mul__

SHIFT = arb_poly([arb(1) / 2, 1])
def tc(p):
    """ball enclosing the range on [0,1] of the arb_poly p (Taylor form at tau = 1/2)"""
    if isinstance(p, (int, float)):
        return arb(p)
    n = p.degree()
    if n <= 0:
        return p[0]
    q = p(SHIFT)
    out = q[0]; w = arb(1)
    for k in range(1, n + 1):
        w = w / 2
        out += arb(0, fup(abs(q[k]) * w))
    return out

def rad_of(x):
    return x.r if isinstance(x, BR) else arb(0)

class Segment:
    def __init__(self, t0, t1, c0, c1, d0, d1, M0, M1, D0, D1, groups):
        self.t0, self.t1 = float(t0), float(t1)
        self.h = arb(self.t1) - arb(self.t0)
        assert self.h > 0
        self.c0, self.c1, self.d0, self.d1 = [np.asarray(v, float) for v in (c0, c1, d0, d1)]
        self.groups = [list(g) for g in groups]
        assert sorted(sum(self.groups, [])) == list(range(NZ))
        fM0, fM1, fD0, fD1 = [np.asarray(v, float) for v in (M0, M1, D0, D1)]
        self.M0 = to_arb_mat(fM0); self.M1 = to_arb_mat(fM1)
        self.Mp = [[hermite(fM0[i, j], fM1[i, j], fD0[i, j], fD1[i, j], self.h) for j in range(NZ)] for i in range(NZ)]
        self.M = arb_mat(NZ, NZ, [tc(self.Mp[i][j]) for i in range(NZ) for j in range(NZ)])   # contains M(t) on the segment
        self.N = self.M.inv()                          # contains M(t)^{-1} on the segment (raises if singular)
        self.cp = [hermite(self.c0[p], self.c1[p], self.d0[p], self.d1[p], self.h) for p in range(NZ)]
        self.crange = [bern(p) for p in self.cp]
        for m in range(NA):
            assert self.crange[NS + m][0] > 0
        Fc = tetra.F(self.cp, E8)
        self.Ebar = []
        for p in range(NZ):
            e = Fc[p] - self.cp[p].derivative() * (1 / self.h)
            sa = sup_abs(e)
            if p >= NS:
                sa = sa / self.crange[p][0]
            self.Ebar.append(arb(fup(sa)))
        self.eps = []
        for g in self.groups:
            tot = arb(0)
            for j in g:
                tot += sum((abs(self.N[j, p]) * self.Ebar[p] for p in range(NZ)), arb(0)) ** 2
            self.eps.append(fup(usqrt(tot)))
        self.Wcoef = [[fup(usqrt(sum((self.M[p, j] ** 2 for j in g), arb(0)))) for g in self.groups] for p in range(NZ)]
        self._ready = False

    def M_at(self, tau):
        return arb_mat(NZ, NZ, [self.Mp[i][j](tau) for i in range(NZ) for j in range(NZ)])

    def _prep(self):
        if self._ready:
            return
        zero = arb_poly([0])
        J = tetra.JAC(self.cp, E8)
        G = gradK(self.cp[:NS])
        Ac = [[zero] * NZ for _ in range(NZ)]            # polynomial matrix Ac(tau)
        for i in range(NS):
            for j in range(NS):
                Ac[i][j] = J[i][j]
            for m in range(NA):
                Ac[i][NS + m] = J[i][NS + m] * self.cp[NS + m]
        for m in range(NA):
            for j in range(NS):
                Ac[NS + m][j] = G[m][j]
        ih = 1 / self.h
        Bm = arb_mat(NZ, NZ)                              # ball matrix containing Ac(t) M(t) - M'(t)
        for i in range(NZ):
            nz = [q for q in range(NZ) if not (isinstance(Ac[i][q], int) and Ac[i][q] == 0)]
            for j in range(NZ):
                acc = self.Mp[i][j].derivative() * (-ih)
                for q in nz:
                    acc = acc + Ac[i][q] * self.Mp[q][j]
                Bm[i, j] = tc(acc)
        self.T1 = self.N * Bm
        ng = len(self.groups)
        allc = list(range(NZ))
        self.mu_c = []; self.nu_c = [[0.0] * ng for _ in range(ng)]
        self.nN = [norm2_upper(sub(self.N, g, allc)) for g in self.groups]
        self.nM = [norm2_upper(sub(self.M, allc, g)) for g in self.groups]
        for gi, g in enumerate(self.groups):
            Tgg = sub(self.T1, g, g)
            self.mu_c.append(lammax_upper((Tgg + Tgg.transpose()) / 2))
            for gj, g2 in enumerate(self.groups):
                if gj != gi:
                    self.nu_c[gi][gj] = norm2_upper(sub(self.T1, g, g2))
        self.absN = abs_upper_mat(self.N); self.absM = abs_upper_mat(self.M)
        self.cb = [arb(fup(abs(lo).max(abs(hi)))) for lo, hi in self.crange]      # sup |c_p| on the segment
        self._ready = True

    def box(self, rho):
        W = [sum((arb(self.Wcoef[p][g]) * arb(rho[g]) for g in range(len(self.groups))), arb(0)) for p in range(NZ)]
        s = [hull(*self.crange[i]) + arb(0, fup(W[i])) for i in range(NS)]
        a = [hull(*self.crange[NS + m]) * (1 + arb(0, fup(W[NS + m]))) for m in range(NA)]
        return W, s, a


    def Rmat(self, rho):
        """R with |A(t,Y) - Ac(t)|_ij <= R_ij on the tube of radii rho; also the spin hull s."""
        W, s, a = self.box(rho)
        sB = [BR(self.cb[i], arb(fup(W[i]))) for i in range(NS)]
        aB = [BR(self.cb[NS + m], arb(fup(self.cb[NS + m] * W[NS + m]))) for m in range(NA)]
        J = tetra.JAC(sB + aB, E8)
        G = gradK(sB)
        R = arb_mat(NZ, NZ)
        for i in range(NS):
            for j in range(NS):
                R[i, j] = rad_of(J[i][j])
            for m in range(NA):
                x = J[i][NS + m]
                if isinstance(x, BR):
                    R[i, NS + m] = (x * BR(self.cb[NS + m], arb(0))).r
        for m in range(NA):
            th = arb(0)
            for j in range(NS):
                x = G[m][j]
                if isinstance(x, BR):
                    R[NS + m, j] = x.r
                    th += (x.b + x.r) * W[j]
            R[NS + m, NS + m] = arb(fup(th + self.Ebar[NS + m]))
        return abs_upper_mat(R), s

    def coeffs(self, rho):
        """mu_g, nu_gg' (floats, rigorous) on the segment for radii <= rho; also the spin hull.
        ||(N Delta M)_gg'|| <= min(||N_g|| ||R|| ||M_g'||, ||(|N| R |M|)_gg'||)."""
        self._prep()
        R, s = self.Rmat(rho)
        nR = norm2_upper(R)
        RR = self.absN * R * self.absM
        ng = len(self.groups)
        mu = []; nu = [[0.0] * ng for _ in range(ng)]
        for gi, g in enumerate(self.groups):
            for gj, g2 in enumerate(self.groups):
                p1 = fup(arb(self.nN[gi]) * arb(nR) * arb(self.nM[gj]))
                p2 = norm2_upper(sub(RR, g, g2))
                pert = min(p1, p2)
                if gi == gj:
                    mu.append(fup(arb(self.mu_c[gi]) + arb(pert)))
                else:
                    nu[gi][gj] = fup(arb(self.nu_c[gi][gj]) + arb(pert))
        return mu, nu, s

    def design(self, rho_s, margin=1e-2):
        """Float choice of rho_e, then rigorous verification."""
        ng = len(self.groups)
        h = float(self.h.mid())
        rho_e = list(rho_s)
        for it in range(12):
            rmax = [max(rho_s[g], rho_e[g]) * (1 + 1e-9) for g in range(ng)]
            mu, nu, s = self.coeffs(rmax)
            new = list(rho_e)
            for sweep in range(80):
                prev = list(new)
                for g in range(ng):
                    Cs = self.eps[g] + sum(nu[g][q] * rho_s[q] for q in range(ng) if q != g)
                    Ce = self.eps[g] + sum(nu[g][q] * new[q] for q in range(ng) if q != g)
                    n1 = rho_s[g] * (1 + h * mu[g]) + h * Cs
                    den = 1 - h * mu[g]
                    if den <= 0:
                        raise RuntimeError('h mu >= 1')
                    need = max(n1, (rho_s[g] + h * Ce) / den)
                    new[g] = need + margin * abs(need - rho_s[g]) + margin * h * self.eps[g] + 1e-13 * need
                if max(abs(new[g] - prev[g]) / new[g] for g in range(ng)) < 1e-13:
                    break
            done = it > 0 and all(new[g] <= rmax[g] or abs(new[g] - rho_e[g]) <= 1e-7 * new[g] for g in range(ng))
            rho_e = new
            if done:
                break
        ok, info = self.verify(rho_s, rho_e)
        if not ok:
            raise RuntimeError('segment not verified: ' + str(info))
        return rho_e, info

    def verify(self, rho_s, rho_e):
        """Rigorous check of the inward conditions for the float radii rho_s (at t0) and rho_e (at t1)."""
        ng = len(self.groups)
        assert all(r > 0 for r in rho_s) and all(r > 0 for r in rho_e)
        rmax = [max(rho_s[g], rho_e[g]) for g in range(ng)]
        mu, nu, s = self.coeffs(rmax)
        for g in range(ng):
            slope = (arb(rho_e[g]) - arb(rho_s[g])) / self.h
            for rho in (rho_s, rho_e):
                rhs = arb(self.eps[g]) + arb(mu[g]) * arb(rho[g]) + sum((arb(nu[g][q]) * arb(rho[q]) for q in range(ng) if q != g), arb(0))
                if not (slope > rhs):
                    return False, dict(group=g, slope=float(slope.mid()), rhs=float(rhs.mid()), mu=mu)
        nonpos = [i for i in range(NS) if s[i] <= 0]
        return True, dict(mu=mu, nu=nu, eps=list(self.eps), nonpos=nonpos)

def junction(segA, rho_e, segB, slack=1e-12):
    """Radii at t0 of segB such that the end section of segA is contained in the start section of segB."""
    T = segB.M0.inv() * segA.M1
    out = []
    for g2 in segB.groups:
        tot = arb(0)
        for gi, g in enumerate(segA.groups):
            tot += arb(norm2_upper(sub(T, g2, g))) * arb(rho_e[gi])
        out.append(fup(tot) * (1 + slack))
    return out
