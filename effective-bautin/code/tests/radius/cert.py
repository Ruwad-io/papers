"""Rigorous certificate (python-flint arb ball arithmetic + exact rationals) for the
extended radius.  See RESULT.md for the mathematics.  Usage:
    python3 cert.py Rinv s0inv [N] [k] [G]
Prints all constants and 'ALL CHECKS PASSED' if F < 1 and every hypothesis holds.
"""
import sys, pickle, math, time
from fractions import Fraction as Fr
import flint
from flint import arb, acb
flint.ctx.prec = 160

PI = arb.pi()
SIG = arb(31) / 8                 # >= sqrt(10)+sqrt(2)/2 >= ||P(theta)||, ||S(theta)||
PHI = arb(79) / 20                # >= |A|+|b|+|C| on the box  (checked below)
WT = [arb(2), arb(1), arb(1), arb(1) / 2, arb(1) / 2]
ALPHA = {1: arb(2), 2: arb(2) / 3, 3: arb(5) / 4}      # |alpha_i|
CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))
    if not cond:
        print("   CHECK FAILED:", name)
    return bool(cond)


def A(x):
    if isinstance(x, Fr):
        return arb(x.numerator) / x.denominator
    if isinstance(x, tuple):
        return arb(x[0]) / x[1]
    return arb(x)


def upper(x):
    """an exact arb (point) >= every element of the ball x"""
    return arb(x.mid() + x.rad()) if True else x


def monw(ex):
    w = arb(1)
    for wi, e in zip(WT, ex):
        if e:
            w *= wi ** e
    return w


def polynorm(dd):
    """dd: {(a,b,c,d,e,pi exps): (p,q)} -> ball containing an upper bound of the weighted
    l1 norm (coefficients are polynomials in pi, evaluated in ball arithmetic)."""
    g = {}
    for ex, (p, q) in dd.items():
        key = ex[:5]
        g[key] = g.get(key, arb(0)) + (arb(p) / q) * PI ** ex[5]
    s = arb(0)
    for key, v in g.items():
        s += abs(v) * monw(key)
    return s


# ----------------------------------------------------------------- rho-jet norms on theta cells
def nk_bounds(rho_terms, k, G):
    """n[sg][g][kk] (kk=1..k): ball upper bound of sup_{theta in cell g} ||rho_kk(theta)||,
    cells: |theta| in [g pi/G, (g+1) pi/G], sg = +1 / -1."""
    out = {1: [], -1: []}
    prep = []
    for kk in range(1, k + 1):
        mons = {}
        for (m5, p, q, isim, (a, b)) in rho_terms[kk]:
            c = acb(0, arb(a) / b) if isim else acb(arb(a) / b, 0)
            mons.setdefault(m5, []).append((p, q, c))
        prep.append([(monw(m5), lst) for m5, lst in mons.items()])
    pqs = set()
    for lst in prep:
        for w, l in lst:
            for (p, q, c) in l:
                pqs.add((p, q))
    for sg in (1, -1):
        for g in range(G):
            th_m = sg * PI * (2 * g + 1) / (2 * G)
            T = PI * (g + 1) / G
            half = PI / (2 * G)
            basis = {}; dbas = {}
            e1 = acb(0, th_m).exp()
            for (p, q) in pqs:
                basis[(p, q)] = acb(th_m) ** p * (e1 ** q if q >= 0 else (1 / e1) ** (-q))
                dbas[(p, q)] = (p * T ** (p - 1) if p > 0 else arb(0)) + abs(q) * T ** p
            row = [None]
            for lst in prep:
                s = arb(0)
                for w, l in lst:
                    v = acb(0); dv = arb(0)
                    for (p, q, c) in l:
                        v += c * basis[(p, q)]
                        dv += abs(c) * dbas[(p, q)]
                    s += w * (abs(v) + half * dv)
                row.append(s)
            out[sg].append(row)
    return out


# ----------------------------------------------------------------- series helpers (arb lists)
def smul(X, Y, K):
    out = [arb(0)] * (K + 1)
    for i, x in enumerate(X[:K + 1]):
        for j, y in enumerate(Y[:K + 1 - i]):
            out[i + j] += x * y
    return out


def spow(X, m, K):
    out = [arb(1)] + [arb(0)] * K
    for _ in range(m):
        out = smul(out, X, K)
    return out


def peval(X, r):
    s = arb(0)
    for j, x in enumerate(X):
        s += x * r ** j
    return s


# ----------------------------------------------------------------- jet-corrected majorant
class Majorant:
    """For radius r: on each cell, Nc[sg][g] = N_g(r) and Y[sg][g] (supersolution value at the
    outer end of the cell) such that ||rho(theta)||_r <= N_g(r) + Y_g on the cell, and
    sum_{j>k} ||rho_j(theta)|| r^j <= Y_g."""

    def __init__(self, n, k, G, r):
        self.k, self.G, self.r = k, G, r
        self.Nser = {}; self.Nc = {}; self.Y = {}
        x = SIG * r
        self.ok = True
        for sg in (1, -1):
            Ns, Nv, Ys = [], [], []
            Yprev = arb(0)
            for g in range(G):
                ser = [arb(1)] + [n[sg][g][kk] for kk in range(1, k + 1)]
                # [F(N)]_{<=k}, F(y) = r sigma y^2/(1 - r sigma y) as series in r (formal variable)
                N2 = smul(ser, ser, k)
                yv = [arb(0)] + [SIG * c for c in ser[:k]]           # r sigma N
                inv = [arb(1)] + [arb(0)] * k; pw = list(inv)
                for l in range(1, k + 1):
                    pw = smul(pw, yv, k); inv = [inv[j] + pw[j] for j in range(k + 1)]
                F = smul(N2, inv, k)
                F = [arb(0)] + [SIG * c for c in F[:k]]
                low = peval(F, r)
                Nval = peval(ser, r)
                w = PI / G
                # implicit Euler: find Yhat with Yprev + w (Fval(N+Yhat) - low) < Yhat
                def Psi(Yh):
                    v = Nval + Yh
                    den = 1 - x * v
                    if not (den > 0):
                        return None
                    return Yprev + w * (x * v * v / den - low)
                Yc = Yprev
                for _ in range(60):
                    ps = Psi(arb(Yc.mid()))
                    if ps is None:
                        self.ok = False; return
                    Yc = arb(ps.mid())
                Yh = arb(Yc.mid()) * (1 + arb(1) / 10 ** 6) + arb(1) / 10 ** 60
                if Yh < Yprev:
                    Yh = arb(Yprev.mid() + Yprev.rad())
                ps = Psi(Yh)
                if ps is None or not (ps < Yh):
                    self.ok = False; return
                Ns.append(ser); Nv.append(Nval); Ys.append(Yh)
                Yprev = Yh
            self.Nser[sg] = Ns; self.Nc[sg] = Nv; self.Y[sg] = Ys

    def cells(self):
        for sg in (1, -1):
            for g in range(self.G):
                yield sg, g

    def rho_sup(self):
        return max_arb([self.Nc[sg][g] + self.Y[sg][g] for sg, g in self.cells()])

    def Tot(self, m):
        """ball upper bound of < rho^m/(1 + r S rho) > majorant at r (all orders)"""
        x = SIG * self.r; s = arb(0)
        for sg, g in self.cells():
            v = self.Nc[sg][g] + self.Y[sg][g]
            den = 1 - x * v
            assert den > 0
            s += v ** m / den
        return s / (2 * self.G)

    def low(self, m, j0):
        """sum_{j<=j0} r^j < [N^m/(1 - r sigma N)]_j >  (same majorant, orders <= j0 <= k)"""
        assert j0 <= self.k
        s = arb(0)
        for sg, g in self.cells():
            ser = self.Nser[sg][g]
            Nm = spow(ser, m, j0)
            yv = [arb(0)] + [SIG * c for c in ser[:j0]]
            inv = [arb(1)] + [arb(0)] * j0; pw = list(inv)
            for l in range(1, j0 + 1):
                pw = smul(pw, yv, j0); inv = [inv[j] + pw[j] for j in range(j0 + 1)]
            s += peval(smul(Nm, inv, j0), self.r)
        return s / (2 * self.G)

    def tailW(self, m, j0):
        """bound of sum_{j>j0} ||[<rho^m/(1+rS rho)>]_j|| r^j"""
        if j0 < 0:
            return self.Tot(m)
        return self.Tot(m) - self.low(m, j0)


def max_arb(lst):
    m = lst[0]
    for x in lst[1:]:
        m = m.union(x) if False else (x if x.mid() + x.rad() > m.mid() + m.rad() else m)
    return arb(m.mid() + m.rad())


# ----------------------------------------------------------------- crude lambda-majorant
def lam_majorant(r, L, G):
    """phi' = (L phi + s r phi^2)/(1 - s r phi), psi' = phi/(1 - s r phi) + gamma psi,
    gamma = (L + 2 s r phi + s^2 r^2 phi^2)/(1 - s r phi)^2 ; returns upper bounds at |theta|=pi.
    Implicit Euler with monotone right-hand sides (supersolutions)."""
    x = SIG * r; w = PI / G
    phi = arb(1); psi = arb(0)
    for g in range(G):
        pf = float(phi.mid())
        for _ in range(300):
            den = 1 - float(x.mid()) * pf
            if den <= 0:
                return None
            pn = float(phi.mid()) + float(w.mid()) * (float(L.mid()) * pf + float(x.mid()) * pf * pf) / den
            if abs(pn - pf) < 1e-16 * pn:
                break
            pf = pn
        ph = arb(pf * (1 + 1e-9))
        den = 1 - x * ph
        if not (den > 0) or not (phi + w * (L * ph + x * ph * ph) / den < ph):
            return None
        gam = (L + 2 * x * ph + x * x * ph * ph) / den ** 2
        src = ph / den
        # psi_new >= psi + w (src + gam psi_new)  ->  psi_new = (psi + w src)/(1 - w gam)
        if not (w * gam < 1):
            return None
        ps = (psi + w * src) / (1 - w * gam)
        ps = arb(ps.mid() + ps.rad()) * (1 + arb(1) / 10 ** 12)
        phi, psi = ph, ps
    return phi, psi



def lam_majorant2(MJ, L):
    """Jet-corrected lambda-majorant at the radius MJ.r.  Rho = N_g + Y_g bounds ||rho_0||;
    Delta bounds ||rho_lambda - rho_0|| (|lambda| <= L):
        Delta' = L(Rho+Delta)/(1 - x(Rho+Delta)) + Fh(Rho+Delta) - Fh(Rho),  Fh(y) = x y^2/(1-x y),
    psi bounds ||d rho/d lambda|| and psi - |theta| bounds ||d rho/d lambda - theta||:
        psi' = Rl/(1 - x Rl) + gamma psi,  gamma = (L + 2 x Rl + x^2 Rl^2)/(1 - x Rl)^2,  Rl = Rho+Delta.
    Implicit Euler on the cells (right-hand sides nondecreasing in the unknowns).
    Returns (max over both sides at |theta| = pi of Rl, of psi), or None."""
    x = SIG * MJ.r; w = PI / MJ.G
    Fh = lambda y: x * y * y / (1 - x * y)
    res = []
    for sg in (1, -1):
        D = arb(0); psi = arb(0)
        for g in range(MJ.G):
            Rho = MJ.Nc[sg][g] + MJ.Y[sg][g]
            Rho = arb(Rho.mid() + Rho.rad())
            df = float(D.mid()); rf = float(Rho.mid()); xf = float(x.mid())
            for _ in range(300):
                v = rf + df
                if 1 - xf * v <= 0:
                    return None
                dn = float(D.mid()) + float(w.mid()) * (float(L.mid()) * v / (1 - xf * v) + xf * v * v / (1 - xf * v) - xf * rf * rf / (1 - xf * rf))
                if abs(dn - df) <= 1e-16 * max(dn, 1e-30):
                    df = dn; break
                df = dn
            Dh = arb(df * (1 + 1e-9) + 1e-40)
            v = Rho + Dh
            if not (1 - x * v > 0):
                return None
            if not (D + w * (L * v / (1 - x * v) + Fh(v) - Fh(Rho)) < Dh):
                return None
            den = 1 - x * v
            gam = (L + 2 * x * v + x * x * v * v) / den ** 2
            if not (w * gam < 1):
                return None
            ps = (psi + w * v / den) / (1 - w * gam)
            ps = arb(ps.mid() + ps.rad()) * (1 + arb(1) / 10 ** 12)
            D, psi = Dh, ps
        res.append((Rho + D, psi))
    Rl = res[0][0] if res[0][0] > res[1][0] else res[1][0]
    Rl = arb(max(float(res[0][0].mid() + res[0][0].rad()), float(res[1][0].mid() + res[1][0].rad())))
    ps = arb(max(float(res[0][1].mid() + res[0][1].rad()), float(res[1][1].mid() + res[1][1].rad())))
    return Rl * (1 + arb(1) / 10 ** 9), ps * (1 + arb(1) / 10 ** 9)

# ----------------------------------------------------------------- main
def run(Rinv, s0inv, N=28, k=6, G=256, verbose=True, lyap=None, ex=None, nk=None):
    t0 = time.time()
    R = arb(1) / Rinv
    s0 = arb(1) / s0inv
    if ex is None:
        ex = pickle.load(open(f"exact_{k}.pkl", "rb"))
    if lyap is None:
        lyap = {f: pickle.load(open(f"lyap_{f}_{N}.pkl", "rb")) for f in ("full", "c0", "res")}
    fam = {1: "full", 2: "c0", 3: "res"}
    out = {}
    # constants of the box
    w7 = arb(7072) / 10000
    s2 = arb(14142) / 10000
    check("4 sqrt2 + (2+sqrt2)/3 <= 6.8 (with sqrt2 <= 1.4143)", 4 * arb(14143) / 10000 + (2 + arb(14143) / 10000) / 3 <= arb(68) / 10)
    check("sigma >= sqrt10 + sqrt2/2", (w7 * w7 >= arb(1) / 2) and ((SIG - w7) ** 2 >= 10) and SIG - w7 > 0)
    check("Phi >= sqrt5 + 1 + sqrt2/2", ((PHI - 1 - w7) ** 2 >= 5) and PHI - 1 - w7 > 0)
    # --- exact transformation norms
    mn = [polynorm(d) for d in ex["m"]]
    Un = [polynorm(d) for d in ex["U"]]
    assert ex["m"][0] == {(0,) * 6: (1, 1)} and ex["U"][0] == {(0,) * 6: (1, 1)}
    mhat = lambda X: 1 + sum((mn[j] * X ** j for j in range(1, len(mn))), arb(0))
    Uhat = lambda X: 1 + sum((Un[j] * X ** j for j in range(1, len(Un))), arb(0))
    # rhat: R mhat(rhat) < rhat
    xf = float(R.mid())
    for _ in range(200):
        xf = float(R.mid()) * float(mhat(arb(xf)).mid())
    rhat = arb(xf * (1 + 1e-7))
    check("rhat: R mhat(rhat) < rhat", R * mhat(rhat) < rhat)
    out["rhat/R"] = rhat / R
    # --- rho jets & majorant
    if nk is None:
        nk = nk_bounds(ex["rho_terms"], k, G)
    out["t_nk"] = time.time() - t0
    MJ = Majorant(nk, k, G, rhat)
    if not check("majorant at rhat exists", MJ.ok):
        return out, False
    out["rho_sup"] = MJ.rho_sup()
    # --- Phi_i - J_i at radius rhat
    e = {}
    for i in (1, 2, 3):
        T = lyap[fam[i]]["T"]
        body = arb(0)
        for n in range(2 * i, N - 1, 2):
            Tn = A(T[n])
            if Tn == 0:
                continue
            body += Tn * rhat ** n * MJ.tailW(n + 2, 2 * i + k - n)
        QH = A(lyap[fam[i]]["QHn"][N])
        if i == 2:
            # sum_j (j/3) a_j rhat^j <= (1/3) max_{j>=N-1} j t^j * sum_j a_j r2^j , t = rhat/r2
            r2 = rhat * (1 + arb(1) / (N - 1))
            MJ2 = Majorant(nk, k, G, r2)
            if not check("majorant at r2 exists", MJ2.ok):
                return out, False
            t = rhat / r2
            jm = max(range(N - 1, 20 * N), key=lambda j: j * float(t.mid()) ** j)
            cmax = max_arb([arb(j) * t ** j for j in range(N - 1, 20 * N)])
            # beyond 20N: j t^j decreasing (checked)
            check("j t^j decreasing beyond 20N", (20 * N) * t < (20 * N - 1))
            rem = cmax / 3 * QH * r2 ** (N - 1) * MJ2.Tot(N + 1)
        else:
            ci = arb(1) if i == 1 else arb(4) / 5
            rem = ci * QH * rhat ** (N - 1) * MJ.Tot(N + 1)
        ftail = (body + rem) / (ALPHA[i] * rhat ** (2 * i))
        # exact part of Psi_i - 1
        P = ex["P"][i]; KX = ex["KX"]
        Pn = [polynorm(d) for d in P]
        exact_part = sum((Pn[j] * rhat ** j for j in range(1, KX + 1)), arb(0))
        # orders > KX of U m^{2i} f^{jet}: majorant
        fn = [polynorm(d) for d in ex["f"][i]]
        Us = list(Un) + [arb(0)] * 400; ms_ = list(mn) + [arb(0)] * 400; fs = list(fn) + [arb(0)] * 400
        deg = (len(Un) - 1) + (2 * i) * (len(mn) - 1) + (len(fn) - 1)
        prod = Us[:deg + 1]
        for _ in range(2 * i):
            prod = smul(prod, ms_[:deg + 1], deg)
        prod = smul(prod, fs[:deg + 1], deg)
        hi = sum((prod[j] * rhat ** j for j in range(KX + 1, deg + 1)), arb(0))
        e[i] = exact_part + hi + Uhat(rhat) * mhat(rhat) ** (2 * i) * ftail
        out[f"e{i}"] = e[i]
        out[f"e{i}_parts"] = (exact_part, hi, Uhat(rhat) * mhat(rhat) ** (2 * i) * ftail, body, rem)
    out["t_e"] = time.time() - t0
    # --- lambda part
    def ymax(lam):
        """y with s0 exp((pi lam + 10 y)/(1 - PHI y)) < y  (max modulus of a cycle meeting |z|<=s0)"""
        yf = float(s0.mid())
        for _ in range(300):
            yf = float(s0.mid()) * math.exp((math.pi * float(lam.mid()) + 10 * yf) / (1 - float(PHI.mid()) * yf))
        y = arb(yf * (1 + 1e-9))
        if (1 - PHI * y > 0) and (s0 * ((PI * lam + 10 * y) / (1 - PHI * y)).exp() < y):
            return y
        return None

    def lam_fullturn(y):
        """|lambda| <= a/(1-b) for a periodic orbit in |z| <= y (full-turn integral)"""
        # 2 pi|lam| <= (5+PHI) y (2 pi |lam| + 20 y)/(1 - PHI y)   (see RESULT.md, Lemme F2)
        a = 10 * (5 + PHI) * y * y / (PI * (1 - PHI * y))
        b = (5 + PHI) * y / (1 - PHI * y)
        if not (b < 1):
            raise SystemExit("FAILED: full-turn lambda bound needs b < 1")
        v = a / (1 - b)
        return arb(v.mid() + v.rad()) * (1 + arb(1) / 10 ** 9)

    lam_a = PHI * s0
    y_a = ymax(lam_a)
    check("y_a exists", y_a is not None)
    lam_b = lam_fullturn(y_a)
    y_b = ymax(lam_b)
    check("y_b exists", y_b is not None)
    L = lam_fullturn(y_b)
    check("lambda_c <= lambda_b <= Phi s0", L <= lam_b and lam_b <= lam_a)
    out.update(lam_b=lam_b, lam_c=L, y_b=y_b)
    lm = lam_majorant2(MJ, L)
    if not check("lambda majorant at rhat", lm is not None):
        return out, False
    phiL, psiL = lm
    Hn = lyap["full"]["Hn"]
    yL = rhat * phiL
    eta = sum((arb(j) / 2 * A(Hn[j]) * yL ** (j - 2) for j in range(3, N + 1)), arb(0))
    e0K = (1 + eta) * phiL * psiL / PI - 1
    e[0] = Uhat(rhat) * (1 + e0K) - 1
    out.update(phiL=phiL, psiL=psiL, eta=eta, e0K=e0K, e0=e[0])
    # analyticity: D_lambda analytic on |r| < rho_a, with rho_a >= rhat(1.02 R)
    xf2 = float(R.mid()) * 1.02
    for _ in range(200):
        xf2 = float(R.mid()) * 1.02 * float(mhat(arb(xf2)).mid())
    ra = arb(xf2 * (1 + 1e-6))
    check("rhat(1.02R) fixed point", R * arb(102) / 100 * mhat(ra) < ra)
    MJa = Majorant(nk, k, G, ra * arb(101) / 100)
    lma = lam_majorant2(MJa, L) if MJa.ok else None
    check("lambda majorant at rho_a (analyticity)", lma is not None)
    if lma is not None:
        # sup |u| along half-turns for |r| <= rho_a:  <= rho_a * max_theta ||rho_lambda||  ( < 1/PHI : transversality)
        check("rho_a * sup||rho_lambda|| * PHI < 1", ra * arb(101) / 100 * (MJa.rho_sup() + lma[0]) * PHI < 1)
    # also need m(r) != 0 / zeta map monotone on the real interval |r|<=y0 : checked below
    # --- localization (pass 1: |lambda| <= L)
    def localize(lam):
        # y0 : s0 exp(pi (lam + PHI y0)/(1 - PHI y0)) <= y0
        y0 = ymax(lam)
        ok = y0 is not None
        if not ok:
            return None
        # |alpha + beta| R <= y0 * ( ||rho(pi)-1||_{y0} + lam * psi_y0(pi) )
        MJy = Majorant(nk, k, G, y0)
        if not MJy.ok:
            return None
        devpi = arb(0)
        for sg in (1, -1):
            v = MJy.Nc[sg][G - 1] + MJy.Y[sg][G - 1] - 1
            devpi = v if devpi < v else devpi
        lmy = lam_majorant2(MJy, lam)
        if lmy is None:
            return None
        sab = y0 * (devpi + lam * lmy[1])               # (old bound for |x + y|, reported only)
        mh1 = mhat(y0) - 1
        if not (mh1 < 1):
            return None
        qhat = 1 / (1 - mh1) - 1
        # --- Sigma(x) = zeta(x) + zeta(y0(x)),  y0(x) = -x rho_pi(x)  (lambda = 0), exact jets
        Sn = [polynorm(d) for d in ex["Sig"]]
        KS = len(Sn) - 1
        sig_exact = sum((Sn[j] * y0 ** j for j in range(3, KS + 1)), arb(0))
        # majorant of 1/m : Qh = 1/(2 - mhat)  (series coefficients to order KS)
        mser = list(mn) + [arb(0)] * (KS + 2)
        Qh = [arb(1)] + [arb(0)] * (KS + 1)
        for j in range(1, KS + 2):
            Qh[j] = sum((mser[i_] * Qh[j - i_] for i_ in range(1, j + 1)), arb(0))
        Qfun = lambda t: 1 / (2 - mhat(t))
        # tail of zeta(x) beyond order KS : x (Qfun(x) - sum_{j<KS} Qh_j x^j)
        tz1 = y0 * (Qfun(y0) - sum((Qh[j] * y0 ** j for j in range(KS)), arb(0)))
        # majorant of y(x): yh = x (1 + sum_j ||rho_pi_j|| x^j) + x Xi ; Xi <= Y at |theta| = pi
        rpn = [polynorm(d) for d in ex["rho_pi"]]
        Ypi = MJy.Y[1][G - 1] if MJy.Y[1][G - 1] > MJy.Y[-1][G - 1] else MJy.Y[-1][G - 1]
        Ypi = arb(max(float(MJy.Y[1][G - 1].mid() + MJy.Y[1][G - 1].rad()), float(MJy.Y[-1][G - 1].mid() + MJy.Y[-1][G - 1].rad()))) * (1 + arb(1) / 10 ** 9)
        yser = [arb(0)] + [rpn[j - 1] for j in range(1, KS + 1)]       # x * rho_pi truncated, order <= KS
        yfull = y0 * (sum((rpn[j] * y0 ** j for j in range(len(rpn))), arb(0)) + Ypi)
        # low part of zeta_hat(yhat) = sum_j Qh_j yhat^{j+1} up to order KS
        low = [arb(0)] * (KS + 1); pw = list(yser)
        for j in range(0, KS + 1):
            low = [low[i_] + Qh[j] * pw[i_] for i_ in range(KS + 1)]
            pw = smul(pw, yser, KS)
        if not (mhat(yfull) < 2):
            return None
        tz2 = yfull * Qfun(yfull) - sum((low[j] * y0 ** j for j in range(KS + 1)), arb(0))
        # lambda correction: |zeta(y_lam) - zeta(y_0)| <= y0 lam psi(pi) sup|zeta'| on |t| <= y0
        dQ = lambda t: sum((Qh[j] * (j + 1) * t ** j for j in range(KS + 1)), arb(0))
        tmax = y0 * (1 + devpi)       # |y_0(x)| <= x rho_0(pi) <= y0 (1 + devpi); |y_lam| <= y0
        t1 = 2 * tmax
        tailQ = Qfun(t1) - sum((Qh[j] * t1 ** j for j in range(KS + 1)), arb(0))
        # sum_{j>KS} (j+1) Qh_j t^j <= sum_{j>KS} (j+1) 2^{-j} Qh_j t1^j <= ((KS+2)/2^(KS+1)) tailQ
        zp = dQ(tmax) + arb(KS + 2) / 2 ** (KS + 1) * tailQ
        if not (mhat(t1) < 2):
            return None
        lamcorr = y0 * lam * lmy[1] * zp
        zsum = sig_exact + tz1 + tz2 + lamcorr
        sigma0 = zsum / R
        qs = y0 * (1 + qhat) / R
        # nearest crossing within angle pi/2 of the min-modulus point: radius <= w;
        # window integral of ||P|| over length pi/2 <= 4 sqrt2 + (2+sqrt2)/3 <= 68/10
        wnear = s0 * ((PI / 2 * lam + arb(68) / 10 * y0) / (1 - PHI * y0)).exp()
        dev = devpi + lam * lmy[1]
        if not (dev < 1):
            return None
        pp = (wnear * (1 + qhat) / R) ** 2 / (1 - dev)
        # zeta monotone on |r| <= y0: zeta'(r) = (m - r m')/m^2 > 0 if 1 - (mhat-1) - y0 mhat'(y0) > 0
        mpr = sum((j * mn[j] * y0 ** (j - 1) for j in range(1, len(mn))), arb(0))
        mono = (1 - mh1 - y0 * mpr) > 0
        return dict(y0=y0, ok=ok and mono and (qs < 1), sab=sab, sigma0=sigma0, qs=qs, p=pp, devpi=devpi, wnear=wnear)
    loc1 = localize(L)
    if not check("localization pass 1", loc1 is not None and loc1["ok"]):
        return out, False
    def deltas(loc):
        return {j: (1 + loc["sigma0"] + loc["p"]) ** j - 1 for j in (1, 2, 3)}
    d1 = deltas(loc1)
    p1 = loc1["p"]
    tau1 = p1 / (1 - d1[1])
    check("delta1 < 1 and e0 tau1 < 1 (pass 1)", d1[1] < 1 and e[0] * tau1 < 1)
    # |lambda| <= (tau1/(2(1-e0 tau1))) sum_{i>=1} (1+e_i)|alpha_i| gmax_i R^{2i}
    gmax = {1: arb(1), 2: arb(10), 3: arb(5) / 2}
    lam1 = tau1 / (2 * (1 - e[0] * tau1)) * sum(((1 + e[i]) * ALPHA[i] * gmax[i] * R ** (2 * i) for i in (1, 2, 3)), arb(0))
    lam1 = arb(lam1.mid() + lam1.rad())
    check("lambda1 <= L", lam1 <= L)
    out["lam1"] = lam1
    loc = localize(lam1)
    if not check("localization pass 2", loc is not None and loc["ok"]):
        return out, False
    dl = deltas(loc)
    p = loc["p"]
    out.update(y0=loc["y0"], sigma0=loc["sigma0"], p=p, q=loc["qs"], delta3=dl[3], devpi=loc["devpi"])
    estar = e[1] if e[1] > e[2] else e[2]
    estar = arb(max(float((e[1].mid() + e[1].rad())), float(e[2].mid() + e[2].rad()))) * (1 + arb(1) / 10 ** 9)
    check("e* >= e1, e2", estar >= e[1] and estar >= e[2])
    check("e* <= 1", estar <= 1)
    check("delta3 < 1", dl[3] < 1)
    kap = (e[0] - estar) * p ** 3
    if kap < 0:
        kap = arb(0)
    kap = arb(max(0.0, float(kap.mid() + kap.rad()))) * (1 + arb(1) / 10 ** 9)
    F = (estar * dl[3] + e[3] + kap) / (1 - dl[3] - kap)
    out.update(estar=estar, kappa=kap, F=F)
    check("1 - delta3 - kappa > 0", 1 - dl[3] - kap > 0)
    okF = check("F < 1", F < 1)
    # ---- Theorem (3)-type constants (if F < 1)
    if okF:
        base = e[3] + dl[3] + (e[0] - 1) * (1 + F) * p ** 3
        out["c_a2b"] = base / (1 - e[2]) * ALPHA[3] / ALPHA[2] * R ** 2
        out["c_c"] = base / (1 - e[1]) * ALPHA[3] / ALPHA[1] * R ** 4
        out["c_lam"] = (1 + F) * p ** 3 * ALPHA[3] / 2 * R ** 6
        # ---- separation radius (Theorem (2)-type): r_sep = 1/sepinv
        lamS = lam1
        def sep_ok(sepinv):
            rs = arb(1) / sepinv
            yf = float(rs.mid())
            for _ in range(300):
                yf = float(rs.mid()) * math.exp((math.pi / 2 * float(lamS.mid()) + 6.8 * yf) / (1 - float(PHI.mid()) * yf))
            ys = arb(yf * (1 + 1e-9))
            c1 = (1 - PHI * ys > 0) and (rs * ((PI / 2 * lamS + arb(68) / 10 * ys) / (1 - PHI * ys)).exp() < ys)
            mh = mhat(ys) - 1
            c2 = mh < 1 and ys * (1 + (1 / (1 - mh) - 1)) <= R and ys <= rhat
            # zeta monotone on |r| <= ys (needed to transport the extra zero): 1 - (mhat-1) - ys mhat'(ys) > 0
            mprs = sum((j * mn[j] * ys ** (j - 1) for j in range(1, len(mn))), arb(0))
            c3 = (1 - mh - ys * mprs) > 0
            return c1 and c2 and c3
        sepinv = Rinv
        while not sep_ok(sepinv):
            sepinv += 1
        out["sep_inv"] = sepinv
        check(f"separation radius 1/{sepinv}", sep_ok(sepinv))
        _rs = arb(1) / sepinv
        _yf = float(_rs.mid())
        for _ in range(300):
            _yf = float(_rs.mid()) * math.exp((math.pi / 2 * float(lamS.mid()) + 6.8 * _yf) / (1 - float(PHI.mid()) * _yf))
        _ys = arb(_yf * (1 + 1e-9))
        _mono = 1 - (mhat(_ys) - 1) - _ys * sum((j * mn[j] * _ys ** (j - 1) for j in range(1, len(mn))), arb(0))
        out["mono_sep"] = _mono
        check("zeta monotone up to y_s (separation)", _mono > 0)
    out["time"] = time.time() - t0
    if verbose:
        for kk, v in out.items():
            if isinstance(v, arb):
                print(f"  {kk:10s} = {float(v.mid()):.6g}  (+/- {float(v.rad()):.1e})")
            elif isinstance(v, tuple):
                print(f"  {kk:10s} = " + ", ".join(f"{float(x.mid()):.3e}" for x in v))
            else:
                print(f"  {kk:10s} = {v}")
    allok = all(c for _, c in CHECKS)
    return out, allok


if __name__ == "__main__":
    a = sys.argv[1:]
    Rinv, s0inv = int(a[0]), int(a[1])
    N = int(a[2]) if len(a) > 2 else 28
    k = int(a[3]) if len(a) > 3 else 6
    G = int(a[4]) if len(a) > 4 else 256
    print(f"R = 1/{Rinv}, s0 = 1/{s0inv}, N = {N}, k = {k}, G = {G}")
    out, ok = run(Rinv, s0inv, N, k, G)
    for name, c in CHECKS:
        print(("   ok   " if c else "   FAIL ") + name)
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
