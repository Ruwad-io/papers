"""Referee: independent numerical tests of sections/cubic.tex (mpmath, own code).
 z' = (lam+i) z + A z^3 + B z^2 w + C z w^2 + D w^3,  w = conj z."""
import mpmath as mp, random, sys
mp.mp.dps = 45
I = mp.mpc(0, 1)

def lyap(A, B, C, D, m):
    """own Lyapunov recursion; returns focal values v[1..m-1], h coefficients {2j: H_2j(i,-i)}, H dict"""
    zd = {(3, 0): A, (2, 1): B, (1, 2): C, (0, 3): D}
    wd = {(0, 3): mp.conj(A), (1, 2): mp.conj(B), (2, 1): mp.conj(C), (3, 0): mp.conj(D)}
    H = {(1, 1): mp.mpc(1)}
    v = {}
    hc = {2: mp.mpf(1)}
    for k in range(1, m):
        out = {}
        for (l, q), h in H.items():
            if l:
                for (p, s), co in zd.items():
                    key = (l - 1 + p, q + s); out[key] = out.get(key, 0) + l * co * h
            if q:
                for (p, s), co in wd.items():
                    key = (l + p, q - 1 + s); out[key] = out.get(key, 0) + q * co * h
        v[k] = out.get((k + 1, k + 1), mp.mpc(0))
        H = {}
        for (l, q), co in out.items():
            if l != q:
                H[(l, q)] = -co / (I * (l - q))
        hc[2 * k + 2] = sum(co * I ** l * (-I) ** q for (l, q), co in H.items())
    return v, hc

class Flow:
    def __init__(self, lam, A, B, C, D, order=34, h=0.25):
        self.mu = mp.mpc(lam, 1); self.c = (A, B, C, D); self.order = order; self.h = mp.mpf(h)
    def taylor(self, z0, w0, sgn):
        A, B, C, D = self.c; mu = self.mu
        Ac, Bc, Cc, Dc = [mp.conj(x) for x in self.c]; muc = mp.conj(mu)
        Z, W = [z0], [w0]; ZZ = []; ZW = []; WW = []
        for k in range(self.order):
            ZZ.append(mp.fsum(Z[i] * Z[k - i] for i in range(k + 1)))
            ZW.append(mp.fsum(Z[i] * W[k - i] for i in range(k + 1)))
            WW.append(mp.fsum(W[i] * W[k - i] for i in range(k + 1)))
            z3 = mp.fsum(ZZ[i] * Z[k - i] for i in range(k + 1))
            z2w = mp.fsum(ZZ[i] * W[k - i] for i in range(k + 1))
            zw2 = mp.fsum(WW[i] * Z[k - i] for i in range(k + 1))
            w3 = mp.fsum(WW[i] * W[k - i] for i in range(k + 1))
            Z.append(sgn * (mu * Z[k] + A * z3 + B * z2w + C * zw2 + D * w3) / (k + 1))
            W.append(sgn * (muc * W[k] + Ac * w3 + Bc * zw2 + Cc * z2w + Dc * z3) / (k + 1))
        return Z, W
    @staticmethod
    def ev(S, t):
        r = 0
        for co in reversed(S): r = r * t + co
        return r
    def quarter(self, r, sgn):
        """from z=r>0 flow (time direction sgn) to the ray arg = sgn*pi/2; return modulus there."""
        z = mp.mpc(r); w = mp.mpc(r)
        for _ in range(400):
            Z, W = self.taylor(z, w, sgn)
            z1 = self.ev(Z, self.h)
            if mp.re(z1) <= 0:
                t = self.h / 2
                for _ in range(100):
                    val = mp.re(self.ev(Z, t)); der = mp.re(self.ev([k * Z[k] for k in range(1, len(Z))], t))
                    dt = val / der; t -= dt
                    if abs(dt) < mp.mpf(10) ** (-mp.mp.dps + 6): break
                return abs(self.ev(Z, t))
            z, w = z1, self.ev(W, self.h)
        raise RuntimeError
    def xpm(self, r):
        return self.quarter(r, 1), self.quarter(r, -1)

def Dfun(lam, A, B, C, D, r, hc):
    f = Flow(lam, A, B, C, D)
    xp, xm = f.xpm(r)
    h = lambda x: sum(mp.re(c) * x ** j for j, c in hc.items())
    return (h(xp) - h(xm)) / (mp.pi * r * r), xp, xm

R = mp.mpf(2) / 25
E1 = dict(e=[0.552, 0.0461, 0.0962, 0.1255], t=[2, -2, mp.mpf(-3) / 4])
E2 = dict(e=[0.552, 0.0462, 0.0964, 0.1077, 0.1597, 0.1751], t=[2, -2, mp.mpf(-1) / 4, -1, mp.mpf(-1) / 3])

def gens1(al, b, c, d):
    a1, a2 = mp.re(al), mp.im(al); b1 = mp.re(b); d1 = mp.re(d)
    return [b1, c * c * a2, c * c * d1 * (3 * a1 + 1) * (a1 - 3) / 3]
def gens2(a, ga, b, d):
    g1, g2 = mp.re(ga), mp.im(ga); b1, b2 = mp.re(b), mp.im(b); d1, d2 = mp.re(d), mp.im(d)
    return [b1, a * a * g2, a * a * d1 * (3 + g1) * (1 - 3 * g1), a * a * b2 * d1 * g1 * (3 + g1),
            a * a * d1 * g1 * (3 + g1) * (4 * a * a * g1 * g1 - d1 * d1 - d2 * d2)]

def test_E(reg, lam, par, taus=(0.3, 0.7, 1.0), verbose=True):
    if reg == 1:
        al, b, c, d = par; A, B, C, D = c * al, b, mp.mpc(c), d; G = gens1(al, b, c, d); cst = E1
    else:
        a, ga, b, d = par; A, B, C, D = mp.mpc(a), b, a * ga, d; G = gens2(a, ga, b, d); cst = E2
    v, hc = lyap(A, B, C, D, 20)
    n = len(G)
    l = [2 * lam] + [cst['t'][i] * G[i] * R ** (2 * (i + 1)) for i in range(n)]
    bound = sum(cst['e'][i] * abs(l[i]) for i in range(n + 1))
    worst = 0
    for tau in taus:
        r = R * mp.sqrt(tau)
        Dv, xp, xm = Dfun(lam, A, B, C, D, r, hc)
        lead = sum(l[i] * mp.mpf(tau) ** i for i in range(n + 1))
        err = abs(Dv - lead)
        ratio = err / bound if bound != 0 else (mp.inf if err > 1e-30 else 0)
        worst = max(worst, ratio)
        if verbose:
            print('   tau=%.2f D=%s lead=%s |D-lead|/bound=%s' % (tau, mp.nstr(Dv, 8), mp.nstr(lead, 8), mp.nstr(ratio, 5)))
    return worst

def rc(rad=1):
    while True:
        z = mp.mpc(random.uniform(-1, 1), random.uniform(-1, 1))
        if abs(z) <= 1: return z * rad

if __name__ == '__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    # --- T1: focal values on the centre components
    print('T1 focal values on centres (max |v_k|, k<=12)')
    for name in ('R', 'H', 'X', 'generic'):
        mx = 0
        for _ in range(3):
            if name == 'R':
                ph = mp.exp(I * random.uniform(0, 6.28))
                A, C, D, B = random.uniform(-1, 1) / ph ** 2, random.uniform(-1, 1) * ph ** 2, I * random.uniform(-1, 1) * ph ** 4, I * random.uniform(-1, 1)
            elif name == 'H':
                C = rc(); A = -mp.conj(C) / 3; D = rc(); B = I * random.uniform(-1, 1)
            elif name == 'X':
                C = rc(1 / 3.); A = 3 * mp.conj(C); D = 2 * abs(C) * mp.exp(I * random.uniform(0, 6.28)); B = 0
            else:
                A, B, C, D = rc(), rc(), rc(), rc()
            v, hc = lyap(A, B, C, D, 13)
            mx = max(mx, max(abs(v[k]) for k in v))
            if name == 'generic':
                print('   generic: v1-2ReB=%s v2+2Im(AC)=%s v3+..=%s' % (mp.nstr(v[1] - 2 * mp.re(B), 3), mp.nstr(v[2] + 2 * mp.im(A * C), 3),
                      mp.nstr(abs(mp.im(v[3])), 3)))
        print('  ', name, mp.nstr(mx, 5))
    # --- T2: Prop cub:E
    print('T2 region I random')
    W = 0
    for _ in range(8):
        par = (rc(), rc(), mp.mpf(random.uniform(0, 1)), rc()); lam = random.uniform(-1, 1) / 400
        W = max(W, test_E(1, lam, par, verbose=False))
    print('   worst ratio', mp.nstr(W, 5))
    print('T2 region I: only G3 != 0 (b1=0, al2=0), lam=0')
    for _ in range(4):
        par = (mp.mpc(random.uniform(-1, 1)), I * random.uniform(-1, 1), mp.mpf(random.uniform(0.2, 1)), rc()); print('  par', par)
        test_E(1, 0, par)
    print('T2 region I: only G2 != 0 (b1=0,d1=0), and extreme corners')
    par = (mp.mpc(1, 1) / mp.sqrt(2), I, mp.mpf(1), I); test_E(1, 0, par)
    par = (mp.mpc(-1, 0), mp.mpc(0, -1), mp.mpf(1), mp.mpc(1, 0)); test_E(1, 0, par)
    par = (mp.mpc(-1/3., 0) + mp.mpf('1e-3'), mp.mpc(0, 1), mp.mpf(1), mp.mpc(1, 0)); test_E(1, 0, par)
    print('T2 region II random')
    W = 0
    for _ in range(8):
        par = (mp.mpf(random.uniform(0, 1)), rc(), rc(), rc()); lam = random.uniform(-1, 1) / 400
        W = max(W, test_E(2, lam, par, verbose=False))
    print('   worst ratio', mp.nstr(W, 5))
    print('T2 region II: only G5 != 0 (b=0, ga=1/3, |D| != 2a/3)')
    for _ in range(4):
        a = mp.mpf(random.uniform(0.3, 1)); par = (a, mp.mpc(1) / 3, mp.mpc(0), rc()); print('  par', par)
        test_E(2, 0, par)
    print('T2 region II: only G4,G5 (ga=1/3, b1=0)')
    for _ in range(3):
        a = mp.mpf(random.uniform(0.3, 1)); par = (a, mp.mpc(1) / 3, I * random.uniform(-1, 1), rc()); print('  par', par)
        test_E(2, 0, par)
    print('T2 region II: near X (all G small), a=1, D=(2/3)e^{i phi}(1+1e-3), ga=1/3+1e-4, b2=1e-3')
    ph = 0.7; par = (mp.mpf(1), mp.mpc(1) / 3 + mp.mpf('1e-4'), I * mp.mpf('1e-3'), mp.mpf(2) / 3 * mp.exp(I * ph) * (1 + mp.mpf('1e-3')))
    test_E(2, 0, par)
    print('T2 region II corners')
    par = (mp.mpf(1), mp.mpc(0, 0), mp.mpc(0, 1), mp.mpc(1, 0)); test_E(2, 0, par)       # C=0
    par = (mp.mpf(1), mp.mpc(1, 0), mp.mpc(0, -1), mp.mpc(-1, 0) ); test_E(2, 0, par)
    par = (mp.mpf(1), mp.mpc(-1, 0), mp.mpc(0, 1), mp.mpc(0.6, 0.8)); test_E(2, 0, par)
    # --- T3: c^2 divisibility of D0 at b1 = 0 (region I) and a^2 (region II)
    print('T3 c^2 scaling: D0(c)/c^2 for c=1e-2,5e-3,2.5e-3 (region I, b1=0), r=R')
    al, b, d = mp.mpc(0.3, -0.8), I * mp.mpf(0.7), mp.mpc(0.5, -0.6)
    for c in ('1e-2', '5e-3', '2.5e-3'):
        c = mp.mpf(c); v, hc = lyap(c * al, b, mp.mpc(c), d, 20)
        Dv, _, _ = Dfun(0, c * al, b, mp.mpc(c), d, R, hc); print('   c=%s D0/c^2=%s' % (c, mp.nstr(Dv / c ** 2, 12)))
    print('T3 a^2 scaling (region II, b1=0)')
    ga = mp.mpc(0.3, -0.8)
    for a in ('1e-2', '5e-3', '2.5e-3'):
        a = mp.mpf(a); v, hc = lyap(mp.mpc(a), b, a * ga, d, 20)
        Dv, _, _ = Dfun(0, mp.mpc(a), b, a * ga, d, R, hc); print('   a=%s D0/a^2=%s' % (a, mp.nstr(Dv / a ** 2, 12)))
