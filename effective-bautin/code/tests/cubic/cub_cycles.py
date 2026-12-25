"""Referee: explicit numerical examples for thm:cubic (illustration, not a proof).
 Region II: five zeros of D in tau <= 0.09 (cycles crossing the real axis at r <= 0.024 < 1/40);
 Region I : three zeros, and a scan for a fourth one up to r = R' = 0.092."""
import mpmath as mp, sys
from cub_num import lyap, Flow, R, I
mp.mp.dps = 60
def Dval(lam, A, B, C, D, tau):
    v, hc = lyap(A, B, C, D, 20)
    f = Flow(lam, A, B, C, D, order=40)
    r = R * mp.sqrt(tau); xp, xm = f.xpm(r)
    h = lambda x: sum(mp.re(c) * x ** j for j, c in hc.items())
    return (h(xp) - h(xm)) / (mp.pi * r * r)
def newton(F, p, n_it=6):
    n = len(p)
    for it in range(n_it):
        F0 = F(p); J = mp.matrix(n, n)
        for j in range(n):
            q = list(p); hstep = abs(p[j]) * mp.mpf('1e-12') if p[j] != 0 else mp.mpf('1e-30'); q[j] += hstep
            Fj = F(q)
            for i in range(n): J[i, j] = (Fj[i] - F0[i]) / hstep
        dp = mp.lu_solve(J, -mp.matrix(F0))
        p = [p[i] + dp[i] for i in range(n)]
        print('   newton it', it, 'max|F| before step', mp.nstr(max(abs(x) for x in F0), 5), 'rel step', mp.nstr(max(abs(dp[i] / p[i]) for i in range(n)), 5), flush=True)
    return p
def esym(xs):
    e = [mp.mpf(1)]
    for x in xs:
        e = [1] + [e[i] + x * e[i - 1] for i in range(1, len(e))] + [x * e[-1]]
    return e
def scan(fun, taus):
    vals = [fun(t) for t in taus]; ch = [(taus[i], taus[i + 1]) for i in range(len(vals) - 1) if vals[i] * vals[i + 1] < 0]
    return ch, vals
which = sys.argv[1]
if which == '2':
    print('REGION II: a=1, gamma=1/3-eps3+i*gamma2, B=b1+i*b2, D=d1+i*d2')
    roots = [mp.mpf(x) for x in ('0.012', '0.03', '0.05', '0.07', '0.09')]
    d1 = mp.mpf('0.5'); d2 = mp.sqrt(mp.mpf(4) / 9 - d1 ** 2 - mp.mpf('0.1'))
    G5 = d1 * (mp.mpf(1) / 3) * (mp.mpf(10) / 3) * mp.mpf('0.1'); t = [2, -2, mp.mpf(-1) / 4, -1, mp.mpf(-1) / 3]
    l5 = t[4] * G5 * R ** 10; e = esym(roots)          # prod (tau - tau_k) = sum (-1)^(5-i) e_{5-i} tau^i
    l = [l5 * (-1) ** (5 - i) * e[5 - i] for i in range(6)]
    G = [None] + [l[i] / (t[i - 1] * R ** (2 * i)) for i in range(1, 5)]
    p0 = [l[0] / 2, G[1], G[2], G[3] / (10 * d1), G[4] * 9 / (10 * d1)]          # lam, b1, gamma2, eps3, b2
    def par(p):
        lam, b1, g2, e3, b2 = p
        return lam, mp.mpc(1), mp.mpc(b1, b2), mp.mpc(mp.mpf(1) / 3 - e3, g2), mp.mpc(d1, d2)
    F = lambda p: [Dval(*par(p), tk) for tk in roots]
    print('  initial guess (leading polynomial):', [mp.nstr(x, 8) for x in p0])
    p = newton(F, p0, 5)
    print('  solution lam, b1, gamma2, eps3, b2 =', [mp.nstr(x, 12) for x in p])
    lam, A, B, C, D = par(p)
    print('  moduli |A|,|B|,|C|,|D| =', [mp.nstr(abs(x), 6) for x in (A, B, C, D)])
    g1 = mp.re(C)
    G5v = d1 * g1 * (3 + g1) * (4 * g1 ** 2 - d1 ** 2 - d2 ** 2)
    print('  G5 =', mp.nstr(G5v, 8), ' |lam|/|G5| =', mp.nstr(abs(lam / G5v), 5), ' (cub:cor:five: <= 3e-17)')
    taus = [mp.mpf(k) / 250 for k in range(1, 26)] + [mp.mpf(k) / 50 for k in range(6, 67)]
    ch, vals = scan(lambda tt: Dval(lam, A, B, C, D, tt), taus)
    print('  sign changes of D on tau in (0, 1.32] (r up to R\'=0.092):', len(ch)); print('  ', [(mp.nstr(a, 4), mp.nstr(b, 4)) for a, b in ch])
    print('  r = R sqrt(tau) at the zeros:', [mp.nstr(R * mp.sqrt(x), 5) for x in roots], ' 1/40 = 0.025')
else:
    print('REGION I: c=1, alpha=i*alpha2, B=b1+0.3i, D=0.5+0.2i')
    roots = [mp.mpf(x) for x in ('0.02', '0.05', '0.09')]
    d = mp.mpc('0.5', '0.2'); G3 = mp.mpf(1) / 3 * mp.mpf('0.5') * 1 * (-3); t = [2, -2, mp.mpf(-3) / 4]
    l3 = t[2] * G3 * R ** 6; e = esym(roots); l = [l3 * (-1) ** (3 - i) * e[3 - i] for i in range(4)]
    p0 = [l[0] / 2, l[1] / (t[0] * R ** 2), l[2] / (t[1] * R ** 4)]       # lam, b1, alpha2
    def par(p):
        lam, b1, a2 = p
        return lam, mp.mpc(0, a2), mp.mpc(b1, mp.mpf('0.3')), mp.mpc(1), d
    F = lambda p: [Dval(*par(p), tk) for tk in roots]
    print('  initial guess:', [mp.nstr(x, 8) for x in p0])
    p = newton(F, p0, 5)
    print('  solution lam, b1, alpha2 =', [mp.nstr(x, 12) for x in p])
    lam, A, B, C, D = par(p)
    taus = [mp.mpf(k) / 250 for k in range(1, 26)] + [mp.mpf(k) / 50 for k in range(6, 67)]
    ch, vals = scan(lambda tt: Dval(lam, A, B, C, D, tt), taus)
    print('  sign changes of D on tau in (0, 1.32]:', len(ch)); print('  ', [(mp.nstr(a, 4), mp.nstr(b, 4)) for a, b in ch])
