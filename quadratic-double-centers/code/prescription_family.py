"""Non-rigorous check of Theorem 21: prescribed cycles for every P (table of Section 15).
The upper conditions are solved for (u,t) with w=-v=eps, then the lower cycle is located and compared with the law.
Needs numpy, scipy, numba.  Usage: python3 prescription_family.py [P ...]"""
import sys
from math import exp, log, pi, sqrt
import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import beta
# Dormand-Prince 5(4)
ROWS = ((1/5,), (3/40, 9/40), (44/45, -56/15, 32/9), (19372/6561, -25360/2187, 64448/6561, -212/729),
        (9017/3168, -355/33, 46732/5247, 49/176, -5103/18656), (35/384, 0, 500/1113, 125/192, -2187/6784, 11/84))
TAB = np.zeros((7, 6))
for i, row in enumerate(ROWS): TAB[i+1, :len(row)] = row
ERR = np.array([71/57600, 0, -71/16695, 71/1920, -17253/339200, 22/525, -1/40])
@njit
def rhs(x, l, P, by_x, sg):
    """field in (x, l=log y); by_x: derivative of l with respect to x"""
    A, B, u, e1, w = P; y = np.exp(l)
    fx = (B-2)/4+e1*x+(1-B)*y+A*x*x+w*x*y+B*y*y; fl = u/y-2*x
    if by_x: return 1., fl/fx
    s = sg/(1+abs(x)+y); return fx*s, fl*s
@njit
def half_turn(l, P, sg, TAB, ERR):
    """log-height of the next crossing of x=0 from (0, exp l)"""
    x = 0.; h = 1e-3; k = np.zeros((7, 2))
    for _ in range(200000):
        for i in range(7):
            X = x; Y = l
            for j in range(i): X += h*TAB[i, j]*k[j, 0]; Y += h*TAB[i, j]*k[j, 1]
            k[i, 0], k[i, 1] = rhs(X, Y, P, False, sg)
        ex = h*np.sum(ERR*k[:, 0]); el = h*np.sum(ERR*k[:, 1])
        E = max(abs(ex)/(1e-11*(1+abs(x))), abs(el)/1e-11)
        if E <= 1:
            if x != 0 and x*X <= 0:            # last step with x as the independent variable
                d = -x/20
                for _q in range(20):
                    b1 = rhs(x, l, P, True, 1.)[1]; b2 = rhs(x+d/2, l+d/2*b1, P, True, 1.)[1]
                    b3 = rhs(x+d/2, l+d/2*b2, P, True, 1.)[1]; b4 = rhs(x+d, l+d*b3, P, True, 1.)[1]
                    l += d*(b1+2*b2+2*b3+b4)/6; x += d
                return l
            x = X; l = Y
            if l < -40: return -1e3            # no crossing: the orbit has gone to y=0
        h = min(h*min(4., max(.2, .9*(E+1e-30)**-.2)), .05)
    return np.nan
def displacement(p, par):
    P = np.array(par, float)
    return half_turn(log(1/p), P, 1., TAB, ERR)-half_turn(log(1/p), P, -1., TAB, ERR)
def params(A, u, t, v, w):
    B = v-A; L = sqrt(B*(A+2)/(A*(B-2))); return A, B, u, (t-w)/(2*L), w
def reflect(par):
    A, B, u, e, w = par; n = sqrt(B/(2-B)); return (A, 2-B, -n**3*u, n*e, -w/n), n
NODES, WEIGHTS = np.polynomial.legendre.leggauss(400); T = (NODES+1)/2; WT = WEIGHTS/2
class Family:
    """closed forms at X_P: R_{-1}, R_gamma, K_P, V, W and the constant c_P"""
    def __init__(s, P):
        s.P, s.Q, s.h0 = P, 2-P, (2-P)/(2*P); s.g0 = s.G(.5)
        s.c = (1+P)*beta(1/P+.5, 1.5)/(pi*s.h0**(2/P))
    def G(s, y): return s.P/s.Q*y**-s.P*(y+s.h0)**2
    def moment(s, x, k):                       # integral of y^(k-P/2-1) sqrt(1-G/h) dy, h=G(1/2)e^x
        h = s.g0*exp(x); lg = lambda e: log(s.G(exp(e))/h)
        a = brentq(lg, -(x+5)/s.P-5, log(.5)); b = brentq(lg, log(.5), (x+5)/s.Q+5); r = 0
        for e0, sg in ((a, 1), (b, -1)):
            L = abs((a+b)/2-e0); y = np.exp(e0+sg*L*T**2)
            r += np.sum(WT*2*T*L*y**(k-s.P/2)*np.sqrt(np.maximum(0, 1-s.G(y)/h)))
        return r
    def f(s, x): return exp(-x/2)*s.moment(x, 0) if x > 1e-9 else 0.
    def R(s, x):
        rg = (s.moment(x, -1)/s.moment(x, 0)-2)*s.P*s.Q/4; t = T*x
        return np.sum(WT*x*np.exp(t-x)*np.array([s.f(z) for z in t]))/s.f(x), rg
    def at(s, p): return s.R(log(s.G(1/p)/s.g0))
    def K(s, p1, p2):
        a, b = s.at(p1), s.at(p2); return (a[0]-b[0])/(a[1]-b[1])/(4*(1+s.P))
    def VW(s, p):
        r = s.at(p); V = -1/(2*(1+s.P)*(2+4*r[1]/(s.P*s.Q))); return V, V*(1-r[0])/(s.P*s.Q)
def upper_pair(F, A, v, w, p1, p2):            # Newton iteration for (u,t)
    (V1, W1), (V2, W2) = F.VW(p1), F.VW(p2); z = v*w
    t = -z*(W2-W1)/(V2-V1); u = -t*V1-z*W1; c = np.array([u, t])
    f = lambda c: np.array([displacement(p, params(A, c[0], c[1], v, w)) for p in (p1, p2)])
    h = np.array([max(abs(u), 1e-3*abs(z)), abs(t)+1e-3*abs(z)])*1e-2
    for _ in range(12):
        r = f(c); J = np.array([(f(c+[h[0], 0])-r)/h[0], (f(c+[0, h[1]])-r)/h[1]]).T
        d = np.linalg.solve(J, r); c = c-d
        if abs(d[0]/c[0]) < 1e-8: break
    return c
def lower_cycles(par, lo, hi):
    R, n = reflect(par); g = np.geomspace(lo, hi, 25)/n**2; d = [displacement(p, R) for p in g]; out = []
    for i in range(24):
        if d[i]*d[i+1] < 0:
            a, b = g[i], g[i+1]
            for _ in range(45):
                m = sqrt(a*b)
                if displacement(m, R)*d[i] > 0: a = m
                else: b = m
            out.append(a*n*n)
    return out
if __name__ == '__main__':
    for P in [float(a) for a in sys.argv[1:]] or [.7, 1., 1.3, 1.7]:
        for p1, p2 in ((.5, 1.), (.1, .3)):
            for eps in (.03, .01, .003):
                A = -P-eps; F = Family(-A); k = F.K(p1, p2); lam = -(A+2)/A
                c = upper_pair(F, A, -eps, eps, p1, p2); q = (F.c*eps*k)**(1/lam)
                found = lower_cycles(params(A, c[0], c[1], -eps, eps), q/20, min(20*q, .9/F.h0))
                print('P', P, 'p1,p2', p1, p2, 'eps', eps, ' u ratio %.4f' % (c[0]/(.5*eps*eps*k)),
                      ' q^lambda ratio', [float(round((z/q)**lam, 4)) for z in found], ' q (law) %.2e' % q, flush=True)
