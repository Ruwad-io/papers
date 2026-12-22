"""Non-rigorous check: four limit cycles near X_P, P=1.8, by direct integration of the quadratic field.
Displacement along x=x_c between the forward and the backward half turn; its zeros are the cycles."""
import sys
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, fsolve
P = 1.8; H0 = (2-P)/(2*P)
U, E1, W = 1.8849206e-2, -7.57241e-1, 3.5144820       # direction (u,e1,w); the field uses eps times it
def displacement(h, up, eps):
    A, B, u, e, w = -P, P, eps*U, eps*E1, eps*W
    f = lambda x, y: ((B-2)/4+e*x+(1-B)*y+A*x*x+w*x*y+B*y*y, u-2*x*y)
    xc, yc = fsolve(lambda z: f(*z), [0, .5 if up else -H0], xtol=1e-13)
    sg = 1 if up else -1
    def turn(s):
        def g(t, z):
            v = f(*z); n = s/(1+abs(z[0])+abs(z[1])); return [v[0]*n, v[1]*n]
        r = solve_ivp(g, (0, 400), [xc, yc+sg*h], method='DOP853', rtol=1e-12, atol=1e-14, max_step=.5,
                      events=lambda t, z: z[0]-xc if t > 1e-3 else 1.)
        return next(z[1] for z, t in zip(r.y_events[0], r.t_events[0]) if t > 1e-2 and sg*(z[1]-yc) < 0)
    return turn(1)-turn(-1)
def moments(H, n=400):                                 # calA and calC by Gauss quadrature in rho
    p = P/2; th, w = np.polynomial.legendre.leggauss(n); th = th*np.pi/2; w = w*np.pi/2
    q = np.sqrt(H)*np.sin(th); lo = np.full(n, -60.); hi = np.full(n, 60/(1-p))
    for _ in range(80):
        m = (lo+hi)/2; F = np.exp((1-p)*m)-np.exp(-p*m)-q
        lo = np.where(F < 0, m, lo); hi = np.where(F < 0, hi, m)
    s = np.exp((lo+hi)/2); b = np.cos(th)**2/((1-p)*s+p)*w*2/np.pi
    return b.sum(), (b/s).sum()
def predicted():                                       # zeros of F_- for the same direction
    al = 2*E1+W
    F = lambda l: (lambda m: -W/P+al/2*m[0]+(1+P)*U/H0*m[1])(moments(np.exp(l)))
    g = np.linspace(-6, 5, 200); y = [F(t) for t in g]
    return [float(np.exp(brentq(F, g[i], g[i+1]))) for i in range(199) if y[i]*y[i+1] < 0]
def root(a):
    lo, hi, up, eps = a
    return float(brentq(displacement, lo, hi, args=(up, eps), rtol=1e-4))
def level(h): s = 1+h/H0; return (s-1)**2/s**P
if __name__ == '__main__':
    eps = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-4
    sg = 1+np.exp(np.linspace(np.log(.3), np.log(3000), 9)); gl = H0*(sg-1); gu = np.geomspace(1e3, 2e4, 9)
    with ProcessPoolExecutor(4) as ex:
        dl = list(ex.map(displacement, gl, [False]*9, [eps]*9)); du = list(ex.map(displacement, gu, [True]*9, [eps]*9))
        jobs = [(g[i], g[i+1], up, eps) for g, d, up in ((gl, dl, False), (gu, du, True)) for i in range(8) if d[i]*d[i+1] < 0]
        rt = list(ex.map(root, jobs))
    print('eps', eps, 'u,e1,w', eps*U, eps*E1, eps*W)
    print('lower cycles, level H:', [round(level(r), 3) for r, j in zip(rt, jobs) if not j[2]], ' zeros of F_-:', [round(z, 3) for z in predicted()])
    print('upper cycles, y-y_c:', [round(r, 1) for r, j in zip(rt, jobs) if j[2]])
