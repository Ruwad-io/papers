#!/usr/bin/env python3
"""Checks for Section 'General formulas, other weight laws and threshold read-outs' (sec:general).
Exact arithmetic (sympy/Fractions) where possible; numerics (scipy) only as sanity checks.
 (1) F_5: 22 distinct clauses, unique model y*=(+,-,-,+,+), connected.
 (2) C^T 1 = 0, G = 12 I + 2 v v^T (s-frame), spectral pairs (22,18),(12,12),(10,12); 2G-D > 0.
 (3) table (a,c) for the four laws, orderings a_V>a_W>a_T, c_V>=c_W>=c_T, mu_V<mu_W<mu_T.
 (4) Q(1)>0 cases, the K/V exception Q(9/8)>0 and the bound 1-a/8-c/128>0.
 (5) the closed form for mu=1 solves the profile equation (symbolic).
 (6) numerical profiles: first zeros z_V<z_W<z_T, no second zero on V,W up to x=60; read-out gaps.
 (7) parity systems: G = 4 diag(r_i), C^T 1 = 0 (random systems).
 (8) replicator identities (symbolic, 3 clauses).
 (9) nonlinear simulations of the four laws from eps=0.02 up to T=60..200 (the aK law makes a(t) grow exponentially, so longer horizons are stiff): no threshold read-out on a fine grid (sanity only).
"""
import itertools, sys
from fractions import Fraction as Fr
import sympy as sp
import numpy as np

OK = True
def rep(name, c):
    global OK
    print(("PASS " if c else "FAIL ") + name); OK = OK and c

# (1)
rows = []
def parity(tr):
    for sg in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]:
        r = [0]*5
        for i, s in zip(tr, sg): r[i] = s
        rows.append(r)
for i in range(5): parity((i, (i+1) % 5, (i+2) % 5))
for sg in [(1,1,-1),(-1,-1,1)]:
    r = [0]*5
    for i, s in zip((0,1,3), sg): r[i] = s
    rows.append(r)
Cs = [r[:] for r in rows]                       # s-frame
Cy = [[r[0], -r[1], -r[2], r[3], r[4]] for r in rows]   # y-frame (columns 1,2 reversed)
rep("F_5 has 22 distinct clauses", len(set(map(tuple, Cy))) == 22)
def sat(C, y): return all(any(c != 0 and c == yi for c, yi in zip(r, y)) for r in C)
models = [y for y in itertools.product([-1, 1], repeat=5) if sat(Cy, y)]
rep("F_5 has the unique model (+,-,-,+,+)", models == [(1, -1, -1, 1, 1)])
import networkx as nx
g = nx.Graph(); g.add_nodes_from(range(5))
for r in Cy:
    sup = [i for i in range(5) if r[i]]
    g.add_edges_from(itertools.combinations(sup, 2))
rep("F_5 is connected", nx.is_connected(g))

# (2)
C = sp.Matrix(Cs)
G = C.T * C
v = sp.Matrix([1, 1, 0, -1, 0])
rep("C^T 1 = 0", C.T * sp.ones(22, 1) == sp.zeros(5, 1))
rep("G = 12 I + 2 v v^T", G == 12 * sp.eye(5) + 2 * v * v.T)
D = sp.diag(*[G[i, i] for i in range(5)])
H = 2 * G - D
basis = {'V': [v], 'W': [sp.Matrix([0,0,1,0,0]), sp.Matrix([0,0,0,0,1])],
         'T': [sp.Matrix([1,-1,0,0,0]), sp.Matrix([1,1,0,2,0])]}
pairs = {}
okeig = True
for k, vs in basis.items():
    for w in vs:
        h = (H * w); gg = (G * w)
        lam_h = (w.T * h)[0] / (w.T * w)[0]; lam_g = (w.T * gg)[0] / (w.T * w)[0]
        if h != lam_h * w or gg != lam_g * w: okeig = False
        pairs[k] = (lam_h, lam_g)
rep("eigen-pairs of (2G-D,G): V(22,18) W(12,12) T(10,12)", okeig and pairs == {'V': (22, 18), 'W': (12, 12), 'T': (10, 12)})
rep("2G-D positive definite", all(ev > 0 for ev in H.eigenvals()))

# (3)
kap = Fr(1, 8)
laws = {'aK': (1, lambda u: u, lambda u: 1), 'aK2': (1, lambda u: u*u, lambda u: 2*u),
        'K': (0, lambda u: u, lambda u: 1), 'K2': (0, lambda u: u*u, lambda u: 2*u)}
expected = {'aK': {'V': (Fr(11,2), Fr(9,2)), 'W': (3, 3), 'T': (Fr(5,2), 3)},
            'aK2': {'V': (44, 72), 'W': (24, 48), 'T': (20, 48)},
            'K': {'V': (Fr(11,4), Fr(9,8)), 'W': (Fr(3,2), Fr(3,4)), 'T': (Fr(5,4), Fr(3,4))},
            'K2': {'V': (22, 18), 'W': (12, 12), 'T': (10, 12)}}
tab = {}
for name, (th, f, fp) in laws.items():
    h = 2 - th; lam = Fr(1 - th, h); ell = f(kap)
    pre = 2 * kap**2 / (h * ell); fac = kap * fp(kap) / (h * ell)
    tab[name] = {}
    for k in 'VWT':
        a = pre * int(pairs[k][0]); c = pre * fac * int(pairs[k][1])
        tab[name][k] = (a, c, lam, lam + c / a)
    rep(f"law {name}: (a,c) table", all(tab[name][k][:2] == tuple(map(Fr, expected[name][k])) for k in 'VWT'))
    t = tab[name]
    rep(f"law {name}: orderings a, c, mu", t['V'][0] > t['W'][0] > t['T'][0] and t['V'][1] >= t['W'][1] >= t['T'][1]
        and t['V'][3] < t['W'][3] < t['T'][3])

# (4)
def Q(a, c, lam, x): return Fr(a)**2/4 - (Fr(c) + lam*Fr(a)/2)/x - lam*(2-lam)/(4*x*x)
okq = True
for name in laws:
    for k in 'VW':
        a, c, lam, mu = tab[name][k]
        if mu == 1: continue
        if name == 'K' and k == 'V':
            okq &= Q(a, c, lam, Fr(1)) < 0 and Q(a, c, lam, Fr(9, 8)) > 0 and 1 - a/8 - c/128 > 0
        else:
            okq &= Q(a, c, lam, Fr(1)) > 0
rep("Q(1)>0 except K/V; there Q(9/8)>0 and 1-a/8-c/128>0", okq)
rep("mu_W = 1 exactly for laws aK and K", tab['aK']['W'][3] == 1 and tab['K']['W'][3] == 1)

# (5)
x, u, a, lam = sp.symbols('x u a lam', positive=True)
for lamv in [0, sp.Rational(1, 2)]:
    c = (1 - lamv) * a  # mu = lam + c/a = 1
    I = sp.Integral(sp.exp(a*(u-1)) * u**(lamv-2), (u, 1, x))
    F = x**(1-lamv) * sp.exp(-a*(x-1)) * (1 - (1-lamv) * I)
    expr = sp.diff(F, x, 2) + (a + lamv/x) * sp.diff(F, x) + (c + lamv*a)/x * F
    expr = sp.simplify(expr.doit())
    F1 = F.subs(x, 1).doit(); dF1 = sp.diff(F, x).doit().subs(x, 1)
    rep(f"closed form for mu=1 (lambda={lamv}) solves the profile ODE with F(1)=1, F'(1)=-a",
        sp.simplify(expr) == 0 and sp.simplify(F1 - 1) == 0 and sp.simplify(dF1 + a) == 0)

# (6)
from scipy.integrate import solve_ivp
okz = True; okgap = True
for name in laws:
    zs = {}; sols = {}
    for k in 'VWT':
        a_, c_, l_, _ = map(float, tab[name][k])
        fun = lambda xx, Y, a_=a_, c_=c_, l_=l_: [Y[1], -(a_ + l_/xx)*Y[1] - (c_ + l_*a_)/xx*Y[0]]
        sol = solve_ivp(fun, [1, 60], [1.0, -a_], rtol=1e-11, atol=1e-14, dense_output=True)
        xs = np.linspace(1, 60, 200001); F = sol.sol(xs)[0]
        # rescale by x^mu to avoid underflow issues in sign detection
        ch = np.where(np.sign(F[1:]) != np.sign(F[:-1]))[0]
        zs[k] = xs[ch] if len(ch) else []
        sols[k] = sol
    if not (len(zs['V']) == 1 and len(zs['W']) == 1 and len(zs['T']) >= 1 and zs['V'][0] < zs['W'][0] < zs['T'][0]):
        okz = False
    xs = np.linspace(1, 60, 20001)
    FV, FW, FT = (sols[k].sol(xs)[0] for k in 'VWT')
    y = np.array([FV - FT/2, -FV - FT/2, FW, -FV, -FW])
    inc = np.maximum(y[2] - y[4], y[1] - y[0])          # >0 excludes increasing read-out
    dec = np.maximum(y[3] - y[1], y[3] - y[2])          # >0 excludes decreasing read-out
    scale = xs ** (-float(tab[name]['T'][3]))
    if not (np.all(inc > 0) and np.all(dec > 0)): okgap = False
    print(f"   law {name}: zeros V {zs['V'][0]:.4f} W {zs['W'][0]:.4f} T {zs['T'][0]:.4f}; min gaps/x^-mu_T inc {np.min(inc/scale):.3e} dec {np.min(dec/scale):.3e}")
rep("linear profiles: z_V<z_W<z_T, one zero on V and W up to x=60 (numerical)", okz)
rep("linear profiles: both read-outs excluded on [1,60] (numerical)", okgap)

# (7)
rng = np.random.default_rng(1)
okpar = True
for _ in range(30):
    N = int(rng.integers(3, 9)); E = [tuple(sorted(rng.choice(N, 3, replace=False))) for _ in range(int(rng.integers(2, 8)))]
    covered = set(i for e in E for i in e)
    R = []
    for e in E:
        for sg in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]:
            r = [0]*N
            for i, s in zip(e, sg): r[i] = s
            R.append(r)
    Cm = np.array(R); Gm = Cm.T @ Cm
    r_i = np.array([sum(i in e for e in E) for i in range(N)])
    okpar &= np.all(Cm.T @ np.ones(len(R)) == 0) and np.array_equal(Gm, 4 * np.diag(r_i))
rep("parity systems: C^T 1 = 0 and G = 4 diag(r_i)", okpar)

# (8)
s1, s2, s3 = sp.symbols('s1 s2 s3'); a1, a2, a3 = sp.symbols('a1 a2 a3', positive=True)
Kf = [sp.Rational(1,8)*(1-s1)*(1-s2)*(1-s3), sp.Rational(1,8)*(1-s1)*(1+s2)*(1+s3), sp.Rational(1,8)*(1+s1)*(1-s2)*(1+s3)]
avec = [a1, a2, a3]; As = sum(avec); w = [ai/As for ai in avec]
adot = [ai*Ki for ai, Ki in zip(avec, Kf)]
wdot = [sum(sp.diff(wi, aj)*adj for aj, adj in zip(avec, adot)) for wi in w]
Kbar = sum(wi*Ki for wi, Ki in zip(w, Kf))
rep("replicator: dw_m/dt = w_m (K_m - Kbar)", all(sp.simplify(wd - wi*(Ki - Kbar)) == 0 for wd, wi, Ki in zip(wdot, w, Kf)))
rep("replicator: dA/dt = A Kbar", sp.simplify(sum(adot) - As*Kbar) == 0)
p = [sp.Rational(1,2), sp.Rational(1,3), sp.Rational(1,6)]
KL = sum(pi*sp.log(pi/wi) for pi, wi in zip(p, w))
dKL = sum(sp.diff(KL, aj)*adj for aj, adj in zip(avec, adot))
rep("replicator: d KL(p||w)/dt = <w-p, K>", sp.simplify(dKL - sum((wi-pi)*Ki for wi, pi, Ki in zip(w, p, Kf))) == 0)

# (9)
Cyn = np.array(Cy, dtype=float)
def field(t, z, th, j):
    y = z[:5]; aa = z[5:]
    fac = 1 - Cyn * y
    K = 0.125 * np.prod(np.where(Cyn != 0, fac, 1.0), axis=1)
    grad = np.sum((aa * 2 * K * K)[:, None] * (-Cyn) / np.where(Cyn != 0, fac, 1.0), axis=0)
    return np.concatenate([-grad, aa**th * K**j])
okns = True
eps = 0.02
y0 = eps * np.array([0.5, -1.5, 1, -1, -1])
for (th, j, name, T) in [(1, 1, 'aK', 60), (1, 2, 'aK2', 200), (0, 1, 'K', 100), (0, 2, 'K2', 200)]:
    sol = solve_ivp(field, [0, T], np.concatenate([y0, np.ones(22)]), args=(th, j), method='LSODA', rtol=1e-9, atol=1e-13, dense_output=True)
    ts = np.linspace(0, T, 20001); Y = sol.sol(ts)[:5]
    inc_ok = np.min(Y[[0, 3, 4]], axis=0) < np.max(Y[[1, 2]], axis=0)
    dec_ok = np.max(Y[[0, 3, 4]], axis=0) > np.min(Y[[1, 2]], axis=0)
    good = bool(np.all(inc_ok) and np.all(dec_ok))
    print(f"   law {name}: |y(T)| = {np.max(np.abs(Y[:, -1])):.2e}, read-outs excluded on grid: {good}")
    okns &= good and np.max(np.abs(Y[:, -1])) < eps
rep("nonlinear simulations (eps=0.02, a(0)=1): no threshold read-out on the grid, spins decay (sanity only)", okns)

print("ALL PASS" if OK else "SOME FAIL")
sys.exit(0 if OK else 1)
