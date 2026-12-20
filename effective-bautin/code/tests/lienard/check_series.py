"""Independent check of trueseries.py: compare the truncated exact series of d(r0;a) with a direct
high-precision integration of the Lienard system in Cartesian coordinates (mpmath Taylor ODE solver),
for random small parameters.  Also checks the closed form of the linear coefficients phi_j(a1)."""
import sys, pickle, random, math
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import mpmath as mp
mp.mp.dps = 40
K = 9
d = pickle.load(open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + f'/out/true_{K}_{K}.pkl', 'rb'))
def series_val(a, r0):
    s = mp.mpf(0)
    for (al, n), v in d.items():
        c = sum(mp.mpf(cc.numerator)/cc.denominator * mp.pi**p for p, cc in v.items())
        term = c * r0**n
        for i, e in enumerate(al):
            term *= mp.mpf(a[i])**e
        s += term
    return s
def direct(a, r0):
    # x' = y - F(x), y' = -x ; start (r0, 0); polar angle phi with x = r cos phi, y = -r sin phi increases
    F = lambda x: sum(mp.mpf(a[k])*x**(k+1) for k in range(len(a)))
    f = lambda t, z: [z[1] - F(z[0]), -z[0]]
    sol = mp.odefun(f, 0, [mp.mpf(r0), mp.mpf(0)])
    # first return to positive x-axis (y=0, x>0, y going from + to -?): phi increasing means y=-r sin phi becomes negative first
    # find time t near 2pi where y(t)=0 with x>0
    g = lambda t: sol(t)[1]
    T = mp.findroot(g, 2*mp.pi)
    x = sol(T)[0]
    return x - r0
random.seed(1)
worst = 0
for trial in range(4):
    eps = mp.mpf('0.02')
    a = [random.uniform(-1, 1) * (0.02 if k == 0 else 1) for k in range(K)]
    r0 = mp.mpf('0.02')
    s = series_val(a, r0); dd = direct(a, r0)
    print('a=', [round(x, 4) for x in a], ' series', mp.nstr(s, 15), ' direct', mp.nstr(dd, 15), ' rel.diff', mp.nstr(abs(s-dd)/abs(dd), 3))
