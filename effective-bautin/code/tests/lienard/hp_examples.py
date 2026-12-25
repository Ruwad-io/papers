"""Independent numerical check (NOT part of the proof): examples with the maximal number N of small
limit cycles inside the certified disc D(rho_N).  The displacement d(r0) = r(2pi) - r0 is computed by
direct high-precision integration of the polar Lienard equation
     dr/dphi = - r c^2 G(r c) / (1 + s c G(r c)),   G(x) = F(x)/x,
with mpmath's Taylor ODE solver (mp.dps = 40), and the sign changes of d on (0, rho_N) are counted.
One value per example is cross-checked with the Cartesian system x' = y - F(x), y' = -x."""
import mpmath as mp
from math import comb
mp.mp.dps = 40
RHO = {1: mp.mpf(1)/36, 2: mp.mpf(1)/66, 3: mp.mpf(1)/135, 4: mp.mpf(1)/350, 5: mp.mpf(1)/570}
import os
mp.mp.dps = int(os.environ.get("DPS", "40"))

def make_F(N, roots, even):
    # first-order (Melnikov) polynomial  sum_j kappa_j a_{2j+1} r^{2j} = kappa_N prod (r^2 - r_i^2)
    kap = [-2*mp.pi*comb(2*j+2, j+1)/mp.mpf(4)**(j+1) for j in range(N+1)]
    poly = [mp.mpf(1)]                       # coefficients in s = r^2, increasing powers
    for ri in roots:
        new = [mp.mpf(0)]*(len(poly)+1)
        for i, c in enumerate(poly):
            new[i+1] += c; new[i] -= c*ri**2
        poly = new
    a = {}
    for j in range(N+1):
        a[2*j+1] = kap[N]*poly[j]/kap[j]     # a_{2N+1} = 1
    for k, v in even.items(): a[k] = mp.mpf(v)
    return a

def disp_polar(a, r0):
    def G(x): return sum(c*x**(k-1) for k, c in a.items())
    def f(phi, r):
        c, s = mp.cos(phi), mp.sin(phi)
        g = G(r*c)
        return -r*c*c*g/(1 + s*c*g)
    sol = mp.odefun(f, 0, r0)
    return sol(2*mp.pi) - r0

def disp_cart(a, r0):
    F = lambda x: sum(c*x**k for k, c in a.items())
    sol = mp.odefun(lambda t, z: [z[1]-F(z[0]), -z[0]], 0, [r0, mp.mpf(0)])
    T = mp.findroot(lambda t: sol(t)[1], 2*mp.pi)
    return sol(T)[0] - r0

import sys
for N in [int(x) for x in sys.argv[1:]]:
    rho = RHO[N]
    roots = [rho*(mp.mpf(1)/4 + mp.mpf(i)*(mp.mpf(3)/4 - mp.mpf(1)/8)/max(N-1, 1)) for i in range(N)] if N > 1 else [rho/2]
    even = {2: 0.5, 2*N+2: -0.5} if N > 1 else {2: 0.5, 4: -0.5}
    a = make_F(N, roots, even)
    print(f"N={N}  rho_N={mp.nstr(rho,6)}  target amplitudes {[mp.nstr(x,5) for x in roots]}")
    print("   F coefficients:", {k: mp.nstr(v, 6) for k, v in sorted(a.items())})
    assert all(abs(v) <= 1 for k, v in a.items() if k >= 2)
    pts = [rho*mp.mpf(t)/24 for t in range(1, 25)]
    vals = [disp_polar(a, r) for r in pts]
    changes = [(mp.nstr(pts[i],5), mp.nstr(pts[i+1],5)) for i in range(len(pts)-1) if vals[i]*vals[i+1] < 0]
    print(f"   sign changes of d on (0, rho_N] (24 points): {len(changes)} in {changes}")
    # locate zeros precisely
    zs = []
    for (u, v) in changes:
        z = mp.findroot(lambda r: disp_polar(a, r), (mp.mpf(u), mp.mpf(v)), solver='anderson', tol=mp.mpf(10)**-30)
        zs.append(z)
    print("   zeros of d (limit cycles crossing the positive x-axis):", [mp.nstr(z, 10) for z in zs])
    r0 = pts[len(pts)//2]
    dp, dc = disp_polar(a, r0), disp_cart(a, r0)
    print(f"   cross-check at r0={mp.nstr(r0,5)}: polar {mp.nstr(dp,12)}  cartesian {mp.nstr(dc,12)}  rel.diff {mp.nstr(abs(dp-dc)/abs(dp),3)}")
    print(f"   result: {len(zs)} small limit cycles in D(rho_{N}) = Theorem A bound N = {N}: {'attained' if len(zs)==N else 'NOT attained'}", flush=True)
