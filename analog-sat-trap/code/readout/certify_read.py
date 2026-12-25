#!/usr/bin/env python3
"""Computer-assisted proof (interval arithmetic, outward rounding; moving-box funnel of funnel.py):
for every initial condition with s(0) in the box c +- r and every clause weight a_m(0) in [1-d, 1+d],
the solution of the ERT system for the tetrahedron READS the model (+,+,+,+): at some grid time x_n
the enclosure of every spin is contained in (0, infinity).
Usage: certify_read.py c1,c2,c3,c4 r d"""
import sys, numpy as np
from ia import I, check
import funnel as FN
c = np.array([float(v) for v in sys.argv[1].split(',')]); r = float(sys.argv[2]); d = float(sys.argv[3])
slo = (I(c) - I(r)).lo[:, None]; shi = (I(c) + I(r)).hi[:, None]
Z = FN.initial_box(slo, shi, d)
x = 1.0; h = 0.002
print(f'box: s(0) in {slo[:,0]} .. {shi[:,0]}, |a_m(0)-1| <= {d}')
found = None
for n in range(2000):
    x1 = x + h; assert x + (x1 - x) == x1
    ok, Zn, Y = FN.step(x, x1 - x, Z)
    if not ok[0]:
        print('step failed at x =', x); break
    check(I(Zn.lo, Zn.hi))
    Z = Zn; x = x1
    if n % 25 == 0: print(f"x={x:.3f} s lo {Z.lo[0:4,0].round(4)} hi {Z.hi[0:4,0].round(4)} width {np.max(Z.hi-Z.lo):.2e}", flush=True)
    if np.all(Z.lo[0:4, 0] > 0):
        found = x; break
if found:
    print(f'CERTIFIED: at x = {found!r} (t = 8 log x = {8*np.log(found):.4f}) every spin enclosure is positive:')
    print('   s lower bounds', Z.lo[0:4, 0], ' upper bounds', Z.hi[0:4, 0])
else:
    print('not certified')
