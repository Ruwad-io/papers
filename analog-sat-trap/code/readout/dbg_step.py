import numpy as np, json
from ia import I
import funnel as FN
from try_funnel import box
Z = box([0.03,-0.03,0.05,-0.05], 0.005, [-0.3,0.3,-0.45,0.45], 0.01, 0.002, 0.002)
x0, h = 3.0, 0.01
F0 = FN.rhs(I(x0), Z)
np.set_printoptions(precision=4, linewidth=200)
print('F0 lo', F0.lo[:,0]); print('F0 hi', F0.hi[:,0]); print('width', (F0.hi-F0.lo)[:,0])
ok, Zn, Y = FN.step(x0, h, Z)
print(ok, 'new width', (Zn.hi-Zn.lo)[:,0], 'old', (Z.hi-Z.lo)[:,0])
