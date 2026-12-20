import numpy as np
from ia import I
import funnel as FN, lfield as LF
from try_funnel3 import mkbox
np.set_printoptions(precision=4, linewidth=220)
Z = mkbox(np.array([0.09,-0.09,0.15,-0.15]), 0.015, np.array([-0.3,0.3,-0.45,0.45]), 0.01, np.zeros(12), 0.002, np.ones(4), 0.002)
F0 = LF.rhs(I(3.0), Z)
print('F0 lo', F0.lo[:,0]); print('F0 hi', F0.hi[:,0])
# point value at centre
c = 0.5*(Z.lo+Z.hi); Fc = LF.rhs(I(3.0), I(c))
print('Fc', Fc.lo[:,0])
for k in range(4):
    for side in ['lo','hi']:
        W = Z.copy(); v = getattr(Z, side)[k].copy(); W.lo[k] = v; W.hi[k] = v
        Fk = LF.rhs(I(3.0), W); print(k, side, 'dq_k range on face', Fk.lo[k,0], Fk.hi[k,0])
ok, Zn, Y = FN.step(3.0, 0.06, Z, field=LF.rhs)
print(ok, (Zn.hi-Zn.lo)[:,0])
