import numpy as np
from ia import I
import lohner as L, lohner2 as L2
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
S = L.System(EQS, 4)
c = np.array([-0.1,0.1,-0.15,0.15])
z = L2.to_err_form(S, L.initial(S, c[:,None], np.full(4, 0.001), 0.0), 4)
x = 1.0
hfun = lambda x: (0.002 if 1.45 <= x <= 1.85 else 0.01 * x) if x < 3 else 0.02 * x
n=0
while x < 2.2:
    h = hfun(x); x1 = x + h
    new, Y = L.step(S, x, x1, z, 4)
    ok = np.any(Y[0].hi <= 0, axis=0)
    if not ok[0] or n%40==0:
        print(f"x={x:.4f} ok={ok[0]} Ys lo={np.round(Y[0].lo[:,0],5)} hi={np.round(Y[0].hi[:,0],5)}")
        if not ok[0]: break
    z = L2.repack(S, new, 4); x = x1; n+=1
