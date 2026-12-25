import numpy as np
from ia import I
import lfield as LF
from try_funnel3 import mkbox
from try_orthant import alpha_centre
np.set_printoptions(precision=5, linewidth=200)
for x in [4.0, 10.0, 30.0]:
    L = 3 - 2/x
    cD = np.array([-0.5,0.5,-0.5,0.5]); cq = -cD / L
    Z = mkbox(cq, 0.005, cD, 0.005, alpha_centre(0.05), 0.001, np.ones(4), 0.001)
    F = LF.rhs(I(x), Z)
    c = 0.5*(Z.lo+Z.hi); Fc = LF.rhs(I(x), I(c))
    print(f'x={x}: dD width over box {np.max(F.hi[4:8]-F.lo[4:8]):.3e}  value at centre {Fc.lo[4:8,0]}')
    # contributions: Nq and Psi separately
    q, D, al, B = LF.split(Z)
    N = LF.Nmat(al)
    Nq = [sum([(N[i,j]*q[j]) for j in range(4) if j!=i], I(0.0)) for i in range(4)]
    print('   width of N q /(2x):', [round(float((v.hi-v.lo)[0])/(2*x),6) for v in Nq])
    # finite-difference sensitivity of dD wrt (q, D) at centre (true Jacobian)
    J = np.zeros((4, 8))
    for k in range(8):
        dz = np.zeros((24,1)); dz[k] = 1e-6
        J[:, k] = (LF.rhs(I(x), I(c+dz)).lo[4:8,0] - LF.rhs(I(x), I(c-dz)).lo[4:8,0]) / 2e-6
    print('   true |d dD/d(q,D)| row sums x box widths (0.01):', (np.abs(J).sum(axis=1)*0.01).round(6))
