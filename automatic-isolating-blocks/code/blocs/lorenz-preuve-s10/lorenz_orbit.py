# lorenz_orbit.py -- orbite periodique Gamma+ de Lorenz (sigma=10, b=8/3, r=18), reperes de Floquet.
import numpy as np
from scipy.integrate import solve_ivp
S, Bp, Rr = 10.0, 8.0 / 3.0, 18.0

def V(x):
    return np.array([S * (x[1] - x[0]), x[0] * (Rr - x[2]) - x[1], x[0] * x[1] - Bp * x[2]])

def DV(x):
    return np.array([[-S, S, 0.0], [Rr - x[2], -1.0, -x[0]], [x[1], x[0], -Bp]])

def rhs_var(t, z):
    x = z[:3]; M = z[3:].reshape(3, 3)
    return np.concatenate([V(x), (DV(x) @ M).ravel()])

def flow(x0, T, dense=False):
    return solve_ivp(rhs_var, [0, T], np.concatenate([x0, np.eye(3).ravel()]), rtol=1e-12, atol=1e-13, dense_output=dense, method='DOP853')

def find_orbit():
    x = np.array([2.11799, 0.02424, 17.0]); T = 1.03575
    for it in range(30):
        s = flow(x, T); xT = s.y[:3, -1]; M = s.y[3:, -1].reshape(3, 3)
        # inconnues (dx, dy, dT), z fixe = 17
        F = xT - x
        J = np.column_stack([(M - np.eye(3))[:, 0], (M - np.eye(3))[:, 1], V(xT)])
        d = np.linalg.solve(J, -F)
        x[0] += d[0]; x[1] += d[1]; T += d[2]
        if np.linalg.norm(F) < 1e-12:
            break
    s = flow(x, T, dense=True)
    M = s.y[3:, -1].reshape(3, 3)
    return x, T, M, s, np.linalg.norm(s.y[:3, -1] - x)
