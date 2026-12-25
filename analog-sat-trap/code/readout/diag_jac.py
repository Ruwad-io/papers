#!/usr/bin/env python3
"""Diagnosis (floating point, not a proof): Jacobian of the field (s,D,alpha,B) at a point, and the
spectral abscissa of its Metzler majorant (growth rate of moving boxes) vs that of the Jacobian."""
import numpy as np
from ia import I
import funnel as FN
def field(x, z):
    Z = I(z[:, None])
    F = FN.rhs(I(x), Z)
    return 0.5 * (F.lo[:, 0] + F.hi[:, 0])
def jac(x, z, eps=1e-7):
    n = len(z); J = np.zeros((n, n)); f0 = field(x, z)
    for k in range(n):
        dz = np.zeros(n); dz[k] = eps
        J[:, k] = (field(x, z + dz) - field(x, z - dz)) / (2*eps)
    return J
def report(x, z, name):
    J = jac(x, z)
    M = np.abs(J); np.fill_diagonal(M, np.diag(J))
    ev = np.linalg.eigvals(J); evm = np.linalg.eigvals(M)
    print(f"{name} x={x}: max Re eig(J) = {ev.real.max():.3f};  spectral abscissa of Metzler majorant = {evm.real.max():.3f}")
    # blocks contributions
    idx = {'s': range(0,4), 'D': range(4,8), 'al': range(8,20), 'B': range(20,24)}
    for a in idx:
        for b in idx:
            blk = np.abs(J[np.ix_(list(idx[a]), list(idx[b]))])
            if a == b: blk = blk - np.diag(np.diag(blk))
            print(f"   |d{a}'/d{b}| max row sum {blk.sum(axis=1).max():.3f}", end='')
        print()
z = np.zeros(24); z[0:4] = [0.1,-0.1,0.15,-0.15]; z[4:8] = [-0.2,0.2,-0.3,0.3]; z[20:24] = 1.0
report(1.0, z, 'final-orthant box centre')
z2 = np.zeros(24); z2[0:4] = [0.01,-0.01,0.015,-0.015]; z2[4:8] = [-0.2,0.2,-0.3,0.3]; z2[20:24] = 1.0
report(3.0, z2, 'post-transit-like')
z3 = np.zeros(24); z3[0:4] = [0.001,-0.001,0.0015,-0.0015]; z3[4:8] = [-0.02,0.02,-0.03,0.03]; z3[20:24] = 1.0
report(3.0, z3, 'small')
