#!/usr/bin/env python3
"""Numerical illustration (NOT a proof) of Theorems 1.1 and 1.2.
The ORIGINAL equations  ds/dt = -grad_s sum a_c K_c^2,  da_c/dt = a_c K_c  are
integrated in physical time with a classical Runge-Kutta scheme (numpy only) and
the conclusions of the theorems are checked along the computed trajectories.

Floating point remark: the four clause forces on a spin are of size ~ a/32 ~ e^{t/8}/8
while their sum is of size e^{-t/8}; in double precision the right-hand side loses all
accuracy for t >~ 140.  We therefore stop at t = 40 (x = e^5 ~ 148).

Usage (from the paper folder): python3 tests/test_trajectories.py
The statistics on basins and read-out quoted in Section 5.4 of the paper are produced by
tests/numerics_readout.py, not by this script.
"""
import sys
import numpy as np

C = np.array([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)], float)
EPS = 1.0 / 64
DELTA = 75 * EPS ** 2


def rhs(z):
    s, a = z[:3], z[3:]
    fac = 1 - C * s                       # 4 x 3 matrix of (1 - c_i s_i)
    K = fac.prod(axis=1) / 8
    Kci = np.empty((4, 3))
    for i in range(3):
        Kci[:, i] = np.delete(fac, i, axis=1).prod(axis=1) / 8
    ds = ((2 * a * K)[:, None] * C * Kci).sum(axis=0)
    return np.concatenate([ds, a * K])


def integrate(z0, T, observer=None):
    """RK4 with step h = min(0.02, 0.4 / (sum(a)/8)) (the stiffest rate is about sum(a)/8)."""
    z, t = np.array(z0, float), 0.0
    while t < T:
        h = min(0.02, 0.4 / (z[3:].sum() / 8), T - t)
        k1 = rhs(z)
        k2 = rhs(z + h / 2 * k1)
        k3 = rhs(z + h / 2 * k2)
        k4 = rhs(z + h * k3)
        z = z + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        t += h
        if observer is not None:
            observer(t, z)
    return z


def new_coords(t, z):
    x = np.exp(t / 8)
    s, a = z[:3], z[3:]
    return -x * s, s - (a[:, None] * C).mean(axis=0), a.mean() / x


ok = True
rng = np.random.default_rng(361)

# ---------------- Theorem 1.1 ----------------
n_traj, T = 12, 40.0
viol = 0
steps = 0
lim_err = 0.0
for n in range(n_traj):
    # random point of U: 0<q<2eps, 5eps/4<d<7eps/4, 7/2<B<9/2 (first trajectory: the centre point)
    if n == 0:
        q0, d0, B0 = np.full(3, EPS), np.full(3, 1.5 * EPS), 4.0
    else:
        q0 = rng.uniform(0.02, 0.98, 3) * 2 * EPS
        d0 = (1.25 + 0.5 * rng.uniform(0.02, 0.98, 3)) * EPS
        B0 = 3.5 + rng.uniform(0.02, 0.98)
    s0 = -q0
    a0 = B0 - C @ (d0 + q0)               # a_c = B - sum_i c_i (d_i + q_i) at t = 0

    def obs(t, z):
        global viol, steps
        q, d, B = new_coords(t, z)
        W = DELTA * (1 - np.exp(-t / 8))
        steps += 1
        inside = (np.all(q > 0) and np.all(q < 2 * EPS)
                  and np.all(d > 1.25 * EPS - W) and np.all(d < 1.75 * EPS + W)
                  and 3.5 - W < B < 4.5 + W and np.all(z[:3] < 0))
        viol += not inside

    z = integrate(np.concatenate([s0, a0]), T, obs)
    q, d, B = new_coords(T, z)
    lim_err = max(lim_err, np.abs(q - d / B).max())
print("%s  Thm 1.1: trajectories stay in the moving box, spins negative   (%d trajectories, %d steps, %d violations)"
      % ("PASS" if viol == 0 else "FAIL", n_traj, steps, viol))
ok &= viol == 0
# Proposition 3.5 gives |q - d_inf/B_inf| <= (1/4)/x; at x = e^5 this is 1.7e-3.
c = lim_err < 0.25 * np.exp(-T / 8) + 1e-4
print("%s  Thm 1.1: |e^{t/8} s_i + d_i/B| at t=40 is %.2e  (bound used: 1.8e-3)   (%d trajectories)"
      % ("PASS" if c else "FAIL", lim_err, n_traj))
ok &= c

# ---------------- Theorem 1.2 ----------------
rho = 1e-6
n_traj, T = 12, 40.0
viol = 0
steps = 0
flips = 0
for n in range(n_traj):
    if n < 6:                              # exactly unit weights, spins with rho/2 <= |s_i| < rho
        s0 = rng.choice([-1.0, 1.0], 3) * rng.uniform(0.5, 0.999, 3) * rho
        a0 = np.ones(4)
    else:                                  # generic point of the neighbourhood
        s0 = rng.uniform(-0.999, 0.999, 3) * rho
        a0 = 1 + rng.uniform(-0.499, 0.499, 4) * rho
    d_init = s0 - (a0[:, None] * C).mean(axis=0)

    def obs(t, z):
        global viol, steps
        q, d, B = new_coords(t, z)
        steps += 1
        viol += not (np.all(np.abs(q) <= 100 * rho) and np.all(np.abs(d - d_init) <= rho / 16 + 1e-13)
                     and abs(B - a0.mean()) <= 2e-8 + 1e-12)

    z = integrate(np.concatenate([s0, a0]), T, obs)
    if n < 6:
        flips += int(np.all(np.sign(z[:3]) == -np.sign(s0)))
print("%s  Thm 1.2: |e^{t/8}s_i|<=100 rho, |d_i-d_i(0)|<=rho/16, |B-B(0)|<=2e-8   (%d trajectories, %d steps, %d violations)"
      % ("PASS" if viol == 0 else "FAIL", n_traj, steps, viol))
ok &= viol == 0
print("%s  Thm 1.2: unit weights, every spin has reversed its sign at t=40   (%d of 6 trajectories)"
      % ("PASS" if flips == 6 else "FAIL", flips))
ok &= flips == 6

# ---------------- Theorem 1.2(b): weights within 8 rho of one, spins negative for ever ----------------
n_traj, T = 8, 40.0
viol = 0
steps = 0
for n in range(n_traj):
    if n == 0:                             # the point named in the theorem
        q0, d0, B0 = np.full(3, rho / 4), np.full(3, 0.75 * rho), 1.0
    else:                                  # random point of the open box 0<q<rho, rho/4<d<3rho/2, |B-1|<rho/2
        q0 = rng.uniform(0.02, 0.98, 3) * rho
        d0 = (0.25 + 1.25 * rng.uniform(0.02, 0.98, 3)) * rho
        B0 = 1 + rng.uniform(-0.49, 0.49) * rho
    s0 = -q0
    a0 = B0 - C @ (d0 + q0)

    def obs(t, z):
        global viol, steps
        steps += 1
        viol += not (np.all(z[:3] < 0) and np.all(np.abs(z[:3]) <= 100 * rho * np.exp(-t / 8)))

    z = integrate(np.concatenate([s0, a0]), T, obs)
    viol += not np.all(np.abs(a0 - 1) < 8 * rho)
print("%s  Thm 1.2(b): |a_c(0)-1| < 8 rho, all spins negative at every step   (%d trajectories, %d steps, %d violations)"
      % ("PASS" if viol == 0 else "FAIL", n_traj, steps, viol))
ok &= viol == 0

print("ALL PASS" if ok else "SOME FAIL")
sys.exit(0 if ok else 1)
