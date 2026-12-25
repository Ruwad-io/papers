#!/usr/bin/env python3
"""Numerical illustration (NOT a proof) of the general theorem of the addendum.

System:  ds/dt = -grad_s sum_m a_m K_m^2,   da_m/dt = a_m^theta phi(K_m),
for the four weight laws of Pershin-Nguyen: (theta, phi) = (1,K), (1,K^2), (0,K), (0,K^2),
unit initial weights, s(0) small; horizon alpha(T) = 3000 for theta = 1 and 60 for theta = 0.  Reference growth alpha(t): alpha' = alpha^theta phi(kappa).
The theorem asserts, when C^T 1 = 0 and L = 2 C^T C - Lambda is positive definite,
    |s(t)| <= C |s(0)| alpha(t)^(-beta),   beta = (1 - theta) + kappa phi'(kappa) / (2 phi(kappa)).
For each formula we print the eigenvalues of L and sup_t |s(t)| alpha(t)^beta / |s(0)|,
and an empirical exponent (slope of log|s| against log alpha on the last third).
For formulas whose L has a negative eigenvalue (NOT covered) we print max_t |s(t)|.
Note (merge of 17 Dec 2026): this script is NOT used in main.tex.  The "general theorem" it
refers to (other weight laws, exponents beta) is not stated or proved in the paper; the paper
treats only the law da/dt = a K.  Exploratory output only.
"""
import numpy as np
from scipy.integrate import solve_ivp

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import INST_II, cnf_of_xor, sign_matrix, xor_instance

LAWS = {"a K": (1, lambda K: K, lambda K: 1.0 + 0 * K),
        "a K^2": (1, lambda K: K * K, lambda K: 2 * K),
        "K": (0, lambda K: K, lambda K: 1.0 + 0 * K),
        "K^2": (0, lambda K: K * K, lambda K: 2 * K)}


def make(C, theta, phi):
    M, N = C.shape
    k = int(np.abs(C[0]).sum())
    kappa = 2.0 ** (-k)
    idx = np.array([np.nonzero(C[m])[0] for m in range(M)])
    sg = C[np.arange(M)[:, None], idx]

    def rhs(t, z):
        s, a = z[:N], z[N:]
        fac = 1 - sg * s[idx]
        K = fac.prod(axis=1) * kappa
        ds = np.zeros(N)
        for r in range(k):
            Kmi = np.delete(fac, r, axis=1).prod(axis=1) * kappa
            np.add.at(ds, idx[:, r], 2 * a * sg[:, r] * Kmi * K)
        return np.concatenate([ds, (a if theta else 1.0) * phi(K)])

    return rhs, kappa


def run(name, C, law, s0, alpha_max):
    theta, phi, dphi = LAWS[law]
    rhs, kappa = make(C, theta, phi)
    nu, nu1 = phi(kappa), kappa * dphi(kappa)
    beta = (1 - theta) + nu1 / (2 * nu)
    T = np.log(alpha_max) / nu if theta else (alpha_max - 1) / nu
    ts = np.linspace(0, T, 400)
    sol = solve_ivp(rhs, (0, T), np.concatenate([s0, np.ones(C.shape[0])]), method="LSODA",
                    rtol=1e-10, atol=1e-14, t_eval=ts)
    alpha = np.exp(nu * sol.t) if theta else 1 + nu * sol.t
    ns = np.linalg.norm(sol.y[:C.shape[1]], axis=0)
    return sol.t, alpha, ns, beta


def Lmat(C):
    return 2 * C.T @ C - np.diag(np.abs(C).sum(axis=0))


if __name__ == "__main__":
    rng = np.random.default_rng(11)
    eqs, N = INST_II
    forms = {}
    forms["3-XORSAT (ii), N=6, M=24"] = xor_instance(eqs, N)
    forms["4-XORSAT, 3 equations, N=6, M=24"] = xor_instance(
        [((0, 1, 2, 3), 1), ((2, 3, 4, 5), 0), ((0, 1, 4, 5), 1)], 6)
    # a formula that is not an XORSAT encoding: instance (ii) plus a not-all-equal pair
    cl = [c for vs, p in eqs for c in cnf_of_xor(vs, p)]
    cl += [[(0, 1), (1, 1), (3, 1)], [(0, -1), (1, -1), (3, -1)]]
    forms["(ii) + NAE(x1,x2,x4): not an XORSAT encoding"] = sign_matrix(cl, 6)
    bad = {}
    bad["NAE(x1,x2,x3) and NAE(x1,x4,x5) (4 clauses)"] = sign_matrix(
        [[(0, 1), (1, 1), (2, 1)], [(0, -1), (1, -1), (2, -1)],
         [(0, 1), (3, 1), (4, 1)], [(0, -1), (3, -1), (4, -1)]], 5)
    ok = True
    for name, C in forms.items():
        ev = np.linalg.eigvalsh(Lmat(C))
        bal = np.abs(C.sum(axis=0)).max()
        print(f"{name}: |C^T 1| = {bal:.0f}, eigenvalues of L in [{ev.min():.3f}, {ev.max():.3f}]")
        for law in LAWS:
            worst, slopes = 0.0, []
            for _ in range(3):
                s0 = 1e-3 * rng.uniform(-1, 1, C.shape[1])
                t, alpha, ns, beta = run(name, C, law, s0, 3000.0 if LAWS[law][0] else 60.0)
                worst = max(worst, np.max(ns * alpha ** beta) / ns[0])
                third = slice(2 * len(t) // 3, None)
                slopes.append(np.polyfit(np.log(alpha[third]), np.log(ns[third]), 1)[0])
            print(f"    law da/dt = {law:6s}: proved exponent beta = {beta:.2f}; "
                  f"sup |s| alpha^beta/|s(0)| = {worst:.3f}; observed slope of log|s| vs log alpha: "
                  f"{np.mean(slopes):+.3f}", flush=True)
            ok &= worst < 50 and np.mean(slopes) < -beta + 0.05
    for name, C in bad.items():
        ev = np.linalg.eigvalsh(Lmat(C))
        print(f"{name}: |C^T 1| = {np.abs(C.sum(axis=0)).max():.0f}, eigenvalues of L in "
              f"[{ev.min():.3f}, {ev.max():.3f}]  (hypothesis fails)")
        for law in LAWS:
            leave = 0
            for _ in range(3):
                s0 = 1e-3 * rng.uniform(-1, 1, C.shape[1])
                t, alpha, ns, beta = run(name, C, law, s0, 3000.0 if LAWS[law][0] else 60.0)
                leave += np.max(ns) > 0.5
            print(f"    law da/dt = {law:6s}: trajectories (of 3) with max_t |s(t)| > 0.5: {leave}", flush=True)
            ok &= leave == 3
    print("CONSISTENT WITH THE THEOREM" if ok else "INCONSISTENCY")
