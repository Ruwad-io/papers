#!/usr/bin/env python3
"""Check of the transit law (Proposition "order of the flips") and of the constants.

For an r-regular 3-XORSAT instance with unit weights and s(0) = eps*sigma the addendum
proves
    s_i(x) = eps sigma_i phi_r(x) + eps^2 W_i(sigma) chi_r(x) + O(eps^3),
    W_i(sigma) = sum_{e ni i} sigma_e prod_{l in e, l != i} sigma_l,
where (phi, hbar, chi, gamma) solve the linear system
    phi'  = r hbar - r phi,                    hbar'  = -phi / x,
    chi'  = gamma - r chi + 4 phi (phi - hbar), gamma' = (-r chi + phi (phi - 2 hbar)) / x,
    phi(1) = 1, hbar(1) = chi(1) = gamma(1) = 0,
so that spin i changes sign at  x_r + eps c_r W_i/sigma_i + O(eps^2),
    c_r = -chi_r(x_r) / phi_r'(x_r) > 0.
This script (floating point; the positivity of c_r is PROVED in the addendum, the
numerical values are NOT proofs)
  1. computes x_r, c_r and I_r = int_1^infty phi (phi - 2 hbar) dx/x for r = 1..6;
  2. compares the predicted flip times with those of the ORIGINAL system for the
     3-regular instance (ii), for eps = 1e-2 and 1e-3: the error must scale like eps^2;
  3. compares h_{e,i}(X)/eps^2 with the predicted limit I_r (sigma_e sigma_j sigma_k - W_i/r).
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import INST_II, cnf_of_xor, integrate, xor_instance


def lin_rhs(r):
    def f(x, z):
        phi, hb, chi, gam, I = z
        return [r * hb - r * phi, -phi / x,
                gam - r * chi + 4 * phi * (phi - hb),
                (-r * chi + phi * (phi - 2 * hb)) / x,
                phi * (phi - 2 * hb) / x]
    return f


def constants(r, X=4000.0):
    sol = solve_ivp(lin_rhs(r), (1.0, X), [1, 0, 0, 0, 0], method="DOP853", rtol=1e-13,
                    atol=1e-16, dense_output=True)
    xr = brentq(lambda x: sol.sol(x)[0], 1.0 + 1e-9, 5.0, xtol=1e-14)
    phi, hb, chi, gam, _ = sol.sol(xr)
    dphi = r * hb - r * phi
    # tail of I_r: phi ~ -1/(r x), hbar ~ -1/(r x), integrand ~ -1/(r^2 x^3)
    I = sol.y[4, -1] - 1.0 / (2 * r * r * X * X)
    return xr, -chi / dphi, chi, dphi, I, sol


def W_of(eqs, N, sigma):
    W = np.zeros(N)
    for vs, par in eqs:
        sg = 1.0                      # sigma_e = +1 for parity 1 (rows with c1 c2 c3 = +1)
        if par == 0:
            sg = -1.0
        for l in range(3):
            i, j, k = vs[l], vs[(l + 1) % 3], vs[(l + 2) % 3]
            W[i] += sg * sigma[j] * sigma[k]
    return W


if __name__ == "__main__":
    ok = True
    print("1. constants (floating point)")
    for r in range(1, 7):
        xr, cr, chi, dphi, I, _ = constants(r)
        print(f"   r = {r}:  x_r = {xr:.10f}  chi_r(x_r) = {chi:+.8f}  phi_r'(x_r) = {dphi:+.8f}"
              f"  c_r = {cr:+.8f}  I_r = {I:+.8f}")
        ok &= (chi > 0 and dphi < 0 and cr > 0)

    print("2. flip times of the original system, instance (ii) (r = 3), unit weights")
    eqs, N = INST_II
    C = xor_instance(eqs, N)
    xr, cr, *_ = constants(3)
    rng = np.random.default_rng(7)
    for trial in range(3):
        sigma = rng.uniform(0.5, 1.0, N) * rng.choice([-1, 1], N)
        W = W_of(eqs, N, sigma)
        errs = []
        for eps in (1e-2, 1e-3):
            sol, ev = integrate(C, eps * sigma, X=6.0, rtol=1e-11, atol=1e-15)
            assert len(ev) == N, "each spin must change sign exactly once on [1, 6]"
            got = np.zeros(N)
            for xe, i in ev:
                got[i] = xe
            pred = xr + eps * cr * W / sigma
            errs.append(np.max(np.abs(got - pred)))
            order_ok = list(np.argsort(got)) == list(np.argsort(pred))
            print(f"   trial {trial}, eps = {eps:g}: max |x_i - x_r - eps c_r W_i/sigma_i| = "
                  f"{errs[-1]:.3e}   (shift scale {eps*cr*np.max(np.abs(W/sigma)):.2e})   "
                  f"same order: {order_ok}")
            ok &= order_ok
        ratio = errs[0] / errs[1]
        print(f"      error ratio for eps 1e-2 / 1e-3 = {ratio:.1f}  (eps^2 scaling predicts 100)")
        ok &= (50 < ratio < 200)

    print("3. persistent weight asymmetries h_{e,i}(X)/eps^2 against I_r (sigma_e sigma_j sigma_k - W_i/r)")
    *_, I3, _ = constants(3)
    sigma = np.array([0.9, -0.7, 0.8, 1.0, -0.6, 0.75])
    W = W_of(eqs, N, sigma)
    for eps in (1e-2, 3e-3):
        X = 1000.0
        sol, _ = integrate(C, eps * sigma, X=X, rtol=1e-10, atol=1e-14)
        b = sol.y[N:, -1]
        worst = 0.0
        for e, (vs, par) in enumerate(eqs):
            signs = np.array([[sg for _, sg in c] for c in cnf_of_xor(vs, par)], dtype=float)
            h = (b[4 * e:4 * e + 4, None] * signs).mean(axis=0)
            for l in range(3):
                i, j, k = vs[l], vs[(l + 1) % 3], vs[(l + 2) % 3]
                pred = I3 * (sigma[j] * sigma[k] - W[i] / 3)
                worst = max(worst, abs(h[l] / eps ** 2 - pred))
        print(f"   eps = {eps:g}, X = {X:g}: max |h/eps^2 - prediction| = {worst:.3e}  (|I_3| = {abs(I3):.4f})")
        ok &= worst < 0.2 * abs(I3) + 30 * eps + 2.0 / (X * eps)
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
