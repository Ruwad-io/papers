#!/usr/bin/env python3
"""Consistency test (floating point, NOT a proof) of the late-phase identities and bounds of
addendum2, Section 3, along LSODA trajectories of the ORIGINAL system (tetrahedron, a(0)=1):
 (E1) omega' = -L omega + Gamma,  Gamma = Phi + (L^{-1})' D + L^{-1} D'      (finite differences)
 (E2) dZ/dtau = Gt Z + P E,  E = Psi - (1/2) N omega                       (finite differences)
 (E3) P q = -Lt^{-1} Z + P omega
and the bounds |Phi| <= r(x u^2 Kf + 4|q||H|/r), |Psi| <= r(x u^2 Kr) + 2|q||H|,
|alpha'| <= 2u(bethat + Kg)/x, |B'| <= u Kb/x, |Gamma| <= |Phi| + ell^2 ||L'|| M + ell |D'|,
evaluated with the actual u = max|s|, eta = max|h|, Bm = max B, bethat = max|B-1|, M = max|D|."""
import numpy as np
from scipy.integrate import solve_ivp
from explore_scan import rhs, M as NCL
from explore_late import coords
EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]
r = 3


def blocks(x, z, p):
    c = coords(x, z, p)
    s = z[:4]
    al = np.array([c['alpha'][(e, EQS[e][0][l])] for e in range(4) for l in range(3)])
    B = c['B']
    Nm = c['N']
    R = np.zeros(4)
    for e, (vs, _) in enumerate(EQS):
        for v in vs:
            R[v] += B[e]
    L = np.diag(R - 2 / x) + Nm
    return s, c['D'], al, B, Nm, L, c


def Kf(u, eta, Bm): return Bm*u**3 + 2*Bm*u + 4*Bm + 5*eta*u**2 + 8*eta*u + 6*eta
def Kr(u, eta, Bm): return Bm*u**3 + 2*Bm*u + 3*Bm + 5*eta*u**2 + 7*eta*u + 4*eta
def Kg(u, eta, Bm): return Bm*u + eta*u**2 + 2*eta*u + 2*eta
def Kb(u, eta, Bm): return Bm*u**2 + 3*eta*u + 3*eta


def main():
    sig = np.array([-1, 1, -1.5, 1.5]); p = np.sign(sig); P = np.diag(p)
    worst = {}
    ok = True
    for eps in (0.05, 0.1, 0.3):
        sol = solve_ivp(rhs, (1.0, 400.0), np.concatenate([eps * sig, np.ones(NCL)]), method='LSODA',
                        rtol=1e-12, atol=1e-15, dense_output=True)
        for x in (5.0, 10.0, 30.0, 100.0, 300.0):
            dx = 1e-4 * x
            S = {}
            for k, xx in enumerate((x - dx, x, x + dx)):
                S[k] = blocks(xx, sol.sol(xx), p)
            s, D, al, B, Nm, L, c = S[1]
            q = x * s
            Li = np.linalg.inv(L)
            om = q + Li @ D
            # derivatives by central differences
            dD = (S[2][1] - S[0][1]) / (2 * dx)
            dL = (S[2][5] - S[0][5]) / (2 * dx)
            dal = (S[2][2] - S[0][2]) / (2 * dx)
            dB = (S[2][3] - S[0][3]) / (2 * dx)
            q2 = (x + dx) * S[2][0]; q0 = (x - dx) * S[0][0]
            om2 = q2 + np.linalg.inv(S[2][5]) @ S[2][1]; om0 = q0 + np.linalg.inv(S[0][5]) @ S[0][1]
            dom = (om2 - om0) / (2 * dx)
            Gam = dom + L @ om
            dLi = -Li @ dL @ Li
            # Phi from (E1): Gamma - (L^{-1})' D - L^{-1} D'
            Phi = Gam - dLi @ D - Li @ dD
            # Psi from x D' = -1/2 N q + Psi
            Psi = x * dD + 0.5 * Nm @ q
            # (E2)
            Z = P @ D
            Gt = P @ (0.5 * Nm @ Li) @ P
            E = Psi - 0.5 * Nm @ om
            dZtau = x * P @ dD
            e2 = np.max(np.abs(dZtau - (Gt @ Z + P @ E)))
            # (E3)
            Lt = P @ L @ P
            e3 = np.max(np.abs(P @ q - (-np.linalg.inv(Lt) @ Z + P @ om)))
            # bounds
            u = np.max(np.abs(s))
            H = (s - D) / x
            h = al + np.array([H[EQS[e][0][l]] / r for e in range(4) for l in range(3)])
            eta = np.max(np.abs(h)); Bm = np.max(B); bet = np.max(np.abs(B - 1)); Mx = np.max(np.abs(D))
            qn = np.max(np.abs(q)); Hn = np.max(np.abs(H))
            bPhi = r * (x * u**2 * Kf(u, eta, Bm) + 4 * qn * Hn / r)
            bPsi = r * x * u**2 * Kr(u, eta, Bm) + 2 * qn * Hn
            bal = 2 * u * (bet + Kg(u, eta, Bm)) / x
            bB = u * Kb(u, eta, Bm) / x
            ell = 1 / (np.min(np.diag(L)) - np.max(np.sum(np.abs(Nm), axis=1)))
            nLp = np.max(np.sum(np.abs(dL), axis=1))
            bGam = np.max(np.abs(Phi)) + ell**2 * nLp * Mx + ell * np.max(np.abs(dD))
            rat = dict(Phi=np.max(np.abs(Phi)) / bPhi, Psi=np.max(np.abs(Psi)) / bPsi,
                       alpha=np.max(np.abs(dal)) / bal, B=np.max(np.abs(dB)) / bB, Gamma=np.max(np.abs(Gam)) / bGam)
            for k, v in rat.items():
                worst[k] = max(worst.get(k, 0), v)
            okhere = all(v <= 1 for v in rat.values()) and e2 < 1e-6 * max(1, np.max(np.abs(dZtau))) + 1e-9 and e3 < 1e-9
            ok &= okhere
            print(f"eps={eps} x={x:6.1f} ratios(actual/bound) " + " ".join(f"{k}={v:.3f}" for k, v in rat.items())
                  + f"  E2 residual={e2:.1e} E3 residual={e3:.1e}", flush=True)
    print("worst ratios:", {k: round(v, 3) for k, v in worst.items()})
    print("ALL BOUNDS AND IDENTITIES CONSISTENT" if ok else "SOME CHECK FAILED")


if __name__ == "__main__":
    main()
