#!/usr/bin/env python3
"""Interval evaluation of the exact equations (Lemma 2.1 of push/addendum.tex, re-verified in
test_field_formulas.py) for a parity system, in the coordinates used by the validated integrator:
    s_i' = -(R_i - 1/x) s_i + rest_i,   rest_i = -D_i/x + F_i,
    D_i' = sum_{e ni i} (f_{e,i} - g_{e,i}),
    alpha_{e,i}' = [-(B_e - Bbar_i) s_i + g_{e,i} - gbar_i]/x,
    B_e' = beta_e / x,
with h_{e,l} = alpha_{e,l} + H_l/r_l,  H_l = (s_l - D_l)/x,  F_i = sum_{e ni i} f_{e,i},
R_i = sum_{e ni i} B_e, Bbar_i = R_i/r_i, gbar_i = (1/r_i) sum_{e ni i} g_{e,i}.
Batch dimension last.  All arithmetic is interval arithmetic (ia.py)."""
import numpy as np
from ia import I, isum, stack


class Parity:
    def __init__(self, eqs, N):
        """eqs: list of ((i,j,k), sigma) with sigma = +1 for x_i+x_j+x_k = 1 (spin product +1)."""
        self.eqs = eqs
        self.N = N
        self.E = len(eqs)
        self.V = np.array([e for e, _ in eqs])            # (E,3)
        self.sig = np.array([sg for _, sg in eqs], dtype=float)
        self.r = np.zeros(N, dtype=int)
        for e, _ in eqs:
            for v in e:
                self.r[v] += 1
        assert np.all(self.r >= 1)
        self.occ = [[(e, l) for e in range(self.E) for l in range(3) if self.V[e, l] == i] for i in range(N)]
        self.eq_of = [[e for e in range(self.E) if i in self.V[e]] for i in range(N)]
        # slot permutations: slot l -> (i,j,k) = (l, l+1, l+2) mod 3
        self.J = np.array([[(l + 1) % 3 for l in range(3)]] * self.E)
        self.K = np.array([[(l + 2) % 3 for l in range(3)]] * self.E)

    # gather helpers: x has shape (E,3,nb) built from per-slot arrays
    def slots(self, a):
        """a: I with shape (N, nb) -> I with shape (E,3,nb), entry [e,l] = a[V[e,l]]."""
        return I(a.lo[self.V], a.hi[self.V])

    @staticmethod
    def roll(a, sh):
        return I(np.roll(a.lo, -sh, axis=1), np.roll(a.hi, -sh, axis=1))

    def rhs(self, x, s, D, al, B):
        """x: I (scalar or broadcastable); s, D: (N,nb); al: (E,3,nb); B: (E,nb).
        Returns lam (N,nb), rest (N,nb), dD (N,nb), dal (E,3,nb), dB (E,nb)."""
        N, E = self.N, self.E
        H = (s - D) / x
        Hr = I(np.empty_like(H.lo), np.empty_like(H.hi))
        for i in range(N):
            Hr[i] = H[i] / I.c(int(self.r[i]))
        h = al + self.slots(Hr)                    # h_{e,l}
        S = self.slots(s)                          # s at slot l  -> "i"
        Sj, Sk = self.roll(S, 1), self.roll(S, 2)
        hi_, hj, hk = h, self.roll(h, 1), self.roll(h, 2)
        nb = s.lo.shape[-1]
        Be = I(np.repeat(B.lo[:, None, :], 3, axis=1), np.repeat(B.hi[:, None, :], 3, axis=1))
        sg = self.sig[:, None, None] * np.ones((E, 3, nb))
        sgI = I(sg)
        sj2, sk2 = Sj.sqr(), Sk.sqr()
        Pi1 = (sj2 + 1.0) * (sk2 + 1.0) - 1.0
        sjsk = Sj * Sk
        f = (Pi1 * (hi_ - S * Be) - 2.0 * sgI * Sj * (sk2 + 1.0) * hk - 2.0 * sgI * Sk * (sj2 + 1.0) * hj
             + 4.0 * sgI * sjsk * Be + 2.0 * S * Sj * (sk2 + 1.0) * hj + 2.0 * S * Sk * (sj2 + 1.0) * hk
             - 4.0 * sgI * S * sjsk * hi_)
        g = (-(sgI * (Sj * hk + Sk * hj)) + sgI * Be * sjsk + S * (Sj * hj + Sk * hk) - sgI * S * sjsk * hi_)
        # beta_e (use slot 0 as i)
        s0, s1, s2 = S[:, 0], S[:, 1], S[:, 2]
        h0, h1, h2 = h[:, 0], h[:, 1], h[:, 2]
        sgE = I(self.sig[:, None] * np.ones((E, nb)))
        beta = (-(s0 * h0) - s1 * h1 - s2 * h2 + sgE * (s1 * s2 * h0 + s0 * s1 * h2 + s0 * s2 * h1)
                - sgE * s0 * s1 * s2 * B)
        F = stack([isum([f[e, l] for e, l in self.occ[i]]) for i in range(N)])
        dD = stack([isum([f[e, l] - g[e, l] for e, l in self.occ[i]]) for i in range(N)])
        R = stack([isum([B[e] for e in self.eq_of[i]]) for i in range(N)])
        gbar = stack([isum([g[e, l] for e, l in self.occ[i]]) / I.c(int(self.r[i])) for i in range(N)])
        Bbar = stack([R[i] / I.c(int(self.r[i])) for i in range(N)])
        Sl_Bbar = self.slots(Bbar)
        Sl_gbar = self.slots(gbar)
        dal = ((-(Be - Sl_Bbar)) * S + g - Sl_gbar) / x
        dB = beta / x
        assert isinstance(x, I)
        lam = R - x.recip()
        rest = -(D / x) + F
        return lam, rest, dD, dal, dB, f, g, beta
