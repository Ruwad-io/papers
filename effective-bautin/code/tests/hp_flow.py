"""High-precision Taylor integrator for z' = (lam+i) z + A z^2 + B z zbar + C zbar^2
(mpmath, used only for numerical illustrations; not part of the proof)."""
import mpmath as mp


class Field:
    def __init__(self, lam, A, B, C, dps=40, order=36, h=0.2):
        mp.mp.dps = dps
        self.mu = mp.mpc(lam, 1)
        self.A, self.B, self.C = mp.mpc(A), mp.mpc(B), mp.mpc(C)
        self.order, self.h = order, mp.mpf(h)

    def taylor(self, z0, w0, sgn):
        """Taylor coefficients of z(t), w(t) (w = conj z) at time sgn*t."""
        Z, W = [z0], [w0]
        mu, A, B, C = self.mu, self.A, self.B, self.C
        muc, Ac, Bc, Cc = mp.conj(mu), mp.conj(A), mp.conj(B), mp.conj(C)
        for k in range(self.order):
            zz = mp.fsum(Z[i] * Z[k - i] for i in range(k + 1))
            zw = mp.fsum(Z[i] * W[k - i] for i in range(k + 1))
            ww = mp.fsum(W[i] * W[k - i] for i in range(k + 1))
            Z.append(sgn * (mu * Z[k] + A * zz + B * zw + C * ww) / (k + 1))
            W.append(sgn * (muc * W[k] + Ac * ww + Bc * zw + Cc * zz) / (k + 1))
        return Z, W

    @staticmethod
    def ev(S, t):
        v = 0
        for co in reversed(S):
            v = v * t + co
        return v

    def half_turn(self, x0, sgn):
        """Start at real x0 > 0, flow in direction sgn until first crossing of the
        negative real axis; return the (positive) distance of the crossing."""
        z, w = mp.mpc(x0), mp.mpc(x0)
        tot = mp.mpf(0)
        while True:
            Z, W = self.taylor(z, w, sgn)
            z1 = self.ev(Z, self.h)
            # crossing: Im z goes from sgn*(+) to sgn*(-) while Re z < 0
            if mp.re(z1) < 0 and sgn * mp.im(z1) <= 0 and sgn * mp.im(z) > 0:
                t = self.h / 2
                for _ in range(80):
                    val = mp.im(self.ev(Z, t))
                    der = mp.im(self.ev([k * Z[k] for k in range(1, len(Z))], t))
                    dt = val / der
                    t -= dt
                    if abs(dt) < mp.mpf(10) ** (-mp.mp.dps + 5):
                        break
                return -mp.re(self.ev(Z, t))
            z, w = z1, self.ev(W, self.h)
            tot += self.h
            if tot > 20:
                raise RuntimeError("no crossing")

    def disp(self, x0):
        """forward minus backward half-turn landing distance (same sign as D)."""
        return self.half_turn(x0, 1) - self.half_turn(x0, -1)
