"""Proof of the bounds |zeta0'| < 8e-4 and |zeta0''| < 1e-3 on [-10.62, -3.05], which `lines` uses (see SECOND in lines.rs).

usage:  check_zeta0.py

[-1, 1] is divided into 4000 pieces. At the middle of each piece the values are computed with exact rational numbers. The
variation on the piece is bounded with |T_k''| <= k^2 (k^2-1)/3 and |T_k'''| <= k^2 (k^2-1)(k^2-4)/15.
"""

import sys
from fractions import Fraction as Q

from rossler import GAMMA, HIGH, LOW

PIECES = 4000


def main():
    gamma = [Q(g) for g in GAMMA]
    scale = 2 / (Q(HIGH) - Q(LOW))
    second = sum(abs(g) * Q(k * k * (k * k - 1), 3) for k, g in enumerate(gamma))
    third = sum(abs(g) * Q(k * k * (k * k - 1) * (k * k - 4), 15) for k, g in enumerate(gamma) if k > 2)
    d1 = d2 = Q(0)
    for i in range(PIECES):
        t = Q(2 * i + 1, PIECES) - 1
        f, d, e = [Q(1), t], [Q(0), Q(1)], [Q(0), Q(0)]
        for k in range(2, len(gamma)):
            f.append(2 * t * f[-1] - f[-2])
            d.append(2 * f[k - 1] + 2 * t * d[-1] - d[-2])
            e.append(4 * d[k - 1] + 2 * t * e[-1] - e[-2])
        d1 = max(d1, abs(sum(g * x for g, x in zip(gamma, d))))
        d2 = max(d2, abs(sum(g * x for g, x in zip(gamma, e))))
    d1 = (d1 + second / PIECES) * scale
    d2 = (d2 + third / PIECES) * scale**2
    print(f"|zeta0'| <= {float(d1):.6e}, |zeta0''| <= {float(d2):.6e}")
    sys.exit(0 if d1 < Q(8, 10**4) and d2 < Q(1, 10**3) else 1)


if __name__ == "__main__":
    main()
