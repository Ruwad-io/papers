"""Check (v): the fixed point p and its multipliers with 40 digits, by Newton's method and finite differences (400 bits).

usage:  check_multipliers.py
"""

import sys

import gmpy2
from gmpy2 import mpfr

from rossler import Flow

gmpy2.get_context().precision = 400


def main():
    flow = Flow(60, "0.03125")
    y, u = mpfr("-8.38"), mpfr(0)
    d = mpfr("1e-40")
    for _ in range(7):
        o, e, w, n, s = (flow.map(y + i * d, u + k * d) for i, k in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)))
        a, b = (e[0] - w[0]) / (2 * d), (n[0] - s[0]) / (2 * d)
        alpha, beta = (e[1] - w[1]) / (2 * d), (n[1] - s[1]) / (2 * d)
        # Newton step for P(y,u) - (y,u) = 0
        f, g = o[0] - y, o[1] - u
        det = (a - 1) * (beta - 1) - b * alpha
        dy, du = ((beta - 1) * f - b * g) / det, ((a - 1) * g - alpha * f) / det
        y, u = y - dy, u - du
    trace, det = a + beta, a * beta - b * alpha
    unstable = (trace - gmpy2.sqrt(trace * trace - 4 * det)) / 2
    stable = det / unstable
    print(f"p: y = {y:.40f}, u = {u:.6e}, last step {float(max(abs(dy), abs(du))):.0e}")
    print(f"lambda_u = {unstable:.36f}")
    print(f"lambda_s = {stable:.36e}")
    good = -2.41 < unstable < -2.40 and -1.3e-14 < stable < 0 and abs(u) < 1e-7
    print("inside" if good else "OUTSIDE", "the intervals of (F9)")
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
