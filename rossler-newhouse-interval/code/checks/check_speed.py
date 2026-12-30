"""Check (vi): the speed of the tangency (F11), by a numerical experiment with two values of c.

usage:  check_speed.py LINES_DIR

Tip of the fold: the point P_c^8(s, 0), s = s_W for W = LLLLLLL. Stable leaf through c_1: the points (y,u) for which the abscissa
of P_c^30(y,u) is the one of c_31. Let g_c(u) be the abscissa of this leaf at the ordinate u, and (Y,U) the tip. The program
computes the derivative of Y - g_c(U) with respect to c at c = 5.7 by a central difference with the step 1e-12, with 220-bit
numbers. The start point s can be kept, because Y - g_c(U) has a critical point there.
"""

import re
import sys
from pathlib import Path

import gmpy2
from gmpy2 import mpfr

from rossler import Flow

gmpy2.get_context().precision = 220
RETURNS = 30


def main():
    head = (Path(sys.argv[1]) / "LLLLLLL.txt").read_text().splitlines()[0]
    digits, sign, number = re.search(r"p (\d+) K 7 start (-?)([0-9a-f]+)", head).groups()
    start = mpfr(int(number, 16) * (-1 if sign else 1)) / mpfr(2) ** int(digits)
    c = mpfr(57) / 10

    def iterate(flow, y, u, n):
        for _ in range(n):
            y, u = flow.map(y, u)
        return y, u

    flow = Flow(40, "0.03125", c)
    y1, u1 = iterate(flow, start, mpfr(0), 8)
    target = iterate(flow, y1, u1, RETURNS)[0]
    d = mpfr("1e-30")
    slope = (iterate(flow, y1 + d, u1, RETURNS)[0] - target) / d

    def distance(parameter):
        flow = Flow(40, "0.03125", parameter)
        y, u = iterate(flow, start, mpfr(0), 8)
        leaf = y1
        for _ in range(3):  # Newton's method with a constant slope
            leaf -= (iterate(flow, leaf, u, RETURNS)[0] - target) / slope
        return y - leaf

    d = mpfr("1e-12")
    speed = float((distance(c + d) - distance(c - d)) / (2 * d))
    good = -0.6993 < speed < -0.6575
    print(
        f"speed {speed:.6f}, growth along {RETURNS} returns {float(abs(slope)):.2e}: "
        f"{'inside' if good else 'OUTSIDE'} the interval [-0.6993, -0.6575]"
    )
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
