"""Check (i): random points of the tube against the tables of `cells` and `det`.

usage:  check_cells.py CELLS_DIR DET_DIR SEED POINTS        in run_checks.sh four processes: seeds 1 to 4, 21 points each

At each point P, DP, D^2P, det DP and dP/dc are computed with 260-bit numbers; the derivatives are central differences with the
step 1e-14. The 15 numbers must be in the intervals of the cell. (A difference of 1e-10 is allowed for the second derivatives.)
"""

import random
import sys
from pathlib import Path

import gmpy2
from gmpy2 import mpfr

from rossler import Flow

gmpy2.get_context().precision = 260
NAMES = ["Y", "U", "a", "b", "alpha", "beta", "Y_yy", "Y_yu", "Y_uu", "U_yy", "U_yu", "U_uu", "ln det", "Y_c", "U_c"]


def table(folder):
    """The lines of the ten files, as a dictionary: index -> list of numbers."""
    rows = {}
    for k in range(10):
        for line in (Path(folder) / f"part_{k}.txt").read_text().splitlines():
            t = line.split()
            rows[int(t[0])] = [float(x) for x in t[1:]]
    return rows


def main():
    cells, det = table(sys.argv[1]), table(sys.argv[2])
    seed, points = int(sys.argv[3]), int(sys.argv[4])
    random.seed(seed)
    c, d = mpfr(57) / 10, mpfr("1e-14")
    flows = {r: Flow(44, "0.03125", c + r * d) for r in (-1, 0, 1)}
    outside = 0
    nearest = 1.0  # smallest distance to an end of the interval, divided by its width
    for _ in range(points):
        i = random.randrange(15360)
        y = mpfr(cells[i][0]) + mpfr(random.random()) / 2048
        u = mpfr(random.uniform(-1, 1) * 1e-7)

        def p(s, t, r=0):
            return flows[r].map(y + s * d, u + t * d)

        o, e, w, n, s, ne, sw = p(0, 0), p(1, 0), p(-1, 0), p(0, 1), p(0, -1), p(1, 1), p(-1, -1)
        cp, cm = p(0, 0, 1), p(0, 0, -1)
        first = lambda f, g, k: (f[k] - g[k]) / (2 * d)
        second = lambda f, g, k: (f[k] - 2 * o[k] + g[k]) / d**2
        mixed = lambda k: (second(ne, sw, k) - second(e, w, k) - second(n, s, k)) / 2
        a, b, alpha, beta = first(e, w, 0), first(n, s, 0), first(e, w, 1), first(n, s, 1)
        found = [o[0], o[1], a, b, alpha, beta]
        for k in (0, 1):
            found += [second(e, w, k), mixed(k), second(n, s, k)]
        found += [gmpy2.log(a * beta - b * alpha), first(cp, cm, 0), first(cp, cm, 1)]
        ends = cells[i][1:25] + det[i][1:7]
        for k, q in enumerate(found):
            l, r = ends[2 * k], ends[2 * k + 1]
            slack = 1e-10 if 6 <= k < 12 else 0.0
            if not l - slack <= q <= r + slack:
                outside += 1
                print("OUTSIDE cell", i, NAMES[k], float(q), l, r)
            elif r > l:
                nearest = min(nearest, float(min(q - l, r - q) / (r - l)))
    print(
        f"seed {seed}: {points} points, {len(NAMES) * points} numbers, {outside} outside; "
        f"nearest to an end: {nearest:.4f} of the width"
    )
    sys.exit(1 if outside else 0)


if __name__ == "__main__":
    main()
