"""Check (ii): a critical orbit of `lines` is computed again with Taylor steps of fixed size.

usage:  check_orbit.py FILE BITS ORDER STEP RETURNS         FILE: output of `lines` for one word

The start point is read from the first line of the file with all its digits. Every abscissa must agree with the table up to 1e-13.
The table has 17 digits, so differences up to 2e-15 are rounding errors of the table.
"""

import re
import sys
from pathlib import Path

import gmpy2
from gmpy2 import mpfr

from rossler import Flow, zeta


def main():
    path, bits, order, step, returns = Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
    gmpy2.get_context().precision = bits
    lines = path.read_text().splitlines()
    head = re.search(r"p (\d+) K (\d+) start (-?)([0-9a-f]+)", lines[0])
    digits, length = int(head[1]), int(head[2])
    y = mpfr(int(head[4], 16) * (-1 if head[3] else 1)) / mpfr(2) ** digits
    rows = {int(t[0]): t for t in (line.split() for line in lines[1:]) if t[0] != "#"}
    flow = Flow(order, step)
    z = zeta(y)
    worst, last = 0.0, None
    for age in range(-length, returns - length):
        if age not in rows:
            break
        difference = abs(float(y - mpfr(rows[age][1])))
        if not difference < 1e-13:
            sys.exit(f"{path.stem}: age {age}: difference {difference:.1e}")
        worst, last = max(worst, difference), age
        y, z = flow.first_return(y, z)
    end = " (end of the table)" if last == max(rows) else ""
    print(f"{path.stem}: agreement up to the age {last}{end}, largest difference {worst:.1e}")


if __name__ == "__main__":
    main()
