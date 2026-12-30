"""Check (iii): every step of the 40 critical orbits against the tables of `cells` and `det`.

usage:  check_steps.py CELLS_DIR DET_DIR LINES_DIR

`lines` and `cells` use different integrators and different arithmetic. For each age j >= 0 the abscissa y(c_{j+1}) must be in the
interval that Taylor's formula of order 2 gives on the cell of c_j, and for j >= 1 the factor a_j must be in a + b [-1e-4, 1e-4].
(The program `passages` makes the same test with its own code.)
"""

import sys
from pathlib import Path

from check_cells import table

Y0, WIDTH, ETA = -10.58, 1 / 2048, 1e-7


def main():
    cells, det = table(sys.argv[1]), table(sys.argv[2])
    steps = outside = 0
    widest, words = 0.0, 0
    for path in sorted(Path(sys.argv[3]).glob("*.txt")):
        rows = [line.split() for line in path.read_text().splitlines()[1:]]
        orbit = [(int(t[0]), float(t[1]), float(t[3])) for t in rows if int(t[0]) >= 0]
        words += 1
        for (j, y, factor), (_, image, _) in zip(orbit, orbit[1:]):
            i = int((y - Y0) / WIDTH)
            h = y - (cells[i][0] + WIDTH / 2)
            a, b, second = cells[i][5:7], cells[i][7:9], cells[i][13:15]
            y_center, a_center = det[i][7:9], det[i][11:13]
            error = b[1] * ETA + 1e-13
            ends = [
                y_center[k] + min(a_center[0] * h, a_center[1] * h) + second[0] * h * h / 2 - error
                if k == 0
                else y_center[k] + max(a_center[0] * h, a_center[1] * h) + second[1] * h * h / 2 + error
                for k in (0, 1)
            ]
            widest = max(widest, ends[1] - ends[0])
            good = ends[0] <= image <= ends[1]
            if j >= 1:
                good = good and a[0] - 1e-4 * b[1] <= factor <= a[1] + 1e-4 * b[1]
            steps += 1
            if not good:
                outside += 1
                print("OUTSIDE", path.stem, "age", j)
    print(f"{words} orbits, {steps} steps, {outside} outside; largest width of an interval for y: {widest:.1e}")
    sys.exit(1 if outside or words != 40 else 0)


if __name__ == "__main__":
    main()
