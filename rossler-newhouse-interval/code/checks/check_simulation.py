"""Check (vii): a simulation in double precision, compared with the facts (F3), (F4), (F6) and with the lemma on passages.

usage:  check_simulation.py CELLS_DIR DET_DIR LINES_DIR WORDS SEED ORBITS RETURNS OUT_WORDS
        in run_checks.sh: four processes, 4000 orbits with 100 returns each, together 1.6e6 returns

Random points of the attractor are followed together with a tangent vector (numpy, Taylor polynomials of degree 20, step 1/16).
 (F3)  When y is in Z_1, the symbols of the last seven points must be a word of the list.
 (F4)  While the orbit is outside Z, the growth of the vector over n steps is at least 0.135 * 1.15^n, and at least 1.757 when the
       orbit arrives in Z.
 (F6)  The exit ages are computed from the critical orbits with the recursion of the article. From an arrival in Z to the
       first point in Z at or after the exit age, the vector grows at least by the factor 43.39.
The words that occur are written to OUT_WORDS; run_checks.sh checks that all 40 words occur.
"""

import sys
from pathlib import Path

import numpy as np

from check_cells import table
from rossler import FOLD, zeta

ZONE = 0.1
ORDER, STEP = 20, 1 / 16
TRANSIENT = 30


def returns(y, z, vy, vz):
    """One return for arrays of points and vectors. The vector is multiplied at each return so that its first component is 1.
    Returns the new points and vectors, and the factors by which the first component was multiplied."""
    n = len(y)
    state = np.stack([np.zeros(n), y, z, np.zeros(n), vy, vz])
    out = np.empty((5, n))
    left = np.arange(n)  # indices of the orbits that have not arrived yet
    first = True
    while len(left):
        c = np.empty((ORDER + 1, 6, len(left)))
        c[0] = state
        for k in range(ORDER):
            X, Z = c[: k + 1, 0], c[: k + 1, 2]
            zx = np.einsum("ij,ij->j", Z, X[::-1])
            dzx = np.einsum("ij,ij->j", c[: k + 1, 5], X[::-1]) + np.einsum("ij,ij->j", Z, c[k::-1, 3])
            p = c[k]
            q = c[k + 1]
            q[0] = -(p[1] + p[2])
            q[1] = p[0] + 0.2 * p[1]
            q[2] = zx - 5.7 * p[2] + (0.2 if k == 0 else 0.0)
            q[3] = -(p[4] + p[5])
            q[4] = p[3] + 0.2 * p[4]
            q[5] = dzx - 5.7 * p[5]
            q /= k + 1

        def value(coefficients, t):
            s = coefficients[-1].copy()
            for a in coefficients[-2::-1]:
                s = s * t + a
            return s

        new = value(c, STEP)
        arrived = (state[0] < 0) & (new[0] >= 0) & (not first)
        if arrived.any():
            d = c[:, :, arrived]
            slope = d[1:, 0] * np.arange(1, ORDER + 1)[:, None]
            t = STEP * d[0, 0] / (d[0, 0] - new[0, arrived])
            for _ in range(6):
                t -= value(d[:, 0], t) / value(slope, t)
            s = value(d, t)
            speed = -(s[1] + s[2])
            r = s[3] / speed
            ay = s[4] - r * (0.2 * s[1])
            az = s[5] - r * (0.2 - 5.7 * s[2])
            out[:, left[arrived]] = s[1], s[2], ay, az, np.sign(ay)
        left, state = left[~arrived], new[:, ~arrived]
        first = False
    factor = out[2]
    return out[0], out[1], np.ones(n), out[3] / factor, factor


def exit_ages(cells, det, folder):
    """For each word: the depths t_- of the 4420 intervals, and the exit ages, with the recursion (E) of the article."""
    corner = lambda t, k: max(abs(t[k]), abs(t[k + 1]))
    # upper bounds of |D^2 Y(v,v)| in the cone and of b, and the bound for the slopes, from the tables
    second = max(corner(t, 13) + 2e-4 * corner(t, 15) + 1e-8 * corner(t, 17) for t in cells.values())
    b = max(corner(t, 7) for t in cells.values())
    # alpha and beta: value at the center plus the variation on the cell
    alpha = max(corner(det[i], 15) + corner(t, 19) / 4096 + corner(t, 21) * 1e-7 for i, t in cells.items())
    beta = max(corner(det[i], 17) + corner(t, 21) / 4096 + corner(t, 23) * 1e-7 for i, t in cells.items())
    m = 2.1 * (alpha + 1e-4 * beta)
    t = 1e-39 * 1.02 ** np.arange(4420)
    result, extreme = {}, []
    for path in sorted(Path(folder).glob("*.txt")):
        rows = [line.split() for line in path.read_text().splitlines()[1:]]
        a = [abs(float(r[3])) for r in rows if int(r[0]) >= 0]
        e, ln_d = np.full(len(t), 1e-9), 0.0
        age = np.zeros(len(t), dtype=int)
        for i in range(1, len(a)):
            x = np.exp(np.log(1.676 / 2) + 2 * np.log(np.minimum(1.02 * t, 0.101)) + ln_d + e)
            age[(age == 0) & (x > 0.01 * a[i])] = i
            if age.all():
                break
            slopes = 4.1e-5 if i == 1 else m / a[i - 1]
            e = np.where(age == 0, e - np.log1p(-np.minimum(0.5, (1.001 * second * x + b * slopes + 1e-13) / a[i])), e)
            ln_d += np.log(a[i])
        extreme.append((age.min(), age.max(), e.max()))
        result[path.stem] = age
    first, last, exponent = min(x[0] for x in extreme), max(x[1] for x in extreme), max(x[2] for x in extreme)
    if not (2 <= first and last <= 431 and exponent <= 0.085):
        sys.exit(f"exit ages between {first} and {last}, exponent {exponent:.4f}: OUTSIDE the bounds of (F6)")
    return t, result


def main():
    cells, det = table(sys.argv[1]), table(sys.argv[2])
    words = {line.split()[0] for line in Path(sys.argv[4]).read_text().splitlines()}
    seed, orbits, steps = map(int, sys.argv[5:8])
    depths, ages = exit_ages(cells, det, sys.argv[3])

    generator = np.random.default_rng(seed)
    y = generator.uniform(-10.2, -3.4, orbits)
    z, vy, vz = zeta(y), np.ones(orbits), np.zeros(orbits)
    points, factors, slopes = [], [], []
    for n in range(TRANSIENT + steps):
        if n >= TRANSIENT:
            points.append(y)
            d = 1e-6
            slopes.append(np.abs(vz - (zeta(y + d) - zeta(y - d)) / (2 * d)))
        y, z, vy, vz, factor = returns(y, z, vy, vz)
        if n >= TRANSIENT:
            factors.append(np.log(np.abs(factor)))
    points, slopes = np.array(points), np.array(slopes)
    growth = np.vstack([np.zeros(orbits), np.cumsum(factors, axis=0)])  # growth[n]: ln of the growth up to the time n
    inside = np.abs(points - FOLD) <= ZONE

    # (F3)
    found, unknown = set(), 0
    for n in range(7, steps):
        for i in np.nonzero(np.abs(points[n] - FOLD) <= ZONE + 0.001)[0]:
            word = "".join("L" if points[n - k, i] < FOLD else "R" for k in range(1, 8))
            found.add(word)
            unknown += word not in words

    # (F4): the largest value of growth - n ln 1.15, or of growth, over the starting times of the present stay outside Z
    rate = np.log(1.15)
    any_time = arrival = np.inf
    start_rate, start = np.full(orbits, -np.inf), np.full(orbits, -np.inf)
    for n in range(steps):
        any_time = min(any_time, np.min(growth[n] - n * rate - start_rate))
        if inside[n].any():
            arrival = min(arrival, np.min((growth[n] - start)[inside[n]]))
        start_rate[inside[n]] = start[inside[n]] = -np.inf
        use = ~inside[n] & (slopes[n] <= 1e-4)
        start_rate[use] = np.maximum(start_rate, growth[n] - n * rate)[use]
        start[use] = np.maximum(start, growth[n])[use]

    # (F6) and the lemma on passages
    least, passages, longest = np.inf, 0, 0
    for i in range(orbits):
        times = np.nonzero(inside[:, i])[0]
        times = times[times >= 7]
        k = 0
        while k < len(times):
            n = times[k]
            word = "".join("L" if points[n - s, i] < FOLD else "R" for s in range(1, 8))
            depth = abs(points[n, i] - FOLD)
            age = ages[word][np.searchsorted(depths, depth, side="right") - 1]
            k = np.searchsorted(times, n + age)
            if k < len(times):
                least = min(least, growth[times[k], i] - growth[n, i])
                passages += 1
                longest = max(longest, age)
    any_time, arrival, least = (float(np.exp(x)) for x in (any_time, arrival, least))
    Path(sys.argv[8]).write_text("\n".join(sorted(found)) + "\n")
    good = unknown == 0 and any_time >= 0.135 and arrival >= 1.757 and least >= 43.39
    print(
        f"seed {seed}: {orbits * steps} returns, {len(found)} words, {unknown} points with another word; growth outside Z: "
        f">= {any_time:.4f} * 1.15^n, >= {arrival:.4f} at an arrival; {passages} passages, exit ages <= {longest}, "
        f"growth between arrivals >= {least:.2f}: {'inside the bounds' if good else 'OUTSIDE the bounds'}"
    )
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
