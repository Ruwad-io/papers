"""Geometry and instance generators for LINE-3-SAT_p (impact-asym experiments).
Points: F_p^k (p odd) or F_2^k minus 0 (p=2), encoded as integers 0..p^k-1 (base-p digits).
Variables are numbered 1..|P| (DIMACS)."""
import itertools, random

def points_and_lines(p, k):
    N = p**k
    def add(a, b):
        r = 0; m = 1
        for _ in range(k):
            r += ((a % p + b % p) % p) * m
            a //= p; b //= p; m *= p
        return r
    def neg(a):
        r = 0; m = 1
        for _ in range(k):
            r += ((-(a % p)) % p) * m; a //= p; m *= p
        return r
    pts = list(range(1, N)) if p == 2 else list(range(N))
    idx = {x: i+1 for i, x in enumerate(pts)}
    lines = set()
    for i, x in enumerate(pts):
        for y in pts[i+1:]:
            z = neg(add(x, y))
            if z in idx and z != x and z != y:
                lines.add(tuple(sorted((idx[x], idx[y], idx[z]))))
    return len(pts), sorted(lines)

def random_signs(lines, rng):
    return [[v if rng.random() < 0.5 else -v for v in l] for l in lines]

def planted(lines, nvars, rng):
    a = [None] + [rng.random() < 0.5 for _ in range(nvars)]
    cls = []
    for l in lines:
        while True:
            c = [v if rng.random() < 0.5 else -v for v in l]
            if any((lit > 0) == a[abs(lit)] for lit in c): break
        cls.append(c)
    return cls, a

def random_3cnf(nvars, m, rng):
    cls = []
    for _ in range(m):
        vs = rng.sample(range(1, nvars+1), 3)
        cls.append([v if rng.random() < 0.5 else -v for v in vs])
    return cls

def to_widthsat_input(cls, n, w):
    s = [f"{n} {len(cls)} {w}"]
    for c in cls: s.append(" ".join(map(str, [len(c)] + list(c))))
    return "\n".join(s) + "\n"

if __name__ == '__main__':
    for p, k in [(2,3),(2,4),(2,5),(3,2),(3,3),(5,2),(7,2)]:
        n, L = points_and_lines(p, k)
        print(p, k, 'points', n, 'lines', len(L))
