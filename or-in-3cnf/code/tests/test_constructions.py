"""Exhaustive / random checks of the constructions in encodings.py.
For each input word x we count the extensions (up to 3) with a SAT solver."""
import itertools, random, sys
from pysat.solvers import Solver
from or_encodings import encode_or, encode_th2, H_or

def count_ext(clauses, n, nvars, x, cap=3):
    with Solver(name="cadical153", bootstrap_with=clauses) as S:
        assum = [(i + 1) if x[i] else -(i + 1) for i in range(n)]
        c = 0
        aux = range(n + 1, nvars + 1)
        while c < cap and S.solve(assumptions=assum):
            mdl = S.get_model(); c += 1
            S.add_clause([-mdl[v - 1] for v in aux])
        return c

def check(n, mode, words, force_grid=False):
    h, cl = encode_or(n, mode, force_grid)
    assert all(1 <= len(c) <= 3 for c in cl)
    nv = n + h
    for x in words:
        c = count_ext(cl, n, nv, x)
        want = {"unique": int(any(x)), "count": min(3, sum(x)), "exist": None}[mode]
        if mode == "exist":
            assert (c > 0) == any(x), (n, x)
        else:
            assert c == want, (n, mode, x, c)
    return h, len(cl)

if __name__ == "__main__":
    random.seed(1)
    print("H_or(n) for n=1..40:", [H_or(n) for n in range(1, 41)])
    for n in range(1, 13):
        W = list(itertools.product((0, 1), repeat=n))
        hu, _ = check(n, "unique", W)
        hg, _ = check(n, "unique", W, force_grid=True)
        hc, _ = check(n, "count", W)
        print(f"n={n:3d}: all {len(W)} words OK; unique(best) aux={hu}, unique(grid forced) aux={hg}, count aux={hc}", flush=True)
    for n in (5, 8, 11):
        W = list(itertools.product((0, 1), repeat=n))
        hg, _ = check(n, "unique", W, force_grid=2)
        print(f"n={n:3d}: all words OK with nested grids (depth 2), aux={hg}", flush=True)
    for n in (20, 40, 60, 100, 200):
        W = [tuple(0 for _ in range(n))] + [tuple(int(i == k) for i in range(n)) for k in range(n)]
        W += [tuple(int(random.random() < p) for _ in range(n)) for p in (0.02, 0.05, 0.2, 0.5) for _ in range(10)]
        h, m = check(n, "unique", W); check(n, "count", W[:30])
        print(f"n={n:3d}: {len(W)} words OK (zero, all units, random); aux={h}", flush=True)
    for n in range(2, 11):
        h, cl = encode_th2(n)
        for x in itertools.product((0, 1), repeat=n):
            ok = count_ext(cl, n, n + h, x, cap=1) > 0
            assert ok == (sum(x) >= 2), (n, x)
        print(f"Th2 n={n}: all words OK, aux={h}")
    for n in (10**4, 10**6):
        print(f"n={n}: H_or={H_or(n)}")
