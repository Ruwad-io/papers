"""Referee checks (18 Dec 2026), independent of the other scripts.
 1. Theorem 4 construction (width d = r+1, r selections on an r-dimensional grid) for d = 4, 5:
    every input x of n <= 11 (d=4) / n <= 7 (d=5) is checked: F(x,.) satisfiable iff x != 0,
    and all clauses have length <= d.
 2. Remark 5.3 (k selections) for k = 3: represents Th^n_3, n <= 9, all inputs.
 3. Unit-clause reduction used for W_3(7): on random MU 3-CNFs with a unit clause,
    slack(M) <= 1 + slack(M') where M' is the reduct.
"""
import itertools, math, random
from pysat.solvers import Solver
from pysat.formula import IDPool

def or_encoder(X, d, pool):
    """d-CNF for OR(X) via chain splitting; returns clauses."""
    X = list(X)
    if len(X) <= d: return [X]
    out = []; cur = X[:d-1]
    rest = X[d-1:]
    while len(cur) + len(rest) > d:
        z = pool.id(("z", pool.top + 1)); out.append(cur + [z]); cur = [-z] + rest[:d-2]; rest = rest[d-2:]
    out.append(cur + rest); return out

def thm4(n, d):
    r = d - 1; pool = IDPool()
    x = [pool.id(("x", i)) for i in range(n)]
    N = r
    while math.comb(N, r) < n: N += 1
    m = 1
    while m ** r < N: m += 1
    grid = list(itertools.product(range(m), repeat=r))
    U = grid[:N]; y = {c: pool.id(("y", c)) for c in U}
    X = {(q, a, i): pool.id(("X", q, a, i)) for q in range(r) for a in range(r) for i in range(m)}
    F = []
    for q in range(r):
        for a in range(r):
            F += or_encoder([X[q, a, i] for i in range(m)], d, pool)
        for c in grid:
            cl = [-X[q, a, c[a]] for a in range(r)]
            F.append(cl + [y[c]] if c in y else cl)
    for q, q2 in itertools.combinations(range(r), 2):
        tau = [pool.id(("t", q, q2, a)) for a in range(r)]
        F.append(tau)
        for a in range(r):
            for i in range(m):
                F.append([-tau[a], -X[q, a, i], -X[q2, a, i]])
    sets = list(itertools.combinations(U, r))
    for k, T in enumerate(sets):
        cl = [-y[u] for u in T]
        F.append(cl + [x[k]] if k < n else cl)
    assert max(len(C) for C in F) <= d
    return F, x, pool.top - n

def check(F, x, f):
    n = len(x)
    with Solver(name="cadical153", bootstrap_with=F) as S:
        for bits in itertools.product((0, 1), repeat=n):
            assum = [v if b else -v for v, b in zip(x, bits)]
            assert S.solve(assumptions=assum) == f(bits), bits

for d, nmax in ((4, 11), (5, 7)):
    for n in range(1, nmax + 1):
        F, x, h = thm4(n, d); check(F, x, any)
    print(f"Theorem 4 construction, d={d}: all inputs OK for n <= {nmax} (aux at n={nmax}: {h})")

def thk(n, k):
    pool = IDPool(); x = [pool.id(("x", i)) for i in range(n)]
    m = math.isqrt(n - 1) + 1 if n > 1 else 1
    cell = {(i, j): x[i * m + j] for i in range(m) for j in range(m) if i * m + j < n}
    R = {(q, i): pool.id(("R", q, i)) for q in range(k) for i in range(m)}
    C = {(q, j): pool.id(("C", q, j)) for q in range(k) for j in range(m)}
    F = []
    for q in range(k):
        F += or_encoder([R[q, i] for i in range(m)], 3, pool)
        F += or_encoder([C[q, j] for j in range(m)], 3, pool)
        for i in range(m):
            for j in range(m):
                cl = [-R[q, i], -C[q, j]]
                F.append(cl + [cell[i, j]] if (i, j) in cell else cl)
    for q, q2 in itertools.combinations(range(k), 2):
        t = pool.id(("t", q, q2))
        for i in range(m): F.append([-R[q, i], -R[q2, i], t])
        for j in range(m): F.append([-C[q, j], -C[q2, j], -t])
    assert max(len(c) for c in F) <= 3
    return F, x

for n in range(3, 10):
    F, x = thk(n, 3); check(F, x, lambda b: sum(b) >= 3)
print("Remark 5.3 with k=3: Th^n_3 represented, all inputs, n <= 9")

def is_unsat(M, h):
    for u in range(1 << h):
        if all(any(((u >> abs(l) - 1) & 1) == (l > 0) for l in C) for C in M): return False
    return True
def shrink_mu(M, h):
    M = list(M); i = 0
    while i < len(M):
        T = M[:i] + M[i+1:]
        if is_unsat(T, h): M = T
        else: i += 1
    return M
random.seed(1); cnt = 0
while cnt < 300:
    h = random.randint(2, 6)
    M = []
    while not is_unsat(M, h):
        b = random.choice((1, 2, 2, 3, 3, 3)); vs = random.sample(range(1, h + 1), min(b, h))
        M.append(tuple(v if random.random() < .5 else -v for v in vs))
    M = shrink_mu(list(set(M)), h)
    units = [C for C in M if len(C) == 1]
    if not units or () in M: continue
    l = units[0][0]
    Mp = [tuple(t for t in C if t != -l) for C in M if C != (l,)]
    assert is_unsat(Mp, h) and len(shrink_mu(Mp, h)) == len(Mp) and len(set(Mp)) == len(Mp)
    assert sum(3 - len(C) for C in M) <= 1 + sum(3 - len(C) for C in Mp)
    cnt += 1
print("unit reduction slack(M) <= 1 + slack(M'): 300 random MU formulas OK")

# 4. W_3(8) >= 16: the 2-CNF cycle y1->y2->...->yh->~y1->...->~yh->y1 (2h clauses) is MU.
h = 8
lits = [i for i in range(1, h + 1)] + [-i for i in range(1, h + 1)]
M = [(-lits[i], lits[(i + 1) % (2 * h)]) for i in range(2 * h)]
assert is_unsat(M, h) and all(not is_unsat(M[:i] + M[i+1:], h) for i in range(len(M)))
print(f"cycle 2-CNF on h={h} variables with {2*h} binary clauses is MU (W_3(8) >= 16)")
