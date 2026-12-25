"""Dernier tour, paper G.  Checks for Lemma lem:mu2 (MU formulas with clauses of length <= 2
have at most 3h-1 clauses) and Corollary: W_3(7) <= 21, W_3(8) <= 28 (exact rationals).

1. Exact rational arithmetic for the three cases of the proof of W_3(h) <= C(h,2), h = 7, 8.
2. Random MU formulas with clauses of length <= 2 (random unsatisfiable 2-CNF, shrunk to an MU
   core by deletion), h = 2..9: |F| <= 3h-1, and the shortest-path facts used in the proof
   (the minimal k = min dist(z, -z) satisfies k <= h; F = cl(P) u cl(Q)).
3. CP-SAT: maximum number of clauses of an MU formula with all clauses of length exactly 2,
   h = 2..5 (time limit 120 s each).
"""
import itertools, random, sys, time
from fractions import Fraction
from math import comb
from collections import deque

print("== 1. exact rationals ==")
def c(h, b):
    return Fraction(sum(comb(h, j) for j in range(b, h + 1)), 2 ** h) / comb(h, b)
corbound = {}
for h in range(0, 10):
    vals = [Fraction(3 - b) / c(h, b) for b in range(0, min(h, 2) + 1)]
    corbound[h] = int(max(vals))  # floor, values positive
print("Cor 4.2 bound for h=0..9:", [corbound[h] for h in range(10)])
for h in (5, 6, 7, 8, 9):
    unit = 1 + corbound[h - 1]
    tern = (1 - c(h, 3)) / c(h, 2)
    pure = 3 * h - 1
    B = max(unit, int(tern), pure)
    print(f"h={h}: unit case <= 1+{corbound[h-1]}={unit}; with a ternary clause b2 <= floor({tern}) = {int(tern)} "
          f"({float(tern):.4f}); pure binary <= 3h-1 = {pure}; max = {B}; C(h,2) = {comb(h,2)}; ok: {B <= comb(h,2)}")
print("n >= 17 and W_3(h) >= n  =>  h >= 7:", all(corbound[h] < 17 for h in range(7)))
sys.stdout.flush()

print("== 2. random MU formulas with clauses of length <= 2 ==")
def lit_neg(l): return (l[0], 1 - l[1])          # literal (var, sign): sign 1 = positive
def sat(F, h):
    for a in range(2 ** h):
        if all(any(((a >> v) & 1) == s for v, s in C) for C in F):
            return True
    return False
def shrink(F, h):
    F = list(F)
    i = 0
    while i < len(F):
        G = F[:i] + F[i + 1:]
        if not sat(G, h):
            F = G
        else:
            i += 1
    return F
def graph(F):
    E = {}
    for C in F:
        C = list(C)
        if len(C) == 1:
            a = C[0]; E.setdefault(lit_neg(a), []).append((a, frozenset(C)))
        else:
            a, b = C
            E.setdefault(lit_neg(a), []).append((b, frozenset(C)))
            E.setdefault(lit_neg(b), []).append((a, frozenset(C)))
    return E
def bfs(E, s, t):
    prev = {s: None}; dq = deque([s])
    while dq:
        u = dq.popleft()
        if u == t: break
        for v, C in E.get(u, []):
            if v not in prev:
                prev[v] = (u, C); dq.append(v)
    if t not in prev: return None
    path = []; u = t
    while prev[u] is not None:
        p, C = prev[u]; path.append(C); u = p
    return path[::-1]
random.seed(20261218)
stats = {}
bad = 0
for trial in range(3000):
    h = random.randint(2, 9)
    lits = [(v, s) for v in range(h) for s in (0, 1)]
    F = set()
    while True:
        if random.random() < 0.05:
            C = frozenset([random.choice(lits)])
        else:
            v, w = random.sample(range(h), 2)
            C = frozenset([(v, random.randint(0, 1)), (w, random.randint(0, 1))])
        F.add(C)
        if len(F) > 3 and not sat(F, h):
            break
    M = shrink(F, h)
    E = graph(M)
    best = None
    for v in range(h):
        for s in (0, 1):
            z = (v, s)
            P = bfs(E, z, lit_neg(z)); Q = bfs(E, lit_neg(z), z)
            if P is not None and Q is not None and (best is None or len(P) < best[0]):
                best = (len(P), P, Q)
    k, P, Q = best
    ok = len(M) <= 3 * h - 1 and k <= h and set(P) | set(Q) == set(M)
    if not ok: bad += 1
    stats[h] = max(stats.get(h, 0), len(M))
print("trials 3000, violations:", bad)
print("largest MU core seen per h:", dict(sorted(stats.items())), "(3h-1 =", {h: 3*h-1 for h in sorted(stats)}, ")")
sys.stdout.flush()

print("== 3. CP-SAT maximum, all clauses of length exactly 2 ==")
from ortools.sat.python import cp_model
def fal(C, p): return all(((p >> v) & 1) == (1 - s) for v, s in C)   # literal false at p
for h in range(2, 6):
    cl = [frozenset([(i, si), (j, sj)]) for i, j in itertools.combinations(range(h), 2) for si in (0, 1) for sj in (0, 1)]
    m = cp_model.CpModel(); s = [m.NewBoolVar("") for _ in cl]
    F_at = {p: [k for k, C in enumerate(cl) if fal(C, p)] for p in range(2 ** h)}
    for p in range(2 ** h): m.AddBoolOr([s[k] for k in F_at[p]])
    for k, C in enumerate(cl):
        pis = []
        for p in range(2 ** h):
            if fal(C, p):
                x = m.NewBoolVar(""); m.AddImplication(x, s[k])
                for d in F_at[p]:
                    if d != k: m.AddImplication(x, s[d].Not())
                pis.append(x)
        m.AddBoolOr(pis).OnlyEnforceIf(s[k])
    m.Maximize(sum(s))
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = 120; sol.parameters.num_workers = 4
    t = time.time(); st = sol.Solve(m)
    print(f"h={h}: status {sol.StatusName(st)}, max = {int(sol.ObjectiveValue())}, 2h = {2*h}, 3h-1 = {3*h-1}, {time.time()-t:.1f}s")
    sys.stdout.flush()
