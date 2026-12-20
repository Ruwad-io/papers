"""Minimum number of clauses of a CNF F(x,y) with clauses of length <= 3,
n inputs and h auxiliary variables, such that for every x:
   #{y : F(x,y)} = 1 if x != 0, and 0 if x = 0      (unique extension)
or, with --exist, such that  exists y F(x,y)  <=>  x != 0.
Direct SAT encoding (pysat, CaDiCaL), exhaustive in K.
Usage: python min_clauses_unique.py n h [--exist]"""
import itertools, sys
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def run(n, h, K, exist=False):
    V = n + h
    cls = []
    for b in range(1, 4):
        for S in itertools.combinations(range(V), b):
            for sg in itertools.product((0, 1), repeat=b):
                cls.append(tuple(zip(S, sg)))   # literal (v, sg): sg=1 positive
    pool = IDPool(); cnf = CNF()
    s = [pool.id(("s", j)) for j in range(len(cls))]
    def falsified(C, a):  # a = assignment tuple of length V
        return all(a[v] != sg for v, sg in C)
    for xi in range(1 << n):
        x = [(xi >> i) & 1 for i in range(n)]
        if xi:
            w = [pool.id(("w", xi, j)) for j in range(h)]
        for yi in range(1 << h):
            y = [(yi >> j) & 1 for j in range(h)]
            a = x + y
            F = [s[j] for j, C in enumerate(cls) if falsified(C, a)]
            if xi == 0:
                cnf.append(F); continue
            neq = [(-w[j] if y[j] else w[j]) for j in range(h)]  # literal true iff w_j != y_j
            for f in F:                       # y = w(x) -> no selected clause falsified
                cnf.append(neq + [-f])
            if not exist:                     # y != w(x) -> some selected clause falsified
                e = pool.id(("eq", xi, yi))
                cnf.append(F + [e])
                for j in range(h):
                    cnf.append([-e, -neq[j]])
    card = CardEnc.atmost(lits=s, bound=K, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    with Solver(name="cadical153", bootstrap_with=cnf.clauses) as S:
        if S.solve():
            m = set(l for l in S.get_model() if l > 0)
            return [cls[j] for j in range(len(cls)) if s[j] in m]
    return None

def show(C, n):
    return "(" + " v ".join(("" if sg else "~") + (f"x{v+1}" if v < n else f"y{v-n+1}") for v, sg in C) + ")"

if __name__ == "__main__":
    n, h = int(sys.argv[1]), int(sys.argv[2]); exist = "--exist" in sys.argv
    K = 1
    while True:
        sol = run(n, h, K, exist)
        if sol is not None:
            print(f"n={n} h={h} {'exist' if exist else 'unique'}: min clauses = {K}")
            print("  " + " ".join(show(C, n) for C in sol)); break
        print(f"n={n} h={h}: no encoding with {K} clauses", flush=True)
        K += 1
