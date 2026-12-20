"""Decide whether W_3(7) >= target (default 15) with a SAT solver.

Reductions (proved in the paper, Lemma 6.1):
 * if an MU formula on h variables has a unit clause, its slack is <= 1 + W_3(h-1);
   since W_3(6) = 12, slack >= 14 on 7 variables forces: no unit and no empty clause;
 * then slack = number of binary clauses.
Symmetry breaking (sound): some binary clause exists; by permuting variables and
flipping signs we may assume it is (y0 v y1) and that its private point is 0.
Encoding: s_C (clause selected), every point covered, every selected clause has a
private point, at least `target` selected binary clauses.
Usage: python w7_decide.py [h] [target] [solver]"""
import itertools, sys, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

h = int(sys.argv[1]) if len(sys.argv) > 1 else 7
target = int(sys.argv[2]) if len(sys.argv) > 2 else 15
sname = sys.argv[3] if len(sys.argv) > 3 else "cadical195"
pool = IDPool()
cls = []
for b in (2, 3):
    for S in itertools.combinations(range(h), b):
        for signs in itertools.product((0, 1), repeat=b):
            cls.append(tuple(zip(S, signs)))   # subcube y_i = sign_i
inC = lambda C, u: all(((u >> i) & 1) == s for i, s in C)
pts = range(1 << h)
cover = {u: [j for j, C in enumerate(cls) if inC(C, u)] for u in pts}
s = [pool.id(("s", j)) for j in range(len(cls))]
F = CNF()
for u in pts:
    F.append([s[j] for j in cover[u]])
for j, C in enumerate(cls):
    ps = []
    for u in pts:
        if inC(C, u):
            p = pool.id(("p", j, u)); ps.append(p)
            F.append([-p, s[j]])
            for k in cover[u]:
                if k != j: F.append([-p, -s[k]])
    F.append([-s[j]] + ps)
bins = [s[j] for j, C in enumerate(cls) if len(C) == 2]
card = CardEnc.atleast(lits=bins, bound=target, vpool=pool, encoding=EncType.seqcounter)
F.extend(card.clauses)
j0 = cls.index(((0, 0), (1, 0)))
F.append([s[j0]]); F.append([pool.id(("p", j0, 0))])
print(f"h={h} target={target}: {pool.top} vars, {len(F.clauses)} clauses, solver {sname}", flush=True)
t = time.time()
with Solver(name=sname, bootstrap_with=F.clauses) as S:
    r = S.solve()
    print(f"h={h} target={target}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.0f} s)", flush=True)
    if r:
        m = set(l for l in S.get_model() if l > 0)
        M = [cls[j] for j in range(len(cls)) if s[j] in m]
        ok = all(any(inC(C, u) for C in M) for u in pts) and all(
            any(inC(C, u) and sum(inC(D, u) for D in M) == 1 for u in pts) for C in M)
        print("MU check:", ok, "binary:", sum(len(C) == 2 for C in M)); print(sorted(M, key=len))
