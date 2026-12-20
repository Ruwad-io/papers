"""Decide whether W_3(h) >= target (feasibility version of wmax_cpsat.py), with the
symmetry breaking: sign changes act transitively on the cube, so we may assume that
the all-zero point is private for some clause."""
import sys
from ortools.sat.python import cp_model
from wmax_cpsat import clauses, is_MU
h, target, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
cls = clauses(h, 3); pts = range(1 << h)
inC = lambda C, u: all(((u >> i) & 1) == s for i, s in C)
m = cp_model.CpModel()
s = [m.NewBoolVar("") for _ in cls]
cover = {u: [j for j, C in enumerate(cls) if inC(C, u)] for u in pts}
for u in pts: m.AddBoolOr([s[j] for j in cover[u]])
priv = {u: m.NewBoolVar("") for u in pts}
for u in pts: m.Add(sum(s[j] for j in cover[u]) == 1).OnlyEnforceIf(priv[u])
for j, C in enumerate(cls):
    ps = []
    for u in pts:
        if inC(C, u):
            p = m.NewBoolVar(""); m.AddImplication(p, priv[u]); m.AddImplication(p, s[j]); ps.append(p)
    m.AddBoolOr(ps).OnlyEnforceIf(s[j])
m.Add(sum((3 - len(C)) * s[j] for j, C in enumerate(cls)) >= target)
# symmetry: the point 0 is private for its clause and that clause is negative-free... (sign flips
# act transitively on points, so we may assume 0 is a private point of some clause)
m.Add(priv[0] == 1)
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = 4
st = sol.Solve(m)
print(f"h={h} target={target}: {sol.StatusName(st)}", flush=True)
if st in (cp_model.FEASIBLE, cp_model.OPTIMAL):
    M = [cls[j] for j in range(len(cls)) if sol.Value(s[j])]
    assert is_MU(h, M); print(sorted(M, key=len))
