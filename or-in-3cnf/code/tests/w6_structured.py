"""Targeted search: an MU 3-CNF on 6 variables containing the 10 clauses
(~y_u v ~y_v), 0<=u<v<=4, with slack >= target."""
import sys
from ortools.sat.python import cp_model
from wmax_cpsat import clauses, is_MU
h, target, tl = 6, int(sys.argv[1]), float(sys.argv[2])
cls = clauses(h, 3); pts = range(1 << h)
inC = lambda C, u: all(((u >> i) & 1) == s for i, s in C)
m = cp_model.CpModel()
s = [m.NewBoolVar("") for _ in cls]
for j, C in enumerate(cls):
    if len(C) == 2 and all(v <= 4 and sg == 1 for v, sg in C): m.Add(s[j] == 1)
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
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = 2
st = sol.Solve(m)
print(f"structured h=6 target={target}: {sol.StatusName(st)}", flush=True)
if st in (cp_model.FEASIBLE, cp_model.OPTIMAL):
    M = [cls[j] for j in range(len(cls)) if sol.Value(s[j])]
    assert is_MU(h, M); print(sorted(M, key=len))
