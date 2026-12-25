"""CP-SAT version of w7_decide.py (same reductions and symmetry breaking), with the
redundant constraint of Lemma 4.1.  Usage: python w7_cpsat.py h target timelimit workers [deg] [nolp]"""
import itertools, sys
from ortools.sat.python import cp_model
h, target, tl, wk = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
cls = [tuple(zip(S, sg)) for b in (2, 3) for S in itertools.combinations(range(h), b)
       for sg in itertools.product((0, 1), repeat=b)]
inC = lambda C, u: all(((u >> i) & 1) == s for i, s in C)
pts = range(1 << h)
cover = {u: [j for j, C in enumerate(cls) if inC(C, u)] for u in pts}
m = cp_model.CpModel()
s = [m.NewBoolVar("") for _ in cls]
for u in pts: m.AddBoolOr([s[j] for j in cover[u]])
priv = {u: m.NewBoolVar("") for u in pts}
for u in pts: m.Add(sum(s[j] for j in cover[u]) == 1).OnlyEnforceIf(priv[u])
pv = {}
for j, C in enumerate(cls):
    ps = []
    for u in pts:
        if inC(C, u):
            p = m.NewBoolVar(""); pv[j, u] = p
            m.AddImplication(p, priv[u]); m.AddImplication(p, s[j]); ps.append(p)
    m.AddBoolOr(ps).OnlyEnforceIf(s[j])
from math import comb
c = {b: sum(comb(h, i) for i in range(b, h+1)) / comb(h, b) for b in (2, 3)}  # times 2^h
den = comb(h, 3)  # scale to integers
if "nolp" not in sys.argv: m.Add(sum(int(round(c[len(C)] * den * 1000)) * s[j] for j, C in enumerate(cls)) <= int((1 << h) * den * 1000) + 1000)
m.Add(sum(s[j] for j, C in enumerate(cls) if len(C) == 2) >= target)
j0 = cls.index(((0, 0), (1, 0))); m.Add(s[j0] == 1); m.Add(pv[j0, 0] == 1)
if "deg" in sys.argv:
    # stronger symmetry breaking: variable 0 has maximal binary degree, its positive
    # binary occurrences are at least its negative ones, variables 2..h-1 have
    # non-increasing binary degree (sound: see the referee report)
    bdeg = lambda v: sum(s[j] for j, C in enumerate(cls) if len(C) == 2 and any(i == v for i, _ in C))
    for v in range(1, h): m.Add(bdeg(0) >= bdeg(v))
    for v in range(2, h - 1): m.Add(bdeg(v) >= bdeg(v + 1))
    m.Add(sum(s[j] for j, C in enumerate(cls) if len(C) == 2 and (0, 0) in C) >=
          sum(s[j] for j, C in enumerate(cls) if len(C) == 2 and (0, 1) in C))
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = wk
st = sol.Solve(m)
print(f"h={h} target={target}: {sol.StatusName(st)} ({sol.WallTime():.0f} s)", flush=True)
if st in (cp_model.FEASIBLE, cp_model.OPTIMAL):
    print(sorted([cls[j] for j in range(len(cls)) if sol.Value(s[j])], key=len))
