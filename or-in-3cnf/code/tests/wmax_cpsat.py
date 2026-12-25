"""Exact W_3(h): maximum of sum_{C in M} (3-|C|) over minimally unsatisfiable
CNFs M on h variables with clauses of length <= 3 (no tautologies, no repeats).
A clause = subcube of codimension |C|; M is MU iff the subcubes cover {0,1}^h
and every subcube has a private point.  Solved with OR-tools CP-SAT.
Usage: python wmax_cpsat.py hmax [timelimit_per_h]"""
import itertools, sys
from ortools.sat.python import cp_model

def clauses(h, dmax=3):
    out = []
    for b in range(1, dmax+1):
        for S in itertools.combinations(range(h), b):
            for signs in itertools.product((0, 1), repeat=b):
                out.append(tuple(zip(S, signs)))  # subcube: y_i = sign_i (clause falsified there)
    return out

def solve(h, tl=600.0, forbid_hidden_triples=False):
    cls = clauses(h, 2 if forbid_hidden_triples else 3)
    pts = range(1 << h)
    inC = lambda C, u: all(((u >> i) & 1) == s for i, s in C)
    m = cp_model.CpModel()
    s = [m.NewBoolVar(f"s{j}") for j in range(len(cls))]
    cover = {u: [j for j, C in enumerate(cls) if inC(C, u)] for u in pts}
    for u in pts:
        m.AddBoolOr([s[j] for j in cover[u]])
    priv = {u: m.NewBoolVar(f"q{u}") for u in pts}
    for u in pts:
        m.Add(sum(s[j] for j in cover[u]) == 1).OnlyEnforceIf(priv[u])
    for j, C in enumerate(cls):
        P = [u for u in pts if inC(C, u)]
        ps = []
        for u in P:
            p = m.NewBoolVar("")
            m.AddImplication(p, priv[u]); m.AddImplication(p, s[j]); ps.append(p)
        m.AddBoolOr(ps).OnlyEnforceIf(s[j])
    # symmetry breaking (weak): variable 0 is used by some clause
    m.Maximize(sum((3 - len(C)) * s[j] for j, C in enumerate(cls)))
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl
    sol.parameters.num_workers = 4
    st = sol.Solve(m)
    M = [cls[j] for j in range(len(cls)) if sol.Value(s[j])]
    return sol.StatusName(st), int(sol.ObjectiveValue()), int(sol.BestObjectiveBound()), M

def is_MU(h, M):
    pts = range(1 << h)
    inC = lambda C, u: all(((u >> i) & 1) == s for i, s in C)
    if any(not any(inC(C, u) for C in M) for u in pts): return False
    for C in M:
        if not any(inC(C, u) and sum(inC(D, u) for D in M) == 1 for u in pts): return False
    return True

if __name__ == "__main__":
    hmax = int(sys.argv[1]); tl = float(sys.argv[2]) if len(sys.argv) > 2 else 600
    for h in range(1, hmax+1):
        for ft in (True, False):
            st, val, bd, M = solve(h, tl, ft)
            assert is_MU(h, M) and sum(3-len(C) for C in M) == val
            print(f"h={h} {'no hidden triples' if ft else 'all clauses     '}: W={val} bound={bd} status={st} |M|={len(M)} C(h,2)={h*(h-1)//2}", flush=True)
