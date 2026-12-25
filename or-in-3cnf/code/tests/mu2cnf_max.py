"""Largest MU formula all of whose clauses have length exactly 2, on h variables.

MU <=> the falsified subcubes cover {0,1}^h and every clause has a private point
(Lemma lem:mu(i)).  CP-SAT model: s_c selects a clause; pi_{c,p} says p is private
for c.  Usage: python mu2cnf_max.py  (prints max for h=2..6 and decides h=8, >=17 and >=29).
"""
import itertools, sys, time
from fractions import Fraction
from math import comb
from ortools.sat.python import cp_model


def clauses2(h):
    out = []
    for i, j in itertools.combinations(range(h), 2):
        for si in (0, 1):
            for sj in (0, 1):
                # clause falsified when y_i = si and y_j = sj
                out.append(((i, si), (j, sj)))
    return out


def falsified(c, p):
    return all(((p >> i) & 1) == s for i, s in c)


def model(h, lb=None, maximize=True, sym=True):
    cl = clauses2(h)
    pts = range(2 ** h)
    m = cp_model.CpModel()
    s = [m.NewBoolVar(f"s{k}") for k in range(len(cl))]
    fal = {p: [k for k, c in enumerate(cl) if falsified(c, p)] for p in pts}
    for p in pts:
        m.AddBoolOr([s[k] for k in fal[p]])
    for k, c in enumerate(cl):
        pis = []
        for p in pts:
            if not falsified(c, p):
                continue
            v = m.NewBoolVar("")
            m.AddImplication(v, s[k])
            for d in fal[p]:
                if d != k:
                    m.AddImplication(v, s[d].Not())
            pis.append(v)
        m.AddBoolOr(pis).OnlyEnforceIf(s[k])
    if sym:
        # some clause exists; permuting variables and flipping signs we may assume
        # the clause falsified at y0=0,y1=0 (i.e. y0 v y1) is selected.
        k0 = cl.index(((0, 0), (1, 0)))
        m.Add(s[k0] == 1)
    if lb is not None:
        m.Add(sum(s) >= lb)
    if maximize:
        m.Maximize(sum(s))
    return m, s, cl


def solve(h, lb=None, maximize=True, tl=3600):
    m, s, cl = model(h, lb, maximize)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = tl
    solver.parameters.num_workers = 8
    t = time.time()
    st = solver.Solve(m)
    sel = [cl[k] for k in range(len(cl)) if solver.Value(s[k])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return solver.StatusName(st), sel, time.time() - t


def check_mu(h, sel):
    pts = range(2 ** h)
    cover = all(any(falsified(c, p) for c in sel) for p in pts)
    priv = all(any(falsified(c, p) and not any(falsified(d, p) for d in sel if d != c) for p in pts) for c in sel)
    return cover and priv


if __name__ == "__main__":
    # exact rational check of the Bollobas step at h = 8
    h = 8
    c2 = Fraction(2 ** h - 1 - h, 2 ** h) / comb(h, 2)
    c3 = Fraction(2 ** h - 1 - h - comb(h, 2), 2 ** h) / comb(h, 3)
    print("c_8(2) =", c2, " c_8(3) =", c3)
    print("29*c2 <= 1:", 29 * c2 <= 1, " 30*c2 <= 1:", 30 * c2 <= 1)
    print("29*c2 + c3 <= 1:", 29 * c2 + c3 <= 1, " (so b2=29 forces b3=0)")
    print("1/c2 =", float(1 / c2))
    sys.stdout.flush()
    for h in range(2, 7):
        st, sel, t = solve(h)
        print(f"h={h}: max #clauses of MU pure 2-CNF = {len(sel)} ({st}, {t:.1f}s), recheck MU: {check_mu(h, sel)}")
        sys.stdout.flush()
    for lb in (29, 17):
        st, sel, t = solve(8, lb=lb, maximize=False)
        print(f"h=8, >= {lb} clauses: {st} ({t:.1f}s)")
        sys.stdout.flush()
