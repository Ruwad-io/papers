"""Is there a CNF G(x,y) with clauses of length <= 3, n inputs, h auxiliary
variables, whose projection  exists y G(x,y)  equals a given f?  (SAT, CaDiCaL)
Usage: python synth_projection.py FUNC n h   with FUNC in {or, par, th2, th3}"""
import itertools, sys
from pysat.formula import IDPool
from pysat.solvers import Solver

FUNCS = {"or": lambda x: any(x), "par": lambda x: sum(x) % 2 == 0,
         "th2": lambda x: sum(x) >= 2, "th3": lambda x: sum(x) >= 3}

def synth(f, n, h):
    V = n + h; pool = IDPool(); S = Solver(name="cadical153")
    sel = {}
    for b in range(1, 4):
        for vs in itertools.combinations(range(V), b):
            for sg in itertools.product((0, 1), repeat=b):
                sel[tuple(zip(vs, sg))] = pool.id(("s", vs, sg))
    def falsified(a):          # selectors of the clauses falsified by assignment a
        out = []
        for b in range(1, 4):
            for vs in itertools.combinations(range(V), b):
                out.append(sel[tuple((v, 1 - a[v]) for v in vs)])
        return out
    for x in itertools.product((0, 1), repeat=n):
        val = f(x)
        if val:
            w = [pool.id(("w", x, j)) for j in range(h)]
        for y in itertools.product((0, 1), repeat=h):
            F = falsified(list(x) + list(y))
            if not val:
                S.add_clause(F)
            else:
                neq = [(-w[j] if y[j] else w[j]) for j in range(h)]
                for s in F:
                    S.add_clause(neq + [-s])
    ok = S.solve()
    res = None
    if ok:
        m = set(l for l in S.get_model() if l > 0)
        res = [C for C, s in sel.items() if s in m]
    S.delete(); return ok, res

if __name__ == "__main__":
    name, n, h = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    ok, res = synth(FUNCS[name], n, h)
    print(f"{name} n={n} h={h}: {'REPRESENTABLE' if ok else 'NOT representable'}"
          + (f" ({len(res)} clauses selected)" if ok else ""), flush=True)
