"""Small library shared by the tests of paper J.

A *template* is a 3-CNF whose clauses are split into fixed clauses and optional clauses; an
optional clause is present iff its deletion bit is 0.  Every variable is either *free* or
defined by a *gate* (AND of two literals, XOR of two variables, or a constant 0 anchor).  Each
gate is written as strict 3-clauses (short clauses are padded with anchors forced to 0), so a
model of the clause set is determined by its free variables: this is checked locally by
`check_gate_determinacy`.  Hence the models of the template for a deletion pattern X are
exactly the assignments of the free variables whose propagation satisfies every clause.
"""
import itertools

class Template:
    def __init__(self):
        self.nv = 0
        self.names = []
        self.free = []          # list of free variable ids
        self.gates = []         # (out, kind, args) in topological order
        self.fixed = []         # list of clauses; clause = tuple of (var, sign) sign True = positive literal
        self.optional = {}      # key -> clause
        self.anchors = None
        self.gate_clauses = {}

    def var(self, name, free=False):
        v = self.nv
        self.nv += 1
        self.names.append(name)
        if free:
            self.free.append(v)
        return v

    def add_anchors(self):
        a = [self.var("anchor%d" % i) for i in range(3)]
        self.anchors = a
        # forbid the 7 nonzero assignments of (a0,a1,a2)
        for bits in itertools.product([0, 1], repeat=3):
            if bits == (0, 0, 0):
                continue
            # clause violated exactly by this assignment
            self.fixed.append(tuple((a[i], bits[i] == 0) for i in range(3)))
        for v in a:
            self.gates.append((v, "zero", ()))
        return a

    def pad(self, lits):
        """Pad a clause of width < 3 with anchors (forced to 0) to a strict 3-clause."""
        lits = list(lits)
        used = {v for v, _ in lits}
        for a in self.anchors:
            if len(lits) >= 3:
                break
            if a not in used:
                lits.append((a, True))
        assert len({v for v, _ in lits}) == 3
        return tuple(lits)

    def AND(self, l1, l2, name="and"):
        """u <-> l1 & l2 where l = (var, sign)."""
        u = self.var(name)
        (a, sa), (b, sb) = l1, l2
        self.fixed.append(self.pad([(u, False), (a, sa)]))
        self.fixed.append(self.pad([(u, False), (b, sb)]))
        self.fixed.append(((u, True), (a, not sa), (b, not sb)))
        self.gates.append((u, "and", (l1, l2)))
        self.gate_clauses[u] = self.fixed[-3:]
        return u

    def XOR(self, a, b, name="xor"):
        u = self.var(name)
        # u = a xor b : forbid the 4 inconsistent rows
        for va, vb in itertools.product([0, 1], repeat=2):
            vu = 1 - (va ^ vb)  # wrong value
            self.fixed.append(((u, vu == 0), (a, va == 0), (b, vb == 0)))
        self.gates.append((u, "xor", (a, b)))
        self.gate_clauses[u] = self.fixed[-4:]
        return u

    def unit(self, lit):
        self.fixed.append(self.pad([lit]))

    def clause(self, lits):
        self.fixed.append(self.pad(lits))

    def propagate(self, freeval):
        val = [None] * self.nv
        for v, x in zip(self.free, freeval):
            val[v] = x
        for (u, kind, args) in self.gates:
            if kind == "zero":
                val[u] = 0
            elif kind == "and":
                (a, sa), (b, sb) = args
                la = val[a] if sa else 1 - val[a]
                lb = val[b] if sb else 1 - val[b]
                val[u] = la & lb
            elif kind == "xor":
                a, b = args
                val[u] = val[a] ^ val[b]
            elif kind == "copy":
                val[u] = val[args[0]]
        return val

def sat_clause(cl, val):
    return any((val[v] == 1) == s for v, s in cl)

def check_gate_determinacy(T):
    """For every gate, the clauses that mention its output and only gate-local variables
    determine the output from the inputs (checked over all local assignments)."""
    for (u, kind, args) in T.gates:
        if kind == "zero":
            continue
        if kind == "and":
            ins = [args[0][0], args[1][0]]
        else:
            ins = list(args)
        local = set(ins) | {u} | set(T.anchors)
        cls = T.gate_clauses[u]
        assert all(v in local for c in cls for v, _ in c)
        for ivals in itertools.product([0, 1], repeat=len(ins)):
            good = []
            for uv in (0, 1):
                val = {a: 0 for a in T.anchors}
                val.update(dict(zip(ins, ivals)))
                val[u] = uv
                if all(any((val[v] == 1) == s for v, s in c) for c in cls):
                    good.append(uv)
            if len(good) != 1:
                return False
    return True

def check_anchor_block(T):
    sols = []
    a = T.anchors
    cls = [c for c in T.fixed if all(v in a for v, _ in c)]
    for bits in itertools.product([0, 1], repeat=3):
        val = dict(zip(a, bits))
        if all(any((val[v] == 1) == s for v, s in c) for c in cls):
            sols.append(bits)
    return sols == [(0, 0, 0)]

def count_models(T, deleted):
    """deleted: set of optional keys whose clause is deleted.  Returns list of free
    assignments that are models."""
    present = [c for k, c in T.optional.items() if k not in deleted]
    out = []
    for fv in itertools.product([0, 1], repeat=len(T.free)):
        val = T.propagate(fv)
        if all(sat_clause(c, val) for c in T.fixed) and all(sat_clause(c, val) for c in present):
            out.append(fv)
    return out

def all_clauses_strict(T):
    allc = list(T.fixed) + list(T.optional.values())
    return all(len(c) == 3 and len({v for v, _ in c}) == 3 for c in allc)

def occurrences(T):
    occ = [0] * T.nv
    for c in list(T.fixed) + list(T.optional.values()):
        for v, _ in c:
            occ[v] += 1
    return occ
