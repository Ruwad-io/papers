"""Theorem 11.2 (reformulation), the two reductions on small cases.
(a) For a satisfiable CNF F with a model x0, the map C(x) = x0 + F(x)(x + x0) has range Mod(F),
    and output bit i is the CNF F & x_i if x0_i = 0, the DNF (not F) | x_i if x0_i = 1.
(b) For a Boolean circuit C (gates AND, OR, XOR, NOT over inputs and earlier gates), the
    Tseitin 3-CNF on (inputs, gates) is satisfiable, its models are the graph
    {(x, gates(x))}, and the projection on the output gates is range(C).
"""
import random
from itertools import product

rng = random.Random(11)
ok = True

def sat(clauses, val):
    return all(any((val[abs(l) - 1] == 1) == (l > 0) for l in c) for c in clauses)

cnt_a = 0
for trial in range(400):
    n = rng.randrange(2, 9)
    k = rng.randrange(1, 3 * n + 1)
    clauses = []
    for _ in range(k):
        vs = rng.sample(range(1, n + 1), min(3, n))
        clauses.append([v if rng.random() < 0.5 else -v for v in vs])
    assign = list(product((0, 1), repeat=n))
    models = [a for a in assign if sat(clauses, a)]
    if not models:
        continue
    x0 = rng.choice(models)
    rngset = set()
    for a in assign:
        F = 1 if sat(clauses, a) else 0
        c = tuple(x0[i] ^ (F & (a[i] ^ x0[i])) for i in range(n))
        rngset.add(c)
        # output bit i as CNF / DNF
        for i in range(n):
            expect = (F & a[i]) if x0[i] == 0 else ((1 - F) | a[i])
            if c[i] != expect:
                ok = False
    if rngset != set(models):
        ok = False
    cnt_a += 1
print(f"(a) {cnt_a} random satisfiable 3-CNFs (n <= 8): range of x0 + F(x)(x + x0) = Mod(F), "
      f"output bits are CNF/DNF as stated: {ok}")

# (b) Tseitin
def tseitin(m, gates):
    """gates: list of (op, a, b) with a, b indices into inputs+gates (b None for NOT).
    variables 1..m inputs, m+1.. gates. Returns clauses (width <= 3)."""
    cl = []
    for t, (op, a, b) in enumerate(gates):
        g = m + t + 1; A = a + 1; B = (b + 1) if b is not None else None
        if op == 'and':
            cl += [[-g, A], [-g, B], [g, -A, -B]]
        elif op == 'or':
            cl += [[g, -A], [g, -B], [-g, A, B]]
        elif op == 'xor':
            cl += [[-g, A, B], [-g, -A, -B], [g, -A, B], [g, A, -B]]
        elif op == 'not':
            cl += [[g, A], [-g, -A]]
    return cl

cnt_b = 0
for trial in range(200):
    m = rng.randrange(1, 6)
    sg = rng.randrange(1, 10)
    gates = []
    for t in range(sg):
        op = rng.choice(['and', 'or', 'xor', 'not'])
        a = rng.randrange(m + t); b = rng.randrange(m + t)
        gates.append((op, a, None if op == 'not' else b))
    Nout = rng.randrange(1, 4)
    outs = [rng.randrange(m + sg) for _ in range(Nout)]
    def run(x):
        val = list(x)
        for op, a, b in gates:
            if op == 'and': val.append(val[a] & val[b])
            elif op == 'or': val.append(val[a] | val[b])
            elif op == 'xor': val.append(val[a] ^ val[b])
            else: val.append(1 - val[a])
        return val
    rangeC = {tuple(run(x)[o] for o in outs) for x in product((0, 1), repeat=m)}
    graph = {tuple(run(x)) for x in product((0, 1), repeat=m)}
    cl = tseitin(m, gates)
    nv = m + sg
    models = {a for a in product((0, 1), repeat=nv) if sat(cl, a)}
    projm = {tuple(a[o] for o in outs) for a in models}
    if models != graph or projm != rangeC or max(len(c) for c in cl) > 3:
        ok = False
        print("FAIL", gates)
    cnt_b += 1
print(f"(b) {cnt_b} random circuits: Tseitin models = graph, projection = range(C), width <= 3: {ok}")
print("PASS" if ok else "FAIL")
import sys as _sys
_sys.exit(0 if ok else 1)
