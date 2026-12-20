#!/usr/bin/env python3
"""Two groups of checks.

(A) Simulation of DNNFs (Proposition 2.6 of the paper).  Random DNNFs (DAGs with literal
    and constant leaves, OR nodes, decomposable AND nodes, fan-in 2) are translated into
    (union, xor-sum)-circuits:
        x_i -> {e_i},  not x_i -> {0},  1 -> {0},  0 -> empty,
        AND -> sum,
        OR(u, w) -> (T_u + Cube(vars(w) \\ vars(u)))  union  (T_w + Cube(vars(u) \\ vars(w))),
        output  -> T_root + Cube([n] \\ vars(root)).
    We check that the produced set is the set of satisfying assignments and that the
    circuit has at most 5s + 2 nodes for a DNNF with s nodes.

(B) Demands used in the lower bound (Section 4.3).  For small graphs and both gadgets:
      * extension: for every induced matching F and every choice of test words p_e in P,
        the word equal to p_e on the block of e (e in F) and 0 elsewhere is a model;
      * forcing: a model agreeing with the forcing prescription of p on a block equals p
        on that block (checked on the local language);
      * for the six-site gadget the forcing prescriptions only set bits to 1 and use at
        most 3 bits; for the edge gadget they use at most 2 bits;
      * counting: one chosen edge excludes at most 2*Delta^2 edges from later choices.

Standard library only.
"""
import itertools
import random
import sys

FAILS = 0


def report(name, ok, detail=""):
    global FAILS
    print(("PASS" if ok else "FAIL"), name, detail)
    if not ok:
        FAILS += 1


def xsum(A, B):
    return {a ^ b for a in A for b in B}


def cube(varset):
    S = {0}
    for i in varset:
        S |= {s ^ (1 << i) for s in S}
    return S


# ------------------------------------------------------------------ (A) DNNF simulation
def random_dnnf(n, rng):
    """returns list of nodes (kind, payload, vars) in topological order"""
    nodes = []
    for i in range(n):
        nodes.append(("lit", (i, True), frozenset([i])))
        nodes.append(("lit", (i, False), frozenset([i])))
    nodes.append(("const", True, frozenset()))
    nodes.append(("const", False, frozenset()))
    for _ in range(rng.randrange(3, 14)):
        for _attempt in range(20):
            i, j = rng.randrange(len(nodes)), rng.randrange(len(nodes))
            if rng.random() < 0.5:
                if nodes[i][2] & nodes[j][2]:
                    continue                      # AND must be decomposable
                nodes.append(("and", (i, j), nodes[i][2] | nodes[j][2]))
            else:
                nodes.append(("or", (i, j), nodes[i][2] | nodes[j][2]))
            break
    return nodes


def dnnf_sat(nodes, n):
    """truth table of the last node, as the set of assignments of all n variables"""
    def value(idx, x):
        kind, payload, _ = nodes[idx]
        if kind == "lit":
            i, pos = payload
            return bool((x >> i) & 1) == pos
        if kind == "const":
            return payload
        a, b = payload
        if kind == "and":
            return value(a, x) and value(b, x)
        return value(a, x) or value(b, x)
    return {x for x in range(1 << n) if value(len(nodes) - 1, x)}


def simulate(nodes, n):
    """returns (set produced by the translated circuit, number of circuit nodes created
    for the sub-DAG of the root, number of DNNF nodes in that sub-DAG)"""
    T = {}
    count = [0]
    used = set()

    def rec(idx):
        if idx in T:
            return T[idx]
        used.add(idx)
        kind, payload, vs = nodes[idx]
        if kind == "lit":
            i, pos = payload
            out = {1 << i} if pos else {0}
            count[0] += 1
        elif kind == "const":
            out = {0} if payload else set()
            count[0] += 1
        else:
            a, b = payload
            A, B = rec(a), rec(b)
            if kind == "and":
                out = xsum(A, B)
                count[0] += 1
            else:
                out = xsum(A, cube(vs - nodes[a][2])) | xsum(B, cube(vs - nodes[b][2]))
                count[0] += 5                     # two cube leaves, two sums, one union
        T[idx] = out
        return out

    root = len(nodes) - 1
    out = xsum(rec(root), cube(set(range(n)) - nodes[root][2]))
    count[0] += 2
    return out, count[0], len(used)


def test_dnnf(rng):
    bad = cnt = 0
    for _ in range(1500):
        n = rng.randrange(1, 6)
        nodes = random_dnnf(n, rng)
        sat = dnnf_sat(nodes, n)
        prod, size, s = simulate(nodes, n)
        cnt += 1
        bad += (sat != prod) or size > 5 * s + 2
    report("DNNF -> (union, sum)-circuit: same models, size <= 5s+2", bad == 0,
           f"({cnt} random DNNFs)")
    # a linear code is a single affine leaf, or 3d+2 nodes with singleton leaves
    rng2 = random.Random(1)
    bad = 0
    for _ in range(100):
        n = rng2.randrange(1, 8)
        a = rng2.randrange(1 << n)
        basis = [rng2.randrange(1 << n) for _ in range(rng2.randrange(0, n + 1))]
        L = {a}
        for b in basis:
            L |= {x ^ b for x in L}
        acc = {a}
        for b in basis:
            acc = xsum(acc, {0} | {b})
        bad += acc != L
    report("affine space = {a} + ({0} u {b_1}) + ... + ({0} u {b_d})", bad == 0)


# ------------------------------------------------------------------ (B) demands
def test_demands():
    graphs = {
        "C6": (6, [(i, (i + 1) % 6) for i in range(6)]),
        "Q3": (8, [(a, a ^ (1 << j)) for a in range(8) for j in range(3) if a < a ^ (1 << j)]),
        "K4": (4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        "Petersen": (10, [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
                     + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]),
    }
    C, D, X = 0b000111, 0b111000, 0b001001
    R6 = {z for z in range(64) if bin(z).count("1") <= 2} | {C, D}
    gadgets = {
        "edge": (0, {0, 1, 2}, [0b01, 0b10, 0b00],
                 # forcing prescriptions: (mask, value)
                 {0b01: (0b01, 0b01), 0b10: (0b10, 0b10), 0b00: (0b11, 0b00)}),
        "six": (4, R6, [C, D, X], {C: (C, C), D: (D, D), X: (X, X)}),
    }
    for gname, (c, R, P, force) in gadgets.items():
        ok = all({z for z in R if z & mask == val} == {p} for p, (mask, val) in force.items())
        ok &= all(bin(mask).count("1") <= (2 if gname == "edge" else 3)
                  for mask, _ in force.values())
        if gname == "six":
            ok &= all(mask == val for mask, val in force.values())    # ones only
        report(f"forcing prescriptions [{gname}]", ok)
    for name, (N, edges) in graphs.items():
        adj = {v: set() for v in range(N)}
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        Delta = max(len(a) for a in adj.values())
        # an edge f is excluded by a chosen edge e if some endpoint of f is equal or
        # adjacent to an endpoint of e
        worst = 0
        for (u, v) in edges:
            closed = {u, v} | adj[u] | adj[v]
            worst = max(worst, sum(1 for (p, q) in edges if p in closed or q in closed))
        report(f"{name}: one choice excludes at most 2*Delta^2 edges", worst <= 2 * Delta ** 2,
               f"(worst {worst}, bound {2 * Delta ** 2})")

        def induced(Fset):
            vs = [x for e in Fset for x in edges[e]]
            if len(set(vs)) < len(vs):
                return False
            for a, b in itertools.combinations(Fset, 2):
                for x in edges[a]:
                    for y in edges[b]:
                        if y in adj[x]:
                            return False
            return True

        for gname, (c, R, P, force) in gadgets.items():
            blocks, nxt = [], N
            for (u, v) in edges:
                blocks.append([u, v] + list(range(nxt, nxt + c)))
                nxt += c

            def is_model(x):
                for blk in blocks:
                    loc = sum(((x >> pos) & 1) << j for j, pos in enumerate(blk))
                    if loc not in R:
                        return False
                return True

            bad = cnt = 0
            for r in range(1, 4):
                for Fset in itertools.combinations(range(len(edges)), r):
                    if not induced(Fset):
                        continue
                    for words in itertools.product(P, repeat=r):
                        x = 0
                        for e, p in zip(Fset, words):
                            for j, pos in enumerate(blocks[e]):
                                x |= ((p >> j) & 1) << pos
                        cnt += 1
                        ok = is_model(x)
                        for e, p in zip(Fset, words):
                            loc = sum(((x >> pos) & 1) << j for j, pos in enumerate(blocks[e]))
                            ok &= loc == p
                        bad += not ok
            report(f"{name} [{gname}]: test words on induced matchings extend by zeros",
                   bad == 0, f"({cnt} demands with up to 3 edges)")


if __name__ == "__main__":
    rng = random.Random(1411)
    test_dnnf(rng)
    test_demands()
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)
