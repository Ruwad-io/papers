#!/usr/bin/env python3
"""Test of the reduction 3-SAT -> PG-3-SAT (Section 4, Proposition 4.2 of the paper).

For a 3-CNF psi (three distinct variables per clause, every variable in at
least three clauses) and a tri-coloured sum-free set {(a_i,b_i,c_i)} in F_2^d
with at least as many triples as clauses, the reduction writes one clause on
EVERY line of PG(k-1,2), k = d+6.  The test checks, for small sources:

  R1  the family used is tri-coloured sum-free (a_i+b_j+c_l=0 iff i=j=l);
  R2  the special lines (source lines, lines of W, circle/chord lines,
      copy lines) are pairwise distinct, and every line gets exactly one clause
      (number of clauses = n(n-1)/6);
  R3  for every assignment of psi, its canonical extension (non-signals 0,
      copies equal) satisfies the instance iff the assignment satisfies psi;
  R4  the number of models of the geometric instance, computed by an
      independent DPLL model counter that knows nothing about the
      construction, equals the number of models of psi (parsimony);
      in particular unsatisfiable sources give unsatisfiable instances.

All cases have k=10 (1023 points, 174251 lines).  An unsatisfiable source
needs at least 8 clauses, hence 8 tri-coloured triples, hence (as far as a
local search could tell) d >= 6 and 4095 points, which is too large for a
pure-Python model counter; unsatisfiability transfer is therefore tested only
through the equality of model counts in R4 (non-models of psi have no
extension), not on an unsatisfiable psi.
Standalone: python3 test_geometry_reduction.py   (a few seconds)
"""
import itertools, random, sys

sys.setrecursionlimit(100000)

GADGET_PATTERN = [2, 4, 5, 4, 5, 1, 3, 5, 4, 2, 4, 6, 4, 7, 1, 7, 6, 7, 2, 7,
                  1, 2, 5, 5, 2, 3, 6, 1, 3, 3, 4, 2, 4, 4, 4]

def gadget_clauses():
    """clauses of Gamma on the points 1..15 of W: list of ((x,y,z),(sx,sy,sz)),
    sign 1 = positive literal, 0 = negative literal."""
    L = [(x, y, x ^ y) for x in range(1, 16) for y in range(x + 1, 16) if (x ^ y) > y]
    out = []
    for (x, y, z), p in zip(L, GADGET_PATTERN):
        out.append(((x, y, z), (1 - (p & 1), 1 - ((p >> 1) & 1), 1 - ((p >> 2) & 1))))
    return out

def is_tricoloured(T):
    m = len(T)
    for i in range(m):
        for j in range(m):
            for l in range(m):
                zero = (T[i][0] ^ T[j][1] ^ T[l][2]) == 0
                if zero != (i == j == l):
                    return False
    return True

def build(psi, T, d):
    """psi: list of clauses, clause = 3 literals (var, sign), sign 1 = positive.
    Returns (k, clauses) with clauses a dict  line(sorted triple) -> signs."""
    k = d + 6
    M = len(psi)
    assert len(T) >= M and is_tricoloured(T[:M])
    occ = {}
    for cl in psi:
        assert len({v for v, _ in cl}) == 3
        for v, _ in cl:
            occ[v] = occ.get(v, 0) + 1
    assert all(c >= 3 for c in occ.values()), "every variable needs >= 3 occurrences"
    def pt(label, field, w):
        return (label << (d + 4)) | (field << 4) | w
    signal_var = {}      # signal point -> source variable
    clauses = {}
    kinds = {"source": 0, "gadget": 0, "circle": 0, "chord": 0, "copy": 0, "filler": 0}
    def put(points, signs, kind):
        order = sorted(range(3), key=lambda t: points[t])
        key = tuple(points[t] for t in order)
        assert key[0] ^ key[1] ^ key[2] == 0 and key[0] != key[1]
        assert key not in clauses, "line used twice: %s" % (key,)
        clauses[key] = tuple(signs[t] for t in order)
        kinds[kind] += 1
    occurrences = {}
    # (1) source clauses on the lines A_i B_i C_i
    for i, cl in enumerate(psi):
        a, b, c = T[i]
        P = (pt(1, a, 0), pt(2, b, 0), pt(3, c, 0))
        put(P, tuple(s for _, s in cl), "source")
        for p, (v, _) in zip(P, cl):
            signal_var[p] = v
            occurrences.setdefault(v, []).append(p)
    # (2) gadget on W = points 1..15
    for (x, y, z), s in gadget_clauses():
        put((x, y, z), s, "gadget")
    # (3) circles and chords in the other cosets of W
    for c in range(1, 2 ** (d + 2)):
        coset = [(c << 4) | w for w in range(16)]
        u = [p for p in coset if p not in signal_var]
        r = len(u)
        assert r >= 15
        for t in range(r):
            a, b = u[t], u[(t + 1) % r]
            put((a, b, a ^ b), (0, 1, 1), "circle")          # not a  or  b  or  (a+b)
        put((u[0], u[2], u[0] ^ u[2]), (0, 0, 1), "chord")    # not u0 or not u2 or (u0+u2)
    # (4) copies of each source variable on a circle
    for v, pts in occurrences.items():
        r = len(pts)
        for t in range(r):
            a, b = pts[t], pts[(t + 1) % r]
            assert (a ^ b) not in signal_var and (a ^ b) >= 16
            put((a, b, a ^ b), (0, 1, 1), "copy")
    # (5) every other line: all negative
    n = 2 ** k - 1
    for x in range(1, n + 1):
        for y in range(x + 1, n + 1):
            z = x ^ y
            if z > y and (x, y, z) not in clauses:
                clauses[(x, y, z)] = (0, 0, 0)
                kinds["filler"] += 1
    return k, clauses, signal_var, kinds

def source_models(psi):
    vs = sorted({v for cl in psi for v, _ in cl})
    out = []
    for w in itertools.product((0, 1), repeat=len(vs)):
        val = dict(zip(vs, w))
        if all(any(val[v] == s for v, s in cl) for cl in psi):
            out.append(val)
    return vs, out

def count_models_dpll(n, clauses, order):
    """Plain DPLL model counter with unit propagation.  Independent of the
    construction: it only sees the clause list and a variable order."""
    cl_pts = list(clauses.keys())
    cl_sg = [clauses[c] for c in cl_pts]
    occ = [[] for _ in range(n + 1)]
    for ci, pts in enumerate(cl_pts):
        for t in range(3):
            occ[pts[t]].append((ci, cl_sg[ci][t]))
    val = [-1] * (n + 1)
    ntrue = [0] * len(cl_pts)
    nfalse = [0] * len(cl_pts)
    trail = []
    def assign(v, b):
        """assign and propagate; returns False on conflict.  Everything is on the trail."""
        queue = [(v, b)]
        while queue:
            v, b = queue.pop()
            if val[v] != -1:
                if val[v] != b:
                    return False
                continue
            val[v] = b
            trail.append(v)
            conflict = False
            for ci, s in occ[v]:          # always finish the loop: undo() reverts all of it
                if s == b:
                    ntrue[ci] += 1
                else:
                    nfalse[ci] += 1
                    if ntrue[ci] == 0:
                        if nfalse[ci] == 3:
                            conflict = True
                        elif nfalse[ci] == 2:
                            pts = cl_pts[ci]; sg = cl_sg[ci]
                            for t in range(3):
                                if val[pts[t]] == -1:
                                    queue.append((pts[t], sg[t]))
            if conflict:
                return False
        return True
    def undo(mark):
        while len(trail) > mark:
            v = trail.pop()
            b = val[v]
            for ci, s in occ[v]:
                if s == b:
                    ntrue[ci] -= 1
                else:
                    nfalse[ci] -= 1
            val[v] = -1
    nodes = [0]
    def rec(pos):
        while pos < len(order) and val[order[pos]] != -1:
            pos += 1
        if pos == len(order):
            return 1
        v = order[pos]
        total = 0
        for b in (0, 1):
            nodes[0] += 1
            mark = len(trail)
            if assign(v, b):
                total += rec(pos + 1)
            undo(mark)
        return total
    return rec(0), nodes[0]

def run_case(name, psi, d, T):
    ok = True
    r1 = is_tricoloured(T[:len(psi)])
    print(("PASS" if r1 else "FAIL"), "R1 [%s] tri-coloured sum-free family of size %d in F_2^%d" % (name, len(psi), d))
    ok &= r1
    k, clauses, signal_var, kinds = build(psi, T, d)   # asserts inside = R2 distinctness
    n = 2 ** k - 1
    r2 = len(clauses) == n * (n - 1) // 6
    print(("PASS" if r2 else "FAIL"), "R2 [%s] k=%d, n=%d points, %d lines each with one clause; kinds=%s"
          % (name, k, n, len(clauses), kinds))
    ok &= r2
    # R3
    vs, models = source_models(psi)
    bad = 0
    for w in itertools.product((0, 1), repeat=len(vs)):
        sval = dict(zip(vs, w))
        x = [0] * (n + 1)
        for p, v in signal_var.items():
            x[p] = sval[v]
        sat = all(any(x[p] == s for p, s in zip(pts, sg)) for pts, sg in clauses.items())
        if sat != (sval in models):
            bad += 1
    r3 = bad == 0
    print(("PASS" if r3 else "FAIL"), "R3 [%s] canonical extensions: %d source assignments checked, %d mismatches"
          % (name, 2 ** len(vs), bad))
    ok &= r3
    # R4: independent model count; order = increasing point index except signals last
    order = [p for p in range(1, n + 1) if p not in signal_var] + sorted(signal_var)
    cnt, nodes = count_models_dpll(n, clauses, order)
    r4 = cnt == len(models)
    print(("PASS" if r4 else "FAIL"), "R4 [%s] DPLL model count %d (search nodes %d) vs %d source models"
          % (name, cnt, nodes, len(models)))
    ok &= r4
    return ok

def main():
    ok = True
    X, Y, Z = 0, 1, 2
    def cl(sx, sy, sz, vs=(X, Y, Z)):
        return ((vs[0], sx), (vs[1], sy), (vs[2], sz))
    # elementary family in F_2^4:  a_i=(i,0), b_i=(0,i), c_i=(i,i), i in F_2^2
    T4 = [((i << 2), i, (i << 2) | i) for i in range(4)]
    ok &= run_case("one clause, three copies (7 models)", [cl(1, 1, 1)] * 3, 4, T4)
    ok &= run_case("four sign patterns (4 models)", [cl(1, 1, 1), cl(0, 1, 1), cl(1, 0, 0), cl(0, 0, 1)], 4, T4)
    ok &= run_case("four variables (mixed)",
                   [cl(1, 0, 1, (0, 1, 2)), cl(0, 1, 1, (1, 2, 3)), cl(1, 1, 0, (0, 2, 3)), cl(0, 0, 0, (0, 1, 3))],
                   4, T4)
    # a non-product family of six triples in F_2^4 (found by local search; R1 re-verifies it)
    T6 = [(0, 12, 12), (14, 1, 15), (2, 11, 9), (10, 10, 0), (15, 8, 7), (9, 4, 13)]
    six = [cl(1, 1, 1), cl(0, 1, 1), cl(1, 0, 1), cl(1, 1, 0), cl(0, 0, 1), cl(0, 1, 0)]
    ok &= run_case("six sign patterns (2 models)", six, 4, T6)
    print("ALL PASS" if ok else "SOME FAIL")

if __name__ == "__main__":
    main()
