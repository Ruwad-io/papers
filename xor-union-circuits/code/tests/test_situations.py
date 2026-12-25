#!/usr/bin/env python3
"""Randomized brute-force checks of the 'three situations' lemma (Lemma 4.2 of the paper)
on small gadget formulas.

A gadget formula is given by a graph G, a block of coordinates B_e per edge (the two
endpoint coordinates plus c private coordinates), a local language R and a test set P.
M = { x : x restricted to B_e lies in R for every edge e }.

For random pairs of nonempty sets A, B with A+B <= M we check
  (i)   on every complete edge exactly one factor is constant on the block and the
        other varies on the whole block;
  (ii)  U_A and U_B (vertices on complete edges of each type) are disjoint;
  (iii) every edge leaving U_A or U_B is incomplete;
  (iv)  v(A) <= (1 + c*Delta/2)|U_A| + b0*b  and the same for B   (b = #incomplete edges);
  (v)   h_G * min(|U_A|,|U_B|) <= b, hence
        min(v(A), v(B)) <= (b0 + (1 + c*Delta/2)/h_G) * b            (situation 1);
  (vi)  b >= (N - #vertex coordinates in V(A+B)) / 2                 (situation 2);
  (vii) if A is affine: on a complete edge B is not constant, and
        b >= (N - #vertex coordinates in V(B)) / 2                   (situation 3).

Words are Python ints, sets of words are Python sets.  Standard library only.
"""
import itertools
import random
import sys
from fractions import Fraction

FAILS = 0


def report(name, ok, detail=""):
    global FAILS
    print(("PASS" if ok else "FAIL"), name, detail)
    if not ok:
        FAILS += 1


def xsum(A, B):
    return {a ^ b for a in A for b in B}


def varying_mask(A):
    it = iter(A)
    a0 = next(it)
    m = 0
    for a in it:
        m |= a ^ a0
    return m


class Formula:
    """Gadget formula over a graph."""

    def __init__(self, N, edges, gadget):
        self.N, self.edges, self.gadget = N, edges, gadget
        if gadget == "edge":
            self.c, self.b0 = 0, 2
            R = {0b00, 0b01, 0b10}
            P = set(R)
        else:
            self.c, self.b0 = 4, 6
            C, D, X = 0b000111, 0b111000, 0b001001
            R = {z for z in range(64) if bin(z).count("1") <= 2} | {C, D}
            P = {C, D, X}
        self.R, self.P = R, P
        self.n = N + self.c * len(edges)
        self.blocks = []
        nxt = N
        for (u, v) in edges:
            priv = list(range(nxt, nxt + self.c))
            nxt += self.c
            self.blocks.append([u, v] + priv)
        self.bmask = [sum(1 << i for i in blk) for blk in self.blocks]
        self.vmask = (1 << N) - 1
        self.M = {x for x in range(1 << self.n)
                  if all(self.local(x, e) in R for e in range(len(edges)))}
        deg = [0] * N
        for (u, v) in edges:
            deg[u] += 1
            deg[v] += 1
        self.Delta = max(deg)
        self.h = min(Fraction(sum(1 for (u, v) in edges if ((U >> u) & 1) != ((U >> v) & 1)),
                              min(bin(U).count("1"), N - bin(U).count("1")))
                     for U in range(1, (1 << N) - 1))

    def local(self, x, e):
        return sum(((x >> pos) & 1) << j for j, pos in enumerate(self.blocks[e]))

    def proj(self, A, e):
        return {self.local(a, e) for a in A}

    def complete(self, T, e):
        return self.P <= self.proj(T, e)


def check_pair(F, A, B, stats):
    S = xsum(A, B)
    assert S <= F.M
    N, E = F.N, F.edges
    mA, mB = varying_mask(A), varying_mask(B)
    vA, vB = bin(mA).count("1"), bin(mB).count("1")
    UA, UB = set(), set()
    b = 0
    ok = True
    for e, (u, v) in enumerate(E):
        if not F.complete(S, e):
            b += 1
            continue
        stats["complete"] += 1
        a_const = (mA & F.bmask[e]) == 0
        b_const = (mB & F.bmask[e]) == 0
        a_full = (mA & F.bmask[e]) == F.bmask[e]
        b_full = (mB & F.bmask[e]) == F.bmask[e]
        if a_const and b_full and not b_const:
            UB |= {u, v}
        elif b_const and a_full and not a_const:
            UA |= {u, v}
        else:
            ok = False                                             # (i)
    ok &= not (UA & UB)                                            # (ii)
    for e, (u, v) in enumerate(E):
        for U in (UA, UB):
            if (u in U) != (v in U) and F.complete(S, e):
                ok = False                                         # (iii)
    k = Fraction(F.c * F.Delta, 2) + 1
    ok &= vA <= k * len(UA) + F.b0 * b                             # (iv)
    ok &= vB <= k * len(UB) + F.b0 * b
    ok &= F.h * min(len(UA), len(UB)) <= b                         # (v)
    ok &= min(vA, vB) <= (F.b0 + k / F.h) * b
    vS = bin((mA | mB) & F.vmask).count("1")
    ok &= 2 * b >= N - vS                                          # (vi)
    return ok


def is_affine(A):
    A = set(A)
    a0 = next(iter(A))
    L = {a ^ a0 for a in A}
    return all((x ^ y) in L for x in L for y in L)


def check_affine_pair(F, A, B, stats):
    """A affine, A+B <= M  (situation 3)."""
    assert is_affine(A)
    S = xsum(A, B)
    assert S <= F.M
    mB = varying_mask(B)
    b = 0
    ok = True
    for e in range(len(F.edges)):
        if not F.complete(S, e):
            b += 1
            continue
        stats["complete_aff"] += 1
        ok &= (mB & F.bmask[e]) == F.bmask[e]                      # B varies on the block
    ok &= 2 * b >= F.N - bin(mB & F.vmask).count("1")              # (vii)
    return ok


def random_pair(F, rng, steps):
    Ml = F.Mlist
    m0 = rng.choice(Ml)
    a0 = rng.randrange(1 << F.n)
    A, B = {a0}, {a0 ^ m0}
    for _ in range(steps):
        if rng.random() < 0.5:
            z = rng.choice(Ml) ^ rng.choice(sorted(B))
            if all((z ^ y) in F.M for y in B):
                A.add(z)
        else:
            z = rng.choice(Ml) ^ rng.choice(sorted(A))
            if all((x ^ z) in F.M for x in A):
                B.add(z)
    return A, B


def maximal_pair(F, rng):
    """Start from a random B, take A = all a with a+B <= M, then B = all b with A+b <= M."""
    Ml = F.Mlist
    B = {rng.choice(Ml) for _ in range(rng.randrange(1, 4))}
    A = {a for a in range(1 << F.n) if all((a ^ y) in F.M for y in B)}
    if not A:
        return None
    if len(A) > 64:
        A = set(rng.sample(sorted(A), 64))
    B = {z for z in range(1 << F.n) if all((x ^ z) in F.M for x in A)}
    if len(B) > 64:
        B = set(rng.sample(sorted(B), 64))
    return A, B


def separator_pair(F, rng):
    """(edge gadget only) remove a random vertex set X; A = independent sets inside one
    union of components of G-X, B = independent sets inside the rest."""
    N = F.N
    X = {v for v in range(N) if rng.random() < 0.3}
    comp = {}
    for v in range(N):
        if v in X or v in comp:
            continue
        stack, comp[v] = [v], v
        while stack:
            w = stack.pop()
            for (p, q) in F.edges:
                for (s, t) in ((p, q), (q, p)):
                    if s == w and t not in X and t not in comp:
                        comp[t] = v
                        stack.append(t)
    roots = sorted(set(comp.values()))
    side = {r: rng.random() < 0.5 for r in roots}
    U1 = sum(1 << v for v in comp if side[comp[v]])
    U2 = sum(1 << v for v in comp if not side[comp[v]])
    A = {x for x in F.M if x & ~U1 == 0}
    B = {x for x in F.M if x & ~U2 == 0}
    return A, B


def random_affine_pair(F, rng):
    Ml = F.Mlist
    m0 = rng.choice(Ml)
    b0 = rng.randrange(1 << F.n)
    A, B = {m0 ^ b0}, {b0}
    for _ in range(40):
        if rng.random() < 0.6:
            w = rng.choice(Ml) ^ rng.choice(Ml)
            A2 = A | {a ^ w for a in A}
            if all((x ^ y) in F.M for x in A2 for y in B):
                A = A2
        else:
            z = rng.choice(Ml) ^ rng.choice(sorted(A))
            if all((x ^ z) in F.M for x in A):
                B.add(z)
    return A, B


def run(name, N, edges, gadget, trials, seed):
    F = Formula(N, edges, gadget)
    F.Mlist = sorted(F.M)
    rng = random.Random(seed)
    stats = {"complete": 0, "complete_aff": 0}
    bad = n1 = 0
    for _ in range(trials):
        A, B = random_pair(F, rng, rng.randrange(5, 60))
        n1 += 1
        bad += not check_pair(F, A, B, stats)
    for _ in range(max(1, trials // 20)):
        pr = maximal_pair(F, rng)
        if pr:
            n1 += 1
            bad += not check_pair(F, pr[0], pr[1], stats)
    if gadget == "edge":
        for _ in range(trials // 4):
            A, B = separator_pair(F, rng)
            if A and B:
                n1 += 1
                bad += not check_pair(F, A, B, stats)
    report(f"{name} [{gadget}] situations 1-2", bad == 0,
           f"(n={F.n}, |M|={len(F.M)}, h={F.h}, {n1} pairs, "
           f"{stats['complete']} complete edges seen, {bad} violations)")
    bad = n3 = 0
    for _ in range(trials // 2):
        A, B = random_affine_pair(F, rng)
        n3 += 1
        bad += not check_affine_pair(F, A, B, stats)
    report(f"{name} [{gadget}] situation 3 (affine factor)", bad == 0,
           f"({n3} pairs, {stats['complete_aff']} complete edges seen, {bad} violations)")


if __name__ == "__main__":
    cyc = lambda k: [(i, (i + 1) % k) for i in range(k)]
    cube = [(a, a ^ (1 << j)) for a in range(8) for j in range(3) if a < a ^ (1 << j)]
    petersen = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
               [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    k33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    run("cycle C8", 8, cyc(8), "edge", 1500, 1)
    run("cube Q3", 8, cube, "edge", 1500, 2)
    run("K33", 6, k33, "edge", 1500, 3)
    run("Petersen", 10, petersen, "edge", 600, 4)
    run("single edge", 2, [(0, 1)], "six", 1500, 5)
    run("path P3", 3, [(0, 1), (1, 2)], "six", 300, 6)
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)
