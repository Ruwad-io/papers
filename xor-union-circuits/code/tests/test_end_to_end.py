#!/usr/bin/env python3
"""End-to-end check of the three-situations lemma and the covering lemma on explicit circuits.

For small graphs G we build genuine (union, xor-sum)-circuits with sharing that produce
Ind(G) exactly (branching on a vertex:  Ind(H) = Ind(H - v)  u  ({e_v} + Ind(H - N[v])),
memoised on the vertex set H), and also circuits producing proper subsets of Ind(G)
(random sub-circuits, sums of sub-cubes on independent sets).  We run the pruning
procedure of the covering lemma with t = ceil(N/4) (and with other t) and check that every
piece is incomplete on at least the number of edges guaranteed by the proof, where the
edge expansion h_G of the small graph is computed by brute force:
     type 1:  b >= t / (b0 + 1/h_G)         (edge gadget: c = 0, b0 = 2)
     type 2:  b >= (N - 3(t-1)) / 2
     type 3:  b >= (N - (t-1)) / 2
and that the pieces are subsets of the output, cover it, and number at most 2s+1.

Standard library only.
"""
import itertools
import math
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


def vmask(A):
    it = iter(A)
    a0 = next(it)
    m = 0
    for a in it:
        m |= a ^ a0
    return m


def variation(A):
    return bin(vmask(A)).count("1") if A else 0


def evaluate(circ, zeroed=frozenset()):
    val = []
    for idx, node in enumerate(circ):
        if idx in zeroed:
            val.append(set())
        elif node[0] == "leaf":
            val.append(set(node[1]))
        elif node[0] == "union":
            val.append(val[node[1]] | val[node[2]])
        else:
            val.append(xsum(val[node[1]], val[node[2]]))
    return val


def contexts(circ, val, zeroed):
    C = [set() for _ in circ]
    C[-1].add(0)
    for f in range(len(circ) - 1, -1, -1):
        if f in zeroed or not C[f]:
            continue
        node = circ[f]
        if node[0] == "union":
            C[node[1]] |= C[f]
            C[node[2]] |= C[f]
        elif node[0] == "sum":
            C[node[1]] |= xsum(C[f], val[node[2]])
            C[node[2]] |= xsum(C[f], val[node[1]])
    return C


def cover(circ, t):
    s = len(circ)
    zeroed = set()
    pieces = []
    while True:
        val = evaluate(circ, zeroed)
        out = val[-1]
        if not out or variation(out) < t:
            break
        g = next(i for i in range(s) if val[i] and variation(val[i]) >= t)
        node = circ[g]
        C = contexts(circ, val, zeroed)
        if C[g]:
            if variation(C[g]) >= t:
                pieces.append((1, xsum(val[g], C[g])))
            elif node[0] == "sum":
                pieces.append((2, xsum(val[g], C[g])))
            elif node[0] == "union":
                for ch in (node[1], node[2]):
                    if val[ch]:
                        pieces.append((2, xsum(val[ch], C[g])))
            else:
                pieces.append((3, xsum(val[g], C[g])))
        zeroed.add(g)
    out = evaluate(circ, zeroed)[-1]
    if out:
        pieces.append((2, out))
    return pieces


def branching_circuit(N, edges):
    """(union, sum)-circuit with singleton leaves producing Ind(G); memoised on vertex sets."""
    adj = {v: 0 for v in range(N)}
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    circ = [("leaf", {0})]
    unit = {}
    memo = {0: 0}

    def rec(H):
        if H in memo:
            return memo[H]
        v = H.bit_length() - 1
        a = rec(H & ~(1 << v))
        b = rec(H & ~(1 << v) & ~adj[v])
        if v not in unit:
            circ.append(("leaf", {1 << v}))
            unit[v] = len(circ) - 1
        circ.append(("sum", unit[v], b))
        circ.append(("union", a, len(circ) - 1))
        memo[H] = len(circ) - 1
        return memo[H]

    root = rec((1 << N) - 1)
    # make the root the last node
    assert root == len(circ) - 1
    return circ


def run(name, N, edges, rng):
    ind = {x for x in range(1 << N) if all(not ((x >> u) & (x >> v) & 1) for u, v in edges)}
    h = min(Fraction(sum(1 for (u, v) in edges if ((U >> u) & 1) != ((U >> v) & 1)),
                     min(bin(U).count("1"), N - bin(U).count("1")))
            for U in range(1, (1 << N) - 1))
    P = {0, 1, 2}

    def incomplete(Q):
        b = 0
        for (u, v) in edges:
            loc = {((x >> u) & 1) | (((x >> v) & 1) << 1) for x in Q}
            b += not P <= loc
        return b

    def check(circ, label):
        S = evaluate(circ)[-1]
        assert S <= ind
        bad = npieces = 0
        for t in sorted({math.ceil(N / 4), math.ceil(N / 8), 1, 2, 3}):
            if N <= 3 * (t - 1):
                continue
            pieces = cover(circ, t)
            union = set()
            for ty, Q in pieces:
                union |= Q
                npieces += 1
                b = incomplete(Q)
                if ty == 1:
                    bad += not (b >= Fraction(t) / (2 + 1 / h))
                elif ty == 2:
                    bad += not (2 * b >= N - 3 * (t - 1))
                else:
                    bad += not (2 * b >= N - (t - 1))
                bad += not Q <= S
            bad += union != S
            bad += len(pieces) > 2 * len(circ) + 1
        report(f"{name}: {label}", bad == 0,
               f"(size {len(circ)}, |S|={len(S)}, h_G={h}, {npieces} pieces checked)")

    circ = branching_circuit(N, edges)
    assert evaluate(circ)[-1] == ind
    check(circ, "branching circuit for Ind(G), every piece incomplete as predicted")

    # circuits for subsets of Ind(G): unions of sums of sub-cubes on independent sets,
    # with shared sub-circuits
    for trial in range(30):
        circ = []
        cubes = []
        for _ in range(rng.randrange(2, 6)):
            I = 0
            for v in rng.sample(range(N), N):
                if rng.random() < 0.6 and all(not ((I >> u) & 1) for (u, w) in edges if w == v) \
                        and all(not ((I >> w) & 1) for (u, w) in edges if u == v):
                    I |= 1 << v
            L = {0}
            for v in range(N):
                if (I >> v) & 1:
                    L |= {x ^ (1 << v) for x in L}
            circ.append(("leaf", L))
            cubes.append(len(circ) - 1)
        acc = cubes[0]
        for cidx in cubes[1:]:
            # sum is allowed only if the result stays inside Ind(G); otherwise take a union
            cand = xsum(evaluate(circ)[acc], evaluate(circ)[cidx])
            circ.append(("sum" if cand <= ind and rng.random() < 0.7 else "union", acc, cidx))
            acc = len(circ) - 1
        check(circ, f"random sub-circuit #{trial}") if trial < 3 else None
        if trial >= 3:
            # silent check to keep the output short
            S = evaluate(circ)[-1]
            t = math.ceil(N / 4)
            for ty, Q in cover(circ, t):
                b = incomplete(Q)
                okk = (b >= Fraction(t) / (2 + 1 / h)) if ty == 1 else \
                      (2 * b >= N - 3 * (t - 1)) if ty == 2 else (2 * b >= N - (t - 1))
                if not okk or not Q <= S:
                    report(f"{name}: random sub-circuit #{trial}", False)


if __name__ == "__main__":
    rng = random.Random(99)
    cyc = lambda k: [(i, (i + 1) % k) for i in range(k)]
    cube = [(a, a ^ (1 << j)) for a in range(8) for j in range(3) if a < a ^ (1 << j)]
    petersen = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
               [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    mk = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 8) for i in range(8)] + \
         [(8 + i, 8 + (i + 3) % 8) for i in range(8)]          # Moebius-Kantor, N = 16
    run("C8", 8, cyc(8), rng)
    run("Q3", 8, cube, rng)
    run("Petersen", 10, petersen, rng)
    run("Moebius-Kantor", 16, mk, rng)
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)
