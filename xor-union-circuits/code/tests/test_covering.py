#!/usr/bin/env python3
"""Brute-force check of the covering lemma (Lemma 4.3 of the paper) on random circuits.

A (union, xor-sum)-circuit over F_2^n is a list of nodes in topological order:
    ("leaf", S)        S an affine subspace of F_2^n (a set of ints) or the empty set
    ("union", i, j)    i, j < index of the node
    ("sum", i, j)      {a ^ b}; i == j is allowed (two independent uses of one node)
The last node is the output.

For random circuits and every threshold t we run the pruning procedure of the proof and
check, by explicit set computations:
  * contexts:  S_g + C_g  is contained in the current output;
  * every word lost when g is replaced by the empty set lies in S_g + C_g;
  * the selected node g has variation >= t and its children have variation < t;
  * the pieces are subsets of the output S, their union is S, and there are at most
    2s+1 of them;
  * every piece is of one of the three types used in the proof:
      type 1: S_g + C_g with v(S_g) >= t and v(C_g) >= t,
      type 2: a nonempty set of variation <= 3(t-1),
      type 3: L + C with L an affine leaf, v(L) >= t, v(C) < t.
Also checked independently: the set produced by the circuit equals the set of words
obtained from derivation trees (for small circuits).

Standard library only.
"""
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


def variation(A):
    """number of coordinates on which the set A is not constant (0 for the empty set)"""
    if not A:
        return 0
    it = iter(A)
    a0 = next(it)
    m = 0
    for a in it:
        m |= a ^ a0
    return bin(m).count("1")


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


def contexts(circ, val, zeroed=frozenset()):
    """C[g] = set of all shifts c such that g occurs in a derivation of the output with
    the rest of the derivation contributing c.  Computed top-down:
       C[out] contains 0;
       f = g u g'  (f not zeroed):  C[g] >= C[f], C[g'] >= C[f];
       f = g + g'  (f not zeroed):  C[g] >= C[f] + S[g'],  C[g'] >= C[f] + S[g]."""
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


def derived_words(circ):
    """all words given by derivation trees of the output (independent of evaluate)"""
    memo = {}

    def rec(g):
        if g in memo:
            return memo[g]
        node = circ[g]
        if node[0] == "leaf":
            out = set(node[1])
        elif node[0] == "union":
            out = set(rec(node[1])) | set(rec(node[2]))
        else:
            out = set()
            for a in rec(node[1]):
                for b in rec(node[2]):   # independent choice in the second subtree
                    out.add(a ^ b)
        memo[g] = out
        return out

    return rec(len(circ) - 1)


def is_affine(A):
    if not A:
        return True
    a0 = next(iter(A))
    L = {a ^ a0 for a in A}
    return all((x ^ y) in L for x in L for y in L)


def cover(circ, t):
    """The pruning procedure.  Returns (pieces, checks_ok, info)."""
    s = len(circ)
    zeroed = set()
    val0 = evaluate(circ)
    S = val0[-1]
    pieces = []          # list of (type, set)
    ok = True
    rounds = 0
    while True:
        val = evaluate(circ, zeroed)
        out = val[-1]
        if not out or variation(out) < t:
            break
        rounds += 1
        g = next(i for i in range(s) if val[i] and variation(val[i]) >= t)
        node = circ[g]
        if node[0] != "leaf":
            for ch in (node[1], node[2]):
                ok &= (not val[ch]) or variation(val[ch]) < t
        C = contexts(circ, val, zeroed)
        Q = xsum(val[g], C[g])
        ok &= Q <= out                                   # S_g + C_g inside current output
        new_out = evaluate(circ, zeroed | {g})[-1]
        ok &= new_out <= out
        ok &= (out - new_out) <= Q                       # lost words are in the piece
        if C[g]:
            if variation(C[g]) >= t:
                pieces.append((1, Q))
                ok &= variation(val[g]) >= t
            elif node[0] == "sum":
                pieces.append((2, Q))
                ok &= variation(Q) <= 3 * (t - 1)
            elif node[0] == "union":
                for ch in (node[1], node[2]):
                    if val[ch]:
                        Qc = xsum(val[ch], C[g])
                        pieces.append((2, Qc))
                        ok &= variation(Qc) <= 2 * (t - 1)
            else:
                pieces.append((3, Q))
                ok &= is_affine(val[g]) and variation(val[g]) >= t and variation(C[g]) < t
        zeroed.add(g)
    out = evaluate(circ, zeroed)[-1]
    if out:
        pieces.append((2, out))
        ok &= variation(out) <= t - 1
    ok &= rounds <= s
    ok &= len(pieces) <= 2 * s + 1
    ok &= all(Q and Q <= S for _, Q in pieces)
    union = set()
    for _, Q in pieces:
        union |= Q
    ok &= union == S
    return pieces, ok


def random_affine(n, rng, maxdim):
    a = rng.randrange(1 << n)
    L = {a}
    for _ in range(rng.randrange(0, maxdim + 1)):
        w = rng.randrange(1 << n)
        L |= {x ^ w for x in L}
    return L


def random_circuit(n, rng):
    nleaves = rng.randrange(2, 6)
    circ = []
    for _ in range(nleaves):
        if rng.random() < 0.05:
            circ.append(("leaf", set()))
        else:
            circ.append(("leaf", random_affine(n, rng, rng.choice([0, 0, 1, 2, 3]))))
    for _ in range(rng.randrange(1, 9)):
        op = "sum" if rng.random() < 0.55 else "union"
        k = len(circ)
        i = rng.randrange(k)
        j = rng.randrange(k) if rng.random() < 0.8 else i
        circ.append((op, i, j))
    return circ


if __name__ == "__main__":
    rng = random.Random(262382)
    n = 6
    trials = 4000
    bad = bad_der = 0
    types = {1: 0, 2: 0, 3: 0}
    maxratio = 0.0
    for _ in range(trials):
        circ = random_circuit(n, rng)
        S = evaluate(circ)[-1]
        if S != derived_words(circ):
            bad_der += 1
        for t in range(1, n + 2):
            pieces, ok = cover(circ, t)
            bad += not ok
            for ty, _ in pieces:
                types[ty] += 1
            maxratio = max(maxratio, len(pieces) / (2 * len(circ) + 1))
    report("produced set = set of derived words", bad_der == 0, f"({trials} circuits)")
    report("covering lemma on random circuits, all thresholds t = 1..n+1", bad == 0,
           f"({trials} circuits over F_2^{n}; pieces of type 1/2/3: "
           f"{types[1]}/{types[2]}/{types[3]}; max #pieces/(2s+1) = {maxratio:.2f}; "
           f"{bad} violations)")

    # a hand-made example with heavy sharing: repeated squaring of the unit ball
    n = 8
    ball = {0} | {1 << i for i in range(n)}
    circ = [("leaf", {0})] + [("leaf", {1 << i}) for i in range(n)]
    acc = 0
    for i in range(1, n + 1):
        circ.append(("union", acc, i))
        acc = len(circ) - 1
    for _ in range(3):
        circ.append(("sum", acc, acc))
        acc = len(circ) - 1
    S = evaluate(circ)[-1]
    report("repeated squaring: 3 sum gates give all words of F_2^8", len(S) == 256)
    bad = 0
    for t in range(1, n + 2):
        pieces, ok = cover(circ, t)
        bad += not ok
    report("covering lemma on the repeated-squaring circuit", bad == 0)
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)
