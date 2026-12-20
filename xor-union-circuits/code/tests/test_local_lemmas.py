#!/usr/bin/env python3
"""Exhaustive checks of the local (gadget) lemmas of the paper.

Words of F_2^B are integers (bit i = coordinate i); sets of words are Python sets.

Checked here:
  (E)  edge gadget  R = P = {00, 01, 10}:  rigidity, by brute force over ALL pairs
       of nonempty subsets of F_2^2; the four-corners identity; forcing.
  (S)  six-site gadget R6 = {|z|<=2} u {C, D}, P = {C, D, X}: cardinality, the 18
       clauses, complementary pairs, forcing by ones, rigidity (exhaustive proof by
       cases, see comments), and an independent randomized search for a
       counterexample to rigidity.
  (A)  no affine subspace L with P <= L <= R (both gadgets), by brute force.

Standard library only.  Runs in a few seconds.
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


def varies(A, nbits):
    """Set of coordinates on which the nonempty set A is not constant."""
    A = list(A)
    return {i for i in range(nbits) if any(((a ^ A[0]) >> i) & 1 for a in A)}


def affine_subspaces(nbits):
    """All affine subspaces of F_2^nbits (as frozensets), brute force (nbits <= 6 ok
    only through spans of small generating sets; here used with nbits = 2)."""
    out = set()
    words = range(1 << nbits)
    for a in words:
        for k in range(nbits + 1):
            for gens in itertools.combinations(range(1, 1 << nbits), k):
                span = {0}
                for g in gens:
                    span |= {s ^ g for s in span}
                out.add(frozenset(a ^ s for s in span))
    return out


# ---------------------------------------------------------------- (E) edge gadget
def edge_gadget():
    R = {0b00, 0b01, 0b10}
    P = set(R)
    subsets = [set(c) for k in range(1, 5) for c in itertools.combinations(range(4), k)]
    pairs = bad = 0
    for A in subsets:
        for B in subsets:
            S = xsum(A, B)
            if P <= S <= R:
                pairs += 1
                # rigidity: one factor is a singleton, the other varies on both coordinates
                ok = (len(A) == 1 and varies(B, 2) == {0, 1}) or \
                     (len(B) == 1 and varies(A, 2) == {0, 1})
                bad += not ok
    report("edge gadget rigidity, all pairs of nonempty subsets of F_2^2",
           bad == 0 and pairs > 0, f"({pairs} admissible pairs, {bad} violations)")

    # four-corners identity: if A+B <= R then u_1 v_2 + u_2 v_1 = 0 for all
    # u in span(A+A), v in span(B+B).
    cnt = bad = 0
    for A in subsets:
        for B in subsets:
            if not xsum(A, B) <= R:
                continue
            U = {0}
            for g in xsum(A, A):
                U |= {s ^ g for s in U}
            V = {0}
            for g in xsum(B, B):
                V |= {s ^ g for s in V}
            for u in U:
                for v in V:
                    cnt += 1
                    det = ((u & 1) * ((v >> 1) & 1) + ((u >> 1) & 1) * (v & 1)) % 2
                    bad += det != 0
    report("four-corners identity on one edge (exhaustive)", bad == 0, f"({cnt} triples)")

    # forcing: x_u = 1 forces 10, x_v = 1 forces 01, x_u = x_v = 0 forces 00
    ok = ({w for w in R if w & 1} == {0b01} and {w for w in R if w & 2} == {0b10}
          and {w for w in R if not w & 3} == {0})
    report("edge gadget forcing prescriptions", ok)

    # affine: no affine subspace L with P <= L <= R
    bad = [L for L in affine_subspaces(2) if P <= L <= R]
    report("edge gadget: no affine L with P <= L <= R", not bad)


# ---------------------------------------------------------------- (S) six-site gadget
def six_gadget():
    n = 6
    full = (1 << n) - 1
    wt = lambda z: bin(z).count("1")
    # sites 1..6 are bits 0..5 ; C = sites {1,2,3}, D = sites {4,5,6}, X = sites {1,4}
    C, D, X = 0b000111, 0b111000, 0b001001
    triples = [sum(1 << i for i in t) for t in itertools.combinations(range(n), 3)]
    clauses = [t for t in triples if t not in (C, D)]
    R = {z for z in range(1 << n) if all(z & t != t for t in clauses)}
    P = {C, D, X}
    report("R6 is {|z|<=2} u {C,D} and has 24 words; 18 clauses",
           R == ({z for z in range(64) if wt(z) <= 2} | {C, D}) and len(R) == 24
           and len(clauses) == 18)
    report("the only complementary pair inside R6 is {C, D}",
           {z for z in R if (z ^ full) in R} == {C, D})
    report("every site lies in exactly 9 of the 18 clauses",
           all(sum((t >> i) & 1 for t in clauses) == 9 for i in range(n)))
    # forcing by ones
    forced = lambda mask: {z for z in R if z & mask == mask}
    report("forcing by ones: {1,2,3}->C, {4,5,6}->D, {1,4}->X",
           forced(C) == {C} and forced(D) == {D} and forced(X) == {X})
    report("P varies on all six sites", varies(P, n) == set(range(n)))

    # Rigidity, exhaustive proof.
    # Step 1. Let P <= A+B <= R6.  Write C=a+b, D=c+d, X=e+f with a,c,e in A, b,d,f in B.
    #         For ALL (a,c,e) (b,d,f are then determined) with {a,c,e}+{b,d,f} <= R6
    #         we check that a=c=e or b=d=f.
    bad = cnt = 0
    for a in range(64):
        b = a ^ C
        for c in range(64):
            d = c ^ D
            for e in range(64):
                f = e ^ X
                if xsum({a, c, e}, {b, d, f}) <= R:
                    cnt += 1
                    bad += not (a == c == e or b == d == f)
    report("R6 rigidity step 1 (all 64^3 decompositions)", bad == 0 and cnt > 0,
           f"({cnt} admissible triples, {bad} violations)")
    # Step 2. If a=c=e then B contains a+P, and any x in A satisfies x + (a+P) <= R6.
    #         We check that y + P <= R6 forces y = 0, hence x = a and A = {a}.
    ys = [y for y in range(64) if {y ^ p for p in P} <= R]
    report("R6 rigidity step 2 (y + P <= R6 only for y = 0)", ys == [0])

    # Independent randomized search for a counterexample: grow random pairs (A, B)
    # with A+B <= R6 and test the conclusion whenever P <= A+B.
    rng = random.Random(382)
    tested = hits = bad = 0
    for _ in range(20000):
        a0 = rng.randrange(64)
        p0 = rng.choice(sorted(R))
        A, B = {a0}, {a0 ^ p0}
        for _ in range(rng.randrange(1, 12)):
            z = rng.randrange(64)
            if rng.random() < 0.5:
                if all((z ^ b) in R for b in B):
                    A.add(z)
            else:
                if all((a ^ z) in R for a in A):
                    B.add(z)
        tested += 1
        S = xsum(A, B)
        assert S <= R
        if P <= S:
            hits += 1
            ok = (len(A) == 1 and varies(B, n) == set(range(n))) or \
                 (len(B) == 1 and varies(A, n) == set(range(n)))
            bad += not ok
    report("R6 rigidity, randomized pairs", bad == 0,
           f"({tested} pairs, {hits} with P <= A+B, {bad} violations)")

    # affine: an affine set containing C, D, X contains C+D+X, of weight 4
    report("R6: C+D+X is not in R6 (no affine L with P <= L <= R6)", (C ^ D ^ X) not in R)

    # Why one clause is not enough (remark in the paper): ball + ball
    Bset = {0} | {1 << i for i in range(n)}
    ball = xsum(Bset, Bset)
    ok = ball < R and len(ball) == 22 and all(len({z & t for z in ball}) == 7 for t in clauses)
    report("B1+B1 realises all 7 patterns on each clause but misses C, D", ok)


if __name__ == "__main__":
    edge_gadget()
    six_gadget()
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)
