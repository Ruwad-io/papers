#!/usr/bin/env python3
"""Checks for Remark rem:rotations (small cases, brute force). Tests, not proofs.
 (1) the union/wire-map circuit S -> S u rho_tau(S) (triples in turn) produces exactly R(s)
     (all independent choices per triple, three rounds), random partitions, q = 6, 9.
 (2) the cell (x,y,1): a 1 in the middle is reachable iff x or y, and the output is (x,1,y).
 (3) with both rotation directions, two words of equal weight on a triple are in one orbit.
"""
import itertools, random, sys
OK = True
def rep(n, c):
    global OK
    print(("PASS " if c else "FAIL ") + n); OK = OK and c
def rot(w, t):
    w = list(w); a, b, c = t
    w[a], w[b], w[c] = w[c], w[a], w[b]
    return tuple(w)
random.seed(3)
ok = True
for q in (6, 9):
    for _ in range(30):
        parts = []
        for _ in range(3):
            p = list(range(q)); random.shuffle(p); parts.append([tuple(p[i:i+3]) for i in range(0, q, 3)])
        s = tuple(random.randint(0, 1) for _ in range(q))
        S = {s}
        for P in parts:
            for t in P:
                S = S | {rot(w, t) for w in S}
        R = set()
        for ch in itertools.product([0, 1], repeat=q):
            w = s; k = 0
            for P in parts:
                for t in P:
                    if ch[k]: w = rot(w, t)
                    k += 1
            R.add(w)
        ok &= (S == R)
rep("union/wire-map circuit produces R(s) exactly (q=6,9, 60 random instances)", ok)
okc = True
for x, y in itertools.product([0, 1], repeat=2):
    outs = {w for w in [(x, y, 1), rot((x, y, 1), (0, 1, 2))] if w[1] == 1}
    okc &= (bool(outs) == bool(x or y)) and (not outs or outs == {(x, 1, y)})
rep("cell (x,y,1): middle 1 reachable iff x or y, output (x,1,y)", okc)
oko = True
for w in itertools.product([0, 1], repeat=3):
    orb = {w, rot(w, (0, 1, 2)), rot(rot(w, (0, 1, 2)), (0, 1, 2))}
    oko &= orb == {u for u in itertools.product([0, 1], repeat=3) if sum(u) == sum(w)}
rep("three rotations: equal-weight words on a triple form one orbit", oko)
print("ALL PASS" if OK else "SOME FAIL"); sys.exit(0 if OK else 1)
