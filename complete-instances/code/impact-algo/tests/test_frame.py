#!/usr/bin/env python3
"""Numerical check of the counting frame (note.tex, Lemma 3.1 and Theorem 3.3).

For a prime p, a set X of points of F_p^e \\ {0} with no line (and, for p>=5, no pair
{x,-2x}), the frame puts on F_p^e x F_p^c (p odd) resp. F_2^e x F_2^4 minus 0 (p=2):
  (E2) clauses forcing W = {0} x F_p^c to 0,
  (E3) circles of implications in the cosets D_u (u != 0) through W, plus one zero clause,
  (P)  on the line through two signals s,s' (signals = X x {0}): the 2-clause of psi on
       {s,s'} (if any) extended by the POSITIVE literal of the third point,
  (E5) the all-negative clause on every other line.
The claim: #models(Phi) = 2^{|X|-n} * #models(psi) for every simple 2-CNF psi on n <= |X|
variables (identified with the first n points of X).

Checked here, with an independent DPLL model counter (no knowledge of the construction):
  F1 every line gets exactly one clause; pair lines have exactly two signals;
  F2 the model counts agree, for random simple 2-CNFs, several p.
For p=2 the gadget of Table 1 of main.tex is used for (E2).  For odd p the gadget of
Lemma 4.5 (p^c >= 243) is too large for a pure-Python counter; there (E2) is replaced by
unit clauses forcing W to 0 (as in tests/test_embedding_odd.py of the paper); everything
else is the construction of the note.  Labelled accordingly in the output.
Standalone: python3 -I test_frame.py
"""
import itertools, random, sys
sys.setrecursionlimit(100000)

GADGET_PATTERN = [2, 4, 5, 4, 5, 1, 3, 5, 4, 2, 4, 6, 4, 7, 1, 7, 6, 7, 2, 7,
                  1, 2, 5, 5, 2, 3, 6, 1, 3, 3, 4, 2, 4, 4, 4]   # copied from main.tex tests

def gadget_clauses():
    L = [(x, y, x ^ y) for x in range(1, 16) for y in range(x + 1, 16) if (x ^ y) > y]
    out = []
    for (x, y, z), pt in zip(L, GADGET_PATTERN):
        out.append(((x, y, z), (1 - (pt & 1), 1 - ((pt >> 1) & 1), 1 - ((pt >> 2) & 1))))
    return out

# ---------------- geometry -----------------
def points(p, k):
    P = list(itertools.product(range(p), repeat=k))
    if p == 2:
        P = [x for x in P if any(x)]
    return P

def add(x, y, p): return tuple((a + b) % p for a, b in zip(x, y))
def neg(x, p): return tuple((-a) % p for a in x)

def lines(p, k):
    P = points(p, k)
    S = set()
    for i, x in enumerate(P):
        for y in P[i + 1:]:
            z = neg(add(x, y, p), p)
            if z != x and z != y and (p != 2 or any(z)):
                S.add(frozenset((x, y, z)))
    return S

# ---------------- the frame -----------------
def build(p, e, c, X, psi):
    """X: list of points of F_p^e; psi: dict frozenset({i,j}) -> (si,sj) with i,j indices
    into X (sign 1 = positive literal).  Returns (P, clauses) with clauses a dict
    line -> {point: sign}."""
    k = e + c
    P = points(p, k)
    idx = {x: i for i, x in enumerate(P)}
    Ls = lines(p, k)
    sig = [tuple(x) + (0,) * c for x in X]
    sigset = set(sig)
    inW = lambda x: all(a == 0 for a in x[:e])
    cl = {}
    def put(line, signs, tag):
        line = frozenset(line)
        assert line in Ls, (tag, line)
        assert line not in cl, ("line used twice", tag)
        cl[line] = (dict(signs), tag)
    # (E2)
    if p == 2:
        assert c == 4
        def wpt(w):  # w in 1..15 -> point (0..0, bits of w)
            return (0,) * e + tuple((w >> (3 - b)) & 1 for b in range(4))
        for (x, y, z), s in gadget_clauses():
            put((wpt(x), wpt(y), wpt(z)), {wpt(x): s[0], wpt(y): s[1], wpt(z): s[2]}, 'E2')
        units = []
    else:
        units = [x for x in P if inW(x)]          # W forced by unit clauses (test only)
    # (E3)
    us = [u for u in itertools.product(range(p), repeat=e) if any(u)]
    done = set()
    for u in us:
        if p == 2:
            D = [x for x in P if x[:e] == u and x not in sigset]
            r = len(D)
            for t in range(r):
                a, b = D[t], D[(t + 1) % r]
                z = add(a, b, 2)
                put((a, b, z), {a: 0, b: 1, z: 1}, 'E3')
            a, b = D[0], D[2]
            z = add(a, b, 2)
            put((a, b, z), {a: 0, b: 0, z: 1}, 'E3z')
        else:
            mu_ = neg(u, p)
            key = frozenset((u, mu_))
            if key in done:
                continue
            done.add(key)
            Dx = [x for x in P if x[:e] == u and x not in sigset]
            Dy = [x for x in P if x[:e] == mu_ and x not in sigset]
            r, r2 = len(Dx), len(Dy)
            mu = min(r, r2)
            def imp(a, b):  # [a -> b] on the line {a,b,-a-b}
                z = neg(add(a, b, p), p)
                put((a, b, z), {a: 0, b: 1, z: 1}, 'E3')
            for t in range(mu):
                imp(Dx[t], Dy[t]); imp(Dy[t], Dx[(t + 1) % mu])
            if r == mu + 1:
                imp(Dy[0], Dx[mu]); imp(Dx[mu], Dy[1])
            if r2 == mu + 1:
                imp(Dx[0], Dy[mu]); imp(Dy[mu], Dx[1])
            a, b = Dx[0], Dy[2]
            z = neg(add(a, b, p), p)
            put((a, b, z), {a: 0, b: 0, z: 1}, 'E3z')
    # (P) pair lines
    for i in range(len(sig)):
        for j in range(i + 1, len(sig)):
            s, t = sig[i], sig[j]
            z = neg(add(s, t, p), p)
            line = frozenset((s, t, z))
            assert len(line) == 3 and z not in sigset, "pair line must have exactly 2 signals"
            key = frozenset((i, j))
            if key in psi:
                si, sj = psi[key]
                put(line, {s: si, t: sj, z: 1}, 'P')
    # (E5)
    for line in Ls:
        if line not in cl:
            assert any(x not in sigset for x in line), "line inside the signal set"
            cl[line] = ({x: 0 for x in line}, 'E5')
    assert len(cl) == len(Ls)
    # CNF over indices
    cnf = []
    for line, (signs, tag) in cl.items():
        cnf.append([(idx[x] + 1) * (1 if s else -1) for x, s in signs.items()])
    for x in units:
        cnf.append([-(idx[x] + 1)])
    return len(P), cnf, [idx[s] for s in sig]

# ---------------- independent model counter -----------------
def count_models(nv, cnf):
    """DPLL model counter with unit propagation; returns exact count."""
    occ = [[] for _ in range(nv + 1)]
    for ci, C in enumerate(cnf):
        for l in C:
            occ[abs(l)].append(ci)
    def rec(assign, nfree_vars):
        # unit propagation
        assign = dict(assign)
        changed = True
        while changed:
            changed = False
            for C in cnf:
                sat = False; free = []
                for l in C:
                    v = abs(l)
                    if v in assign:
                        if assign[v] == (l > 0):
                            sat = True; break
                    else:
                        free.append(l)
                if sat:
                    continue
                if not free:
                    return 0
                if len(free) == 1:
                    l = free[0]; assign[abs(l)] = (l > 0); changed = True
        # pick an unassigned variable occurring in an unsatisfied clause
        for C in cnf:
            if any(abs(l) in assign and assign[abs(l)] == (l > 0) for l in C):
                continue
            for l in C:
                if abs(l) not in assign:
                    v = abs(l)
                    a1 = dict(assign); a1[v] = True
                    a0 = dict(assign); a0[v] = False
                    return rec(a1, None) + rec(a0, None)
        # all clauses satisfied
        return 2 ** (nv - len(assign))
    return rec({}, None)

def brute_2cnf(n, psi):
    cnt = 0
    for a in itertools.product((0, 1), repeat=n):
        ok = all((a[i] == si) or (a[j] == sj) for (key, (si, sj)) in
                 ((k_, v_) for k_, v_ in psi.items()) for i, j in [sorted(key)])
        cnt += ok
    return cnt

def random_simple_2cnf(n, m, rng):
    pairs = list(itertools.combinations(range(n), 2))
    rng.shuffle(pairs)
    return {frozenset(pr): (rng.randint(0, 1), rng.randint(0, 1)) for pr in pairs[:m]}

def check(p, e, c, X, trials, rng, label):
    nX = len(X)
    for t in range(trials):
        n = rng.randint(2, nX)
        m = rng.randint(0, n * (n - 1) // 2)
        psi = random_simple_2cnf(n, m, rng)
        # psi on indices 0..n-1 of X; remaining points of X are free
        nv, cnf, sig = build(p, e, c, X, psi)
        cPhi = count_models(nv, cnf)
        cpsi = brute_2cnf(n, psi)
        ok = (cPhi == 2 ** (nX - n) * cpsi)
        print(f"  {label} trial {t}: N={nv} |X|={nX} n={n} m={m}  #Phi={cPhi}  2^(|X|-n)#psi={2**(nX-n)*cpsi}  {'OK' if ok else 'FAIL'}")
        assert ok

def main():
    rng = random.Random(20261218)
    print("F1/F2  p=2, e=3 (N=127), real gadget of Table 1, X={x: x_1=1} (sum-free, 4 points)")
    X2 = [x for x in itertools.product(range(2), repeat=3) if x[0] == 1]
    check(2, 3, 4, X2, 4, rng, "p=2")
    print("F1/F2  p=3, e=3, c=2 (N=243), W forced by unit clauses [test substitute for Lemma 4.5],"
          " X={0,1}^3 minus 0 (a cap, 7 points)")
    X3 = [x for x in itertools.product(range(2), repeat=3) if any(x)]
    check(3, 3, 2, X3, 3, rng, "p=3")
    print("F1/F2  p=5, e=2, c=1 (N=125), W forced by unit clauses, X={x: x_1=1} (5 points)")
    X5 = [x for x in itertools.product(range(5), repeat=2) if x[0] == 1]
    check(5, 2, 1, X5, 4, rng, "p=5")
    print("F1/F2  p=7, e=2, c=1 (N=343), W forced by unit clauses, X={x: x_1=1} (7 points)")
    X7 = [x for x in itertools.product(range(7), repeat=2) if x[0] == 1]
    check(7, 2, 1, X7, 2, rng, "p=7")
    print("ALL FRAME CHECKS PASSED")

if __name__ == "__main__":
    main()
