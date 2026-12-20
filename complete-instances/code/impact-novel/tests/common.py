"""Shared helpers for the tests of note.tex (impact-novel).  Standard library + pysat only."""
import itertools, random

def fano():
    """Fano plane on points 0..6 (difference set {0,1,3} mod 7)."""
    return [tuple(sorted(((i) % 7, (i+1) % 7, (i+3) % 7))) for i in range(7)]

def trivial_sts():
    return [(0, 1, 2)]

def moore_power(lines, v, n):
    """Moore (direct) power H^[n]: points V^n (encoded as tuples), lines = 3-sets of distinct points
    every coordinate of which is constant or a line of H.  Returns (points, list of frozensets)."""
    third = {}
    for l in lines:
        for a, b, c in itertools.permutations(l):
            third[(a, b)] = c
    for a in range(v):
        third[(a, a)] = a
    pts = list(itertools.product(range(v), repeat=n))
    idx = {p: i for i, p in enumerate(pts)}
    L = set()
    for i, x in enumerate(pts):
        for j in range(i+1, len(pts)):
            y = pts[j]
            z = []
            ok = True
            for c in range(n):
                t = third.get((x[c], y[c]))
                if t is None:
                    ok = False; break
                z.append(t)
            if not ok:
                continue
            k = idx[tuple(z)]
            if k != i and k != j:
                L.add(frozenset((i, j, k)))
    return pts, [tuple(sorted(l)) for l in L]

def group_lines(m, k):
    """zero-sum 3-subsets of Z_m^k; points encoded as tuples."""
    pts = list(itertools.product(range(m), repeat=k))
    idx = {p: i for i, p in enumerate(pts)}
    L = set()
    for i, x in enumerate(pts):
        for j in range(i+1, len(pts)):
            y = pts[j]
            z = tuple((-a-b) % m for a, b in zip(x, y))
            kk = idx[z]
            if kk != i and kk != j:
                L.add(frozenset((i, j, kk)))
    return pts, [tuple(sorted(l)) for l in L]

def is_linear(lines):
    seen = set()
    for l in lines:
        for p in itertools.combinations(l, 2):
            if p in seen:
                return False
            seen.add(p)
    return True

def pairs_covered(lines, N):
    seen = set()
    for l in lines:
        for p in itertools.combinations(sorted(l), 2):
            seen.add(p)
    return len(seen) == N*(N-1)//2

def degrees(lines, N):
    d = [0]*N
    for l in lines:
        for x in l:
            d[x] += 1
    return d

def lines_inside(lines, S):
    S = set(S)
    return [l for l in lines if all(x in S for x in l)]

def is_induced_matching(lines, M):
    U = set()
    for l in M:
        for x in l:
            if x in U:
                return False
            U.add(x)
    inside = lines_inside(lines, U)
    return sorted(map(tuple, map(sorted, inside))) == sorted(map(tuple, map(sorted, M)))

def greedy_induced_matching(lines, N, rng, tries=50):
    """random greedy induced matching (lower bounds only)."""
    best = []
    pair_line = {}
    for l in lines:
        for a, b in itertools.combinations(l, 2):
            pair_line[(a, b)] = l; pair_line[(b, a)] = l
    for _ in range(tries):
        order = lines[:]
        rng.shuffle(order)
        U = set(); M = []; forb = set()
        for l in order:
            if any(x in U or x in forb for x in l):
                continue
            # new forbidden points: third points of pairs (u, x), u in U, x in l
            newforb = set()
            bad = False
            for x in l:
                for u in U:
                    t = pair_line.get((u, x))
                    if t is not None:
                        z = [w for w in t if w != u and w != x][0]
                        if z in U or z in l:
                            bad = True; break
                        newforb.add(z)
                if bad: break
            if bad:
                continue
            M.append(l); U |= set(l); forb |= newforb
        if len(M) > len(best):
            best = M
    return best
