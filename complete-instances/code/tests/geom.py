"""Zero-sum triple systems of F_p^k (shared helper for test_counting_general, test_embedding_odd, test_type_solver).

Points of F_p^k are tuples of length k over range(p).  For p = 2 the zero vector lies on
no line and is removed from the point set.  A line is a 3-subset {x,y,z} with x+y+z = 0.
p = 2: lines of PG(k-1,2).  p = 3: lines of AG(k,3).
"""
import itertools


def add(p, *vs):
    return tuple(sum(c) % p for c in zip(*vs))


def neg(p, v):
    return tuple((-c) % p for c in v)


def scal(p, a, v):
    return tuple((a * c) % p for c in v)


def points(p, k):
    pts = list(itertools.product(range(p), repeat=k))
    if p == 2:
        pts = [x for x in pts if any(x)]
    return pts


def lines(p, k):
    """All lines, as sorted triples of points."""
    pts = points(p, k)
    ps = set(pts)
    out = set()
    for x, y in itertools.combinations(pts, 2):
        z = neg(p, add(p, x, y))
        if z != x and z != y and z in ps:
            out.add(tuple(sorted((x, y, z))))
    return sorted(out)


def lines_in(p, S):
    """Lines contained in the point set S (a set of tuples)."""
    S = set(S)
    out = set()
    for x, y in itertools.combinations(sorted(S), 2):
        z = neg(p, add(p, x, y))
        if z != x and z != y and z in S:
            out.add(tuple(sorted((x, y, z))))
    return sorted(out)


def degrees(p, S):
    d = {x: 0 for x in S}
    for l in lines_in(p, S):
        for x in l:
            d[x] += 1
    return d
