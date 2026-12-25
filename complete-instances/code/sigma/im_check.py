"""Structural checks on induced matchings of lines in AG(d,3).

(1) The 'cap x line' construction: for a cap X of F_3^{d-1}, the lines {(x,0),(x,1),(x,2)}, x in X,
    form an induced matching of AG(d,3).  Hence m_3(d) >= r_3(d-1).  Verified here for maximum caps
    X of F_3^{d-1}, d = 2..5 (caps of size 2, 4, 9, 20 found by SAT), with im_sat.verify.
(2) Necessary condition used for m_3(4) <= 9: if M is an induced matching of size m with union U and one
    point q_i is deleted from each line, then C = U minus {q_i} is a cap of size 2m and each q_i lies on
    exactly one secant of C (the rest of its own line).  For m = 10, d = 4, C is a 20-cap, and all
    20-caps of AG(4,3) are affinely equivalent (Pellegrino 1970, Hill 1983).  So it suffices to count,
    for one 20-cap, the outside points lying on exactly one secant.
Writes im_check.log next to this script.
"""
import itertools
import os
import sys
from collections import Counter

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import im_sat  # noqa: E402


def max_cap(d, size):
    """Find a cap of the given size in AG(d,3) by SAT (returns list of point tuples) or None."""
    P, L = im_sat.lines(d)
    pool = IDPool()
    X = [pool.id(('x', i)) for i in range(len(P))]
    cl = [[-X[a], -X[b], -X[c]] for (a, b, c) in L]
    cl += CardEnc.atleast(lits=X, bound=size, vpool=pool, encoding=EncType.seqcounter).clauses
    cl.append([X[0]])  # translate so that 0 is in the cap
    with Solver(name='cadical153', bootstrap_with=cl) as s:
        if not s.solve():
            return None
        m = set(v for v in s.get_model() if v > 0)
    return [P[i] for i in range(len(P)) if X[i] in m]


def is_cap(C):
    S = set(C)
    for a, b in itertools.combinations(C, 2):
        z = tuple((-(x + y)) % 3 for x, y in zip(a, b))
        if z in S:
            return False
    return True


def cap_times_line(X):
    """Lines {(x,0),(x,1),(x,2)} for x in X, as point-index triples of AG(d,3)."""
    d = len(X[0]) + 1
    P, L = im_sat.lines(d)
    idx = {p: i for i, p in enumerate(P)}
    chosen = [tuple(idx[tuple(x) + (t,)] for t in range(3)) for x in X]
    return P, L, chosen


def secant_degrees(C, d):
    S = set(C)
    deg = Counter()
    for a, b in itertools.combinations(C, 2):
        z = tuple((-(x + y)) % 3 for x, y in zip(a, b))
        assert z not in S
        deg[z] += 1
    outside = [p for p in itertools.product(range(3), repeat=d) if p not in S]
    return Counter(deg[p] for p in outside), deg


def main():
    out = []
    caps = {1: [(0,), (1,)]}
    for d, size in [(2, 4), (3, 9), (4, 20)]:
        C = max_cap(d, size)
        assert C is not None and len(C) >= size and is_cap(C)
        caps[d] = C[:size] if is_cap(C[:size]) else C
        out.append('max cap found in AG(%d,3): size %d' % (d, len(C)))
        if d < 4:
            assert max_cap(d, size + 1) is None
            out.append('   no cap of size %d in AG(%d,3) (SAT: UNSAT)' % (size + 1, d))
    for dm1, X in sorted(caps.items()):
        P, L, chosen = cap_times_line(X)
        im_sat.verify(P, L, chosen)
        out.append('cap x line: cap of size %d in AG(%d,3) -> verified induced matching of size %d in AG(%d,3)' % (
            len(X), dm1, len(chosen), dm1 + 1))
    C20 = caps[4]
    dist, deg = secant_degrees(C20, 4)
    out.append('20-cap of AG(4,3): distribution {secant-degree: number of outside points} = %s' % dict(sorted(dist.items())))
    out.append('   outside points on exactly one secant: %d' % dist.get(1, 0))
    anchors = [p for p, k in deg.items() if k == 10]
    out.append('   points on 10 secants (anchor): %s' % anchors)
    txt = '\n'.join(out)
    with open(os.path.join(HERE, 'im_check.log'), 'w') as fh:
        fh.write(txt + '\n')
    print(txt)


if __name__ == '__main__':
    main()
