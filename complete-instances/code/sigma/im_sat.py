"""Exact search for induced matchings of lines in AG(d,3) with a SAT solver (pysat / CaDiCaL).

An induced matching of AG(d,3) is a family of pairwise disjoint lines whose union contains no
other line; m_3(d) is its largest size (paper D, Section 1.1).  Known: m_3(d) <= r_3(d)/2
(Lemma 2.1(iii) of paper D) and, by the construction checked in `im_check.py`,
m_3(d) >= r_3(d-1) (lines through a cap in a fixed direction).

Usage: python3 im_sat.py d m [time_limit_seconds]
   decides whether AG(d,3) has an induced matching of size >= m; prints SAT/UNSAT/UNKNOWN and,
   if SAT, verifies the matching independently and writes it to im_d{d}_m{m}.txt.

Encoding: L_l (line l chosen), Y_x (point x covered); L_l -> Y_x for x in l;
for every line {a,b,c}: Y_a & Y_b & Y_c -> L_l (no other line inside the union);
at most one chosen line through each point; sum_l L_l >= m (totalizer).
Symmetry breaking: the affine group is transitive on lines, so the line {0, e_1, 2e_1} is chosen.
(Spurious Y_x = 1 only adds constraints, so a model always yields an induced matching.)
"""
import itertools
import os
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))


def points(d):
    return [tuple(v) for v in itertools.product(range(3), repeat=d)]


def lines(d):
    P = points(d)
    idx = {p: i for i, p in enumerate(P)}
    L = []
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            z = tuple((-(a + b)) % 3 for a, b in zip(P[i], P[j]))
            k = idx[z]
            if k > j:
                L.append((i, j, k))
    return P, L


def verify(P, L, chosen):
    """Independent check that `chosen` (list of line triples of point indices) is an induced matching."""
    used = set()
    for t in chosen:
        assert len(set(t)) == 3
        for x in t:
            assert x not in used, 'lines not disjoint'
            used.add(x)
        s = tuple(sum(P[x][c] for x in t) % 3 for c in range(len(P[0])))
        assert all(v == 0 for v in s), 'not a line'
    U = sorted(used)
    Uset = set(U)
    chosen_set = set(tuple(sorted(t)) for t in chosen)
    n_lines_in_U = 0
    for a, b in itertools.combinations(U, 2):
        z = tuple((-(P[a][c] + P[b][c])) % 3 for c in range(len(P[0])))
        # index of z
        zi = 0
        for c in z:
            zi = zi * 3 + c
        if zi in Uset and zi > b:
            n_lines_in_U += 1
            assert tuple(sorted((a, b, zi))) in chosen_set, 'extra line in union'
    assert n_lines_in_U == len(chosen)
    return True


def solve(d, m, time_limit=None, solver_name='cadical153'):
    P, L = lines(d)
    n = len(P)
    if 3 * m > n:
        return 'UNSAT', None, 0.0, 0   # m disjoint lines need 3m points
    pool = IDPool()
    Lv = [pool.id(('L', i)) for i in range(len(L))]
    Yv = [pool.id(('Y', x)) for x in range(n)]
    clauses = []
    through = [[] for _ in range(n)]
    for i, (a, b, c) in enumerate(L):
        for x in (a, b, c):
            clauses.append([-Lv[i], Yv[x]])
            through[x].append(Lv[i])
        clauses.append([-Yv[a], -Yv[b], -Yv[c], Lv[i]])
    for x in range(n):
        enc = CardEnc.atmost(lits=through[x], bound=1, vpool=pool, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
    enc = CardEnc.atleast(lits=Lv, bound=m, vpool=pool, encoding=EncType.totalizer)
    clauses.extend(enc.clauses)
    # symmetry breaking: the line {0, e1, 2e1}
    e1 = tuple([1] + [0] * (d - 1))
    e2 = tuple([2] + [0] * (d - 1))
    i0 = P.index(tuple([0] * d))
    t0 = tuple(sorted((i0, P.index(e1), P.index(e2))))
    l0 = L.index(t0)
    clauses.append([Lv[l0]])
    t = time.time()
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        if time_limit is None:
            res = s.solve()
        else:
            import threading
            timer = threading.Timer(time_limit, lambda: s.interrupt())
            timer.start()
            res = s.solve_limited(expect_interrupt=True)
            timer.cancel()
        dt = time.time() - t
        if res is True:
            model = set(v for v in s.get_model() if v > 0)
            chosen = [L[i] for i in range(len(L)) if Lv[i] in model]
            verify(P, L, chosen)
            fn = os.path.join(HERE, 'im_d%d_m%d.txt' % (d, len(chosen)))
            with open(fn, 'w') as fh:
                fh.write('# induced matching of AG(%d,3) with %d lines (verified)\n' % (d, len(chosen)))
                for (a, b, c) in chosen:
                    fh.write(' '.join(''.join(map(str, P[x])) for x in (a, b, c)) + '\n')
            return 'SAT', len(chosen), dt, len(clauses)
        if res is False:
            return 'UNSAT', None, dt, len(clauses)
        return 'UNKNOWN', None, dt, len(clauses)


def solve_points(d, m, time_limit=None, solver_name='cadical153'):
    """Second encoding (by points): choose U (Y_x); Z_l <-> Y_a & Y_b & Y_c; every x in U lies on exactly
    one line Z_l; |U| >= 3m (cardinality over the 3^d point variables only).  Same symmetry breaking."""
    P, L = lines(d)
    n = len(P)
    if 3 * m > n:
        return 'UNSAT', None, 0.0, 0
    pool = IDPool()
    Yv = [pool.id(('Y', x)) for x in range(n)]
    Zv = [pool.id(('Z', i)) for i in range(len(L))]
    cl = []
    through = [[] for _ in range(n)]
    for i, (a, b, c) in enumerate(L):
        for x in (a, b, c):
            cl.append([-Zv[i], Yv[x]])
            through[x].append(Zv[i])
        cl.append([-Yv[a], -Yv[b], -Yv[c], Zv[i]])
    for x in range(n):
        cl.append([-Yv[x]] + through[x])                       # x in U -> some line of U through x
        enc = CardEnc.atmost(lits=through[x], bound=1, vpool=pool, encoding=EncType.seqcounter)
        cl.extend(enc.clauses)                                 # at most one line of U through x
    cl.extend(CardEnc.atleast(lits=Yv, bound=3 * m, vpool=pool, encoding=EncType.seqcounter).clauses)
    e1 = tuple([1] + [0] * (d - 1))
    e2 = tuple([2] + [0] * (d - 1))
    i0 = P.index(tuple([0] * d))
    l0 = L.index(tuple(sorted((i0, P.index(e1), P.index(e2)))))
    cl.append([Zv[l0]])
    t = time.time()
    with Solver(name=solver_name, bootstrap_with=cl) as s:
        if time_limit is None:
            res = s.solve()
        else:
            import threading
            timer = threading.Timer(time_limit, lambda: s.interrupt())
            timer.start()
            res = s.solve_limited(expect_interrupt=True)
            timer.cancel()
        dt = time.time() - t
        if res is True:
            model = set(v for v in s.get_model() if v > 0)
            chosen = [L[i] for i in range(len(L)) if Zv[i] in model]
            verify(P, L, chosen)
            fn = os.path.join(HERE, 'im_d%d_m%d.txt' % (d, len(chosen)))
            with open(fn, 'w') as fh:
                fh.write('# induced matching of AG(%d,3) with %d lines (verified)\n' % (d, len(chosen)))
                for (a, b, c) in chosen:
                    fh.write(' '.join(''.join(map(str, P[x])) for x in (a, b, c)) + '\n')
            return 'SAT', len(chosen), dt, len(cl)
        if res is False:
            return 'UNSAT', None, dt, len(cl)
        return 'UNKNOWN', None, dt, len(cl)


if __name__ == '__main__':
    d, m = int(sys.argv[1]), int(sys.argv[2])
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else None
    print('d=%d m>=%d:' % (d, m), solve(d, m, tl))
