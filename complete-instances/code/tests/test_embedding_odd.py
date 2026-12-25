#!/usr/bin/env python3
"""The embedding of 3-CNFs into zero-sum triple systems of F_p^k for odd p (paper, Section 5.3; formerly the addendum).

G1  numerical inequality of the gadget lemma: N (6/7)^{(N-3)/6} < ln 2 for all N >= 243.
G2  a zero-forcing signing of all 117 lines of F_3^3 (every clause has a negative literal,
    the all-zero assignment is the only model), found by local search, verified by
    exhaustive model counting; and a *random* signing of the 1080 lines of F_3^4, verified
    in the same way (the probabilistic lemma is only proved for N >= 243; this illustrates it).
E1  p = 3, k = 7 (2187 points, 796797 lines): signal system from the cap {0,1}^2 of F_3^2,
    gadget from G2; the full instance Phi is built, the special lines are checked to be
    distinct, and #models(Phi) = #models(psi) by an exhaustive DPLL model counter
    (satisfiable psi with several models).
E2  p = 3, k = 8 (6561 points): signal system from the 9-point cap of F_3^3, psi = all eight
    sign patterns on three variables (unsatisfiable).  Only the special lines (E1)-(E4) are
    built; the sub-formula is refuted by DPLL, hence Phi is unsatisfiable.
E3  p = 5 and p = 7: signal system from the diagonal tri-coloured sum-free family of F_p^2;
    (S1)-(S3) verified by enumeration; with W forced to zero by hand, the special lines force
    all non-signals to 0 and identify copies (model count of the special sub-formula equals
    that of psi), and every line with three signals is a clause line.
E4  the substitution used for polynomial calculus: every clause of type (E2),(E3),(E5) has a
    negative literal on a non-signal; (E4) clauses have the form (not p_t or p_{t+1} or n_t).
Standalone: python3 test_embedding_odd.py    (several minutes)
"""
import itertools, math, random, sys
from geom import add, neg, points, lines, lines_in

sys.setrecursionlimit(1000000)
rng = random.Random(7)


# ----------------------------------------------------------------------------- generic DPLL
class CNF:
    def __init__(self, nvars):
        self.n = nvars
        self.cl = []                       # (vars tuple, signs tuple); sign 1 = positive literal
        self.occ = [[] for _ in range(nvars)]

    def add(self, vs, ss):
        i = len(self.cl)
        self.cl.append((tuple(vs), tuple(ss)))
        for v in vs:
            self.occ[v].append(i)

    def count_models(self, order, limit=10 ** 9):
        """exhaustive DPLL; 'order' is only a branching hint.  Returns (#models, list of models up to 50)."""
        val = [None] * self.n
        trail = []
        models = []
        cnt = [0]
        cl, occ = self.cl, self.occ

        def assign(v, b):
            """assign and propagate; returns False on conflict."""
            stack = [(v, b)]
            while stack:
                v, b = stack.pop()
                if val[v] is not None:
                    if val[v] != b:
                        return False
                    continue
                val[v] = b
                trail.append(v)
                for ci in occ[v]:
                    vs, ss = cl[ci]
                    free = None
                    nfree = 0
                    sat = False
                    for u, s in zip(vs, ss):
                        x = val[u]
                        if x is None:
                            nfree += 1
                            free = (u, s)
                        elif x == s:
                            sat = True
                            break
                    if sat:
                        continue
                    if nfree == 0:
                        return False
                    if nfree == 1:
                        stack.append(free)
            return True

        def undo(mark):
            while len(trail) > mark:
                val[trail.pop()] = None

        def rec(pos):
            while pos < len(order) and val[order[pos]] is not None:
                pos += 1
            if pos == len(order):
                assert all(x is not None for x in val)
                cnt[0] += 1
                if len(models) < 50:
                    models.append(list(val))
                return
            v = order[pos]
            for b in (1, 0):
                mark = len(trail)
                if assign(v, b):
                    rec(pos + 1)
                undo(mark)
                if cnt[0] >= limit:
                    return

        # initial unit clauses
        ok = True
        for vs, ss in cl:
            if len(vs) == 1 and not assign(vs[0], ss[0]):
                ok = False
        if ok:
            rec(0)
        return cnt[0], models


# ----------------------------------------------------------------------------- G1, G2
def g1():
    f = lambda N: N * (6 / 7) ** ((N - 3) / 6)
    assert f(243) < math.log(2)
    assert all(f(N + 1) < f(N) for N in range(40, 5000))
    # exact union bound (1+q)^N - 1 < 1
    for N in [243, 256, 343, 625, 729]:
        q = (6 / 7) ** ((N - 3) / 6)
        assert (1 + q) ** N - 1 < 1
    print("G1 PASS  N(6/7)^((N-3)/6) at N=243: %.4f < ln 2 = %.4f" % (f(243), math.log(2)))


NEGPAT = [s for s in itertools.product((0, 1), repeat=3) if 0 in s]


def gadget_cnf(p, c, signs):
    pts = points(p, c)
    idx = {x: i for i, x in enumerate(pts)}
    F = CNF(len(pts))
    for l, s in signs.items():
        F.add([idx[x] for x in l], s)
    return F, pts, idx


def find_gadget(p, c, tries=4000):
    ls = lines(p, c)
    signs = {l: rng.choice(NEGPAT) for l in ls}
    pts = points(p, c)
    idx = {x: i for i, x in enumerate(pts)}
    order = list(range(len(pts)))
    best = None
    for it in range(tries):
        F, _, _ = gadget_cnf(p, c, signs)
        n, models = F.count_models(order, limit=400)
        if n == 1:
            assert not any(models[0])
            return signs
        bad = [m for m in models if any(m)]
        m = rng.choice(bad)
        cand = [l for l in ls if any(m[idx[x]] for x in l)]
        l = rng.choice(cand)
        old = signs[l]
        signs[l] = tuple(1 - m[idx[x]] for x in l)     # falsified by m; has a negative literal
        F2, _, _ = gadget_cnf(p, c, signs)
        n2, _ = F2.count_models(order, limit=400)
        if n2 > n:
            signs[l] = old
    raise RuntimeError("no gadget found")


def g2():
    sg = find_gadget(3, 3)
    F, pts, idx = gadget_cnf(3, 3, sg)
    n, models = F.count_models(list(range(len(pts))))
    assert n == 1 and not any(models[0]) and all(0 in s for s in sg.values())
    assert len(sg) == 117
    # random signing of F_3^4
    ok = 0
    for t in range(5):
        ls = lines(3, 4)
        s4 = {l: rng.choice(NEGPAT) for l in ls}
        F4, pts4, _ = gadget_cnf(3, 4, s4)
        n4, m4 = F4.count_models(list(range(len(pts4))), limit=3)
        ok += int(n4 == 1)
    print("G2 PASS  explicit zero-forcing signing of F_3^3 (117 lines); random signings of F_3^4 with unique model: %d of 5" % ok)
    return sg


# ----------------------------------------------------------------------------- the construction
def signal_system_from_tricoloured(p, fam):
    """fam: list of (a,b,c) in F_p^d.  Returns list of (A,B,C) in F_p^{d+2}."""
    m1 = (p - 1) % p
    return [((1, 0) + a, (0, 1) + b, (m1, m1) + c) for (a, b, c) in fam]


def check_signal_system(p, sig):
    pts = [x for t in sig for x in t]
    S = set(pts)
    assert len(S) == 3 * len(sig)
    e = len(pts[0])
    assert tuple([0] * e) not in S                                             # (S3)
    assert sorted(lines_in(p, S)) == sorted(tuple(sorted(t)) for t in sig)     # (S1)
    for x in S:                                                                # (S2)
        y = tuple((-2 * c) % p for c in x)
        assert y == x or y not in S
    return S


def build(p, sig, psi, c, gadget=None, full=True):
    """psi: list of clauses [(var, sign) * 3] (sign 1 = positive), clause i on line sig[i].
    Returns (CNF, info).  If gadget is None, unit clauses force W to 0 (structural test)."""
    e = len(sig[0][0])
    k = e + c
    zero_e, zero_c = tuple([0] * e), tuple([0] * c)
    pts = points(p, k)
    idx = {x: i for i, x in enumerate(pts)}
    F = CNF(len(pts))
    used = {}

    def put(pts3, signs3, kind):
        assert len(set(pts3)) == 3 and add(p, *pts3) == tuple([0] * k), (pts3, kind)
        key = frozenset(pts3)
        assert key not in used, ("line used twice", kind, used.get(key))
        used[key] = kind
        F.add([idx[x] for x in pts3], signs3)

    signal = {}                               # point -> (variable, index)
    assert len(psi) <= len(sig)
    for i, cl in enumerate(psi):
        assert len({v for v, _ in cl}) == 3                                    # (H1)
        P3 = [s + zero_c for s in sig[i]]
        for (v, s), P in zip(cl, P3):
            signal[P] = v
        put(P3, [s for _, s in cl], 'E1')
    # signals of unused lines of the system are treated as non-signals (they carry nothing)
    carriers = {}
    for P, v in signal.items():
        carriers.setdefault(v, []).append(P)
    assert all(len(v) >= 3 for v in carriers.values())                         # (H2)
    W = [zero_e + w for w in points(p, c)] if p != 2 else None
    Wset = set(W)
    # (E2)
    if gadget is None:
        for w in W:
            F.add([idx[w]], [0])
    else:
        for l, s in gadget.items():
            put([zero_e + x for x in l], s, 'E2')
    # (E3)
    reps = set()
    for a in itertools.product(range(p), repeat=e):
        if a == zero_e:
            continue
        if neg(p, a) in reps:
            continue
        reps.add(a)
        X = [a + w for w in itertools.product(range(p), repeat=c) if (a + w) not in signal]
        Y = [neg(p, a) + w for w in itertools.product(range(p), repeat=c) if (neg(p, a) + w) not in signal]
        m = min(len(X), len(Y))
        assert m >= 4 and abs(len(X) - len(Y)) <= 1

        def imp(u, v):
            z = neg(p, add(p, u, v))
            assert z in Wset
            put([u, v, z], [0, 1, 1], 'E3')

        for t in range(m):
            imp(X[t], Y[t])
            imp(Y[t], X[(t + 1) % m])
        if len(X) == m + 1:
            imp(Y[0], X[m]); imp(X[m], Y[1])
        if len(Y) == m + 1:
            imp(X[0], Y[m]); imp(Y[m], X[1])
        z = neg(p, add(p, X[0], Y[2]))
        assert z in Wset
        put([X[0], Y[2], z], [0, 0, 1], 'E3')
    # (E4)
    for v, P in carriers.items():
        r = len(P)
        for t in range(r):
            u, w = P[t], P[(t + 1) % r]
            z = neg(p, add(p, u, w))
            assert z not in signal and z != u and z != w
            put([u, w, z], [0, 1, 1], 'E4')
    nspecial = len(used)
    # (E5)
    n5 = 0
    if full:
        for l in lines(p, k):
            if frozenset(l) not in used:
                assert any(x not in signal for x in l)
                F.add([idx[x] for x in l], [0, 0, 0])
                n5 += 1
    # (E4) of the polynomial-calculus substitution: negative literal on a non-signal
    for ci, (vs, ss) in enumerate(F.cl):
        if len(vs) == 3:
            kind = used.get(frozenset(pts[v] for v in vs), 'E5')
            if kind in ('E2', 'E3', 'E5'):
                assert any(s == 0 and pts[v] not in signal for v, s in zip(vs, ss)), kind
    # branching hint
    order = [idx[w] for w in W]
    order += [idx[a + tuple([1] + [0] * (c - 1))] for a in reps]
    order += [idx[P] for P in signal]
    seen = set(order)
    order += [i for i in range(len(pts)) if i not in seen]
    return F, dict(pts=pts, idx=idx, signal=signal, nspecial=nspecial, n5=n5, k=k, carriers=carriers)


def models_psi(psi):
    vs = sorted({v for cl in psi for v, _ in cl})
    out = 0
    for bits in itertools.product((0, 1), repeat=len(vs)):
        a = dict(zip(vs, bits))
        if all(any(a[v] == s for v, s in cl) for cl in psi):
            out += 1
    return out


def check_models(F, info, psi, expect):
    n, models = F.count_models(info['order']) if 'order' in info else (None, None)
    return n, models


def e1(gadget):
    p = 3
    cap = [(0, 0), (0, 1), (1, 0), (1, 1)]
    assert not lines_in(3, cap)
    sig = signal_system_from_tricoloured(3, [(x, x, x) for x in cap])
    check_signal_system(3, sig)
    res = []
    for psi in [
        [[('x', 1), ('y', 1), ('z', 1)], [('x', 0), ('y', 1), ('t', 1)], [('x', 1), ('z', 0), ('t', 1)], [('y', 0), ('z', 1), ('t', 0)]],
        [[('x', 1), ('y', 1), ('z', 1)], [('x', 0), ('y', 0), ('t', 1)], [('x', 1), ('z', 0), ('t', 0)], [('y', 1), ('z', 1), ('t', 1)]],
        [[('x', 0), ('y', 0), ('z', 0)], [('x', 0), ('y', 0), ('t', 1)], [('x', 1), ('z', 1), ('t', 0)], [('y', 1), ('z', 0), ('t', 0)]],
    ]:
        F, info = build(3, sig, psi, 3, gadget=gadget, full=True)
        order = None
        n, models = F.count_models(build_order(info, 3, 3))
        want = models_psi(psi)
        assert n == want, (n, want)
        for m in models:
            for P, v in info['signal'].items():
                pass
            assert all(m[i] == 0 for i, x in enumerate(info['pts']) if x not in info['signal'])
            for v, Ps in info['carriers'].items():
                assert len({m[info['idx'][P]] for P in Ps}) == 1
        res.append((n, want))
    print("E1 PASS  p=3 k=7: %d points, %d special lines, %d lines in all; (#models Phi, #models psi) = %s"
          % (len(info['pts']), info['nspecial'], info['nspecial'] + info['n5'], res))


def build_order(info, p, c):
    idx, pts = info['idx'], info['pts']
    e = info['k'] - c
    zero_e = tuple([0] * e)
    order = [idx[zero_e + w] for w in points(p, c)]
    first = tuple([1] + [0] * (c - 1))
    order += [idx[x] for x in pts if x[e:] == first and x[:e] != zero_e]
    order += [idx[P] for P in info['signal']]
    seen = set(order)
    order += [i for i in range(len(pts)) if i not in seen]
    return order


def e2(gadget):
    cap9 = None
    pts3 = points(3, 3)
    # the 9-point cap of F_3^3 (affine part of an elliptic quadric): search greedily/randomly
    for _ in range(100000):
        rng.shuffle(pts3)
        cap = []
        for x in pts3:
            if not lines_in(3, cap + [x]):
                cap.append(x)
        if len(cap) == 9:
            cap9 = cap
            break
    assert cap9 is not None and not lines_in(3, cap9)
    sig = signal_system_from_tricoloured(3, [(x, x, x) for x in cap9])
    check_signal_system(3, sig)
    psi = [[('x', a), ('y', b), ('z', c)] for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    assert models_psi(psi) == 0
    F, info = build(3, sig, psi, 3, gadget=gadget, full=False)
    n, _ = F.count_models(build_order(info, 3, 3), limit=1)
    assert n == 0
    print("E2 PASS  p=3 k=8: 9-point cap, unsatisfiable psi (8 clauses); the %d special clauses are already unsatisfiable" % info['nspecial'])


def e3():
    out = []
    for p in (5, 7):
        fam = [((i, 0), (0, i), ((-i) % p, (-i) % p)) for i in range(p)]
        # tri-coloured sum-free
        for (a, _, _), (_, b, _), (_, _, cc) in itertools.product(fam, repeat=3):
            pass
        for i, j, l in itertools.product(range(p), repeat=3):
            z = add(p, fam[i][0], fam[j][1], fam[l][2])
            assert (z == (0, 0)) == (i == j == l)
        sig = signal_system_from_tricoloured(p, fam)
        check_signal_system(p, sig)
        psi = [[('x', 1), ('y', 1), ('z', 1)], [('x', 0), ('y', 1), ('t', 1)], [('x', 1), ('z', 0), ('t', 1)], [('y', 0), ('z', 1), ('t', 0)]]
        F, info = build(p, sig, psi, 1, gadget=None, full=False)
        n, models = F.count_models(build_order(info, p, 1))
        assert n == models_psi(psi)
        for m in models:
            assert all(m[i] == 0 for i, x in enumerate(info['pts']) if x not in info['signal'])
        # every line with three signal points is a clause line
        S = set(info['signal'])
        assert len(lines_in(p, S)) == len(psi)
        out.append((p, len(info['pts']), info['nspecial'], n))
    print("E3 PASS  (p, points, special lines, #models) =", out)


if __name__ == "__main__":
    g1()
    gadget = g2()
    e3()
    e2(gadget)
    e1(gadget)
    print("E4 PASS  (asserted inside build)")
