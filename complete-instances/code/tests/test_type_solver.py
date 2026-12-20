#!/usr/bin/env python3
"""Algorithm T (type-driven search) of Section 6 of the paper (formerly of the addendum), on small zero-sum triple systems.

The asymptotic bound cannot be tested at these sizes.  Tested:
  V1  correctness against an independent DPLL (and exhaustive search when <= 16 points),
      for p = 2 (k = 3,4,5), p = 3 (k = 2,3), p = 5 (k = 2), random and planted signings;
  V2  the accounting invariants of Lemma "phase", asserted at run time on every path:
      - at a (c)-decision the chosen literal occurs in >= T/(4|K_3|) >= g live clauses of
        the phase family, and these become width-2 clauses on pairwise disjoint pairs
        whose classes are {c_1,c_2};
      - at a (c)-decision every literal on a point of class c_a lies in < h_a relevant
        width-2 clauses;
      - a costly (b)-child at a literal of class c_a assigns >= h_a free points of the
        other class, or ends in a conflict;
      - every point of class c_a carries < 2 h_a + 1 live marks at all times;
      - the number of costly decisions on every path of a phase is at most
        1 + s_2/h_1 + s_1/h_2 + 3 (h_1 s_1 + h_2 s_2)/g   (the bound of the proof of Lemma 6.2;
        the '+1' counts the single rule-(b) child that may end a path with a conflict);
      - every exit of a phase has at most E - T/2 lines.
Standalone: python3 test_type_solver.py
"""
import itertools, math, random, sys
from geom import points, lines

sys.setrecursionlimit(100000)
EXHAUST = True   # explore both children even after a model is found, so that every path is checked
rng = random.Random(20261217)


class Inst:
    def __init__(self, p, k, signs=None):
        self.p, self.k = p, k
        self.pts = points(p, k)
        self.idx = {x: i for i, x in enumerate(self.pts)}
        self.lines = [tuple(self.idx[x] for x in l) for l in lines(p, k)]
        self.n = len(self.pts)
        self.signs = signs
        self.at = [[] for _ in range(self.n)]
        for li, l in enumerate(self.lines):
            for t in range(3):
                self.at[l[t]].append((li, t))

    # residual information ---------------------------------------------------------
    def status(self, li, val):
        """('sat',) or ('res', [(point, sign), ...]) for line li under val."""
        free = []
        for t in range(3):
            x = self.lines[li][t]
            s = self.signs[li][t]
            if val[x] is None:
                free.append((x, s))
            elif val[x] == s:
                return ('sat',)
        return ('res', free)

    def up(self, val):
        changed = True
        while changed:
            changed = False
            for li in range(len(self.lines)):
                st = self.status(li, val)
                if st[0] == 'res':
                    if len(st[1]) == 0:
                        return False
                    if len(st[1]) == 1:
                        x, s = st[1][0]
                        val[x] = s
                        changed = True
        return True

    def free_lines(self, val):
        return [li for li, l in enumerate(self.lines) if all(val[x] is None for x in l)]

    def two_sat(self, val):
        """complete search on the residual 2-CNF (small sizes: plain DPLL)."""
        return dpll(self, list(val)) is not None


def dpll(inst, val):
    if not inst.up(val):
        return None
    for x in range(inst.n):
        if val[x] is None:
            for b in (1, 0):
                v2 = list(val)
                v2[x] = b
                r = dpll(inst, v2)
                if r is not None:
                    return r
            return None
    return val


def brute(inst):
    for bits in itertools.product((0, 1), repeat=inst.n):
        if all(any(bits[l[t]] == inst.signs[li][t] for t in range(3)) for li, l in enumerate(inst.lines)):
            return True
    return False


class Checker:
    def __init__(self):
        self.viol = []
        self.phases = 0
        self.b_costly = 0
        self.c_costly = 0
        self.max_ratio = 0.0

    def need(self, cond, msg):
        if not cond:
            self.viol.append(msg)


def solve(inst, val, ck):
    """Algorithm T, procedure Solve.  Returns True/False."""
    if not inst.up(val):
        return False
    fl = inst.free_lines(val)
    E = len(fl)
    if E == 0:
        return inst.two_sat(val)
    deg = [0] * inst.n
    for li in fl:
        for x in inst.lines[li]:
            deg[x] += 1
    cls = [int(math.floor(math.log2(d))) if d >= 1 else None for d in deg]
    types = {}
    for li in fl:
        ty = tuple(sorted(cls[x] for x in inst.lines[li]))
        types.setdefault(ty, []).append(li)
    ty, fam = max(types.items(), key=lambda kv: (len(kv[1]), kv[0]))
    T = len(fam)
    c1, c2, c3 = ty
    D = [2.0 ** c for c in ty]
    s1, s2 = 3 * E / D[0], 3 * E / D[1]
    K3 = [x for x in range(inst.n) if cls[x] == c3 and val[x] is None]
    g = T * D[2] / (12 * E)
    h1 = max(1.0, math.sqrt(s2 * g / (3 * s1)))
    h2 = max(1.0, math.sqrt(s1 * g / (3 * s2)))
    ph = dict(E=E, T=T, fam=set(fam), cls=cls, ty=ty, h={c1: h1, c2: h2} if c1 != c2 else {c1: h1},
              g=g, K3=set(K3), J=1 + s2 / h1 + s1 / h2 + 3 * (h1 * s1 + h2 * s2) / g,
              nK={c: sum(1 for x in range(inst.n) if cls[x] == c and val[x] is None) for c in (c1, c2, c3)})
    ck.phases += 1
    ck.need(len(K3) <= 3 * E / D[2] + 1e-9, "size of K_3")
    return phase(inst, val, ph, ck, costly=0, marks=[])


def relevant_pairs(inst, val, ph):
    """residual width-2 clauses whose two points have classes {c1,c2}: list of ((x,sx),(y,sy))."""
    c1, c2, _ = ph['ty']
    want = sorted((c1, c2))
    out = []
    for li in range(len(inst.lines)):
        st = inst.status(li, val)
        if st[0] == 'res' and len(st[1]) == 2:
            (x, sx), (y, sy) = st[1]
            if ph['cls'][x] is not None and ph['cls'][y] is not None and sorted((ph['cls'][x], ph['cls'][y])) == want:
                out.append(((x, sx), (y, sy)))
    return out


def phase(inst, val, ph, ck, costly, marks):
    if not inst.up(val):
        return False
    alive = [li for li in ph['fam'] if all(val[x] is None for x in inst.lines[li])]
    marks = [m for m in marks if val[m[0]] is None and val[m[1]] is None]
    # invariant: live marks per point
    cnt = {}
    for (x, y) in marks:
        cnt[x] = cnt.get(x, 0) + 1
        cnt[y] = cnt.get(y, 0) + 1
    for x, c in cnt.items():
        ck.need(c < 2 * ph['h'][ph['cls'][x]] + 1, "live marks per point")
    ck.need(costly <= ph['J'] + 1e-9, "costly decisions on a path exceed J")
    ck.max_ratio = max(ck.max_ratio, costly / ph['J'])
    if len(alive) <= ph['T'] / 2:
        ck.need(len(inst.free_lines(val)) <= ph['E'] - ph['T'] / 2, "exit keeps too many lines")
        return solve(inst, val, ck)
    c1, c2, c3 = ph['ty']
    rel = relevant_pairs(inst, val, ph)
    occ = {}
    for (a, b) in rel:
        occ.setdefault(a, []).append(b[0])
        occ.setdefault(b, []).append(a[0])
    # rule (b)
    cand = [(lit, others) for lit, others in occ.items() if len(others) >= ph['h'][ph['cls'][lit[0]]]]
    if cand:
        (x, s), others = max(cand, key=lambda t: len(t[1]))
        v1 = list(val); v1[x] = s
        first = phase(inst, v1, ph, ck, costly, marks)
        if first and not EXHAUST:
            return True
        v0 = list(val); v0[x] = 1 - s
        ck.b_costly += 1
        w = list(v0)
        ok = inst.up(w)
        if ok:
            ck.need(all(w[y] is not None for y in others), "(b): partners not assigned")
            ck.need(len(set(others)) == len(others) >= ph['h'][ph['cls'][x]], "(b): fewer than h_a partners")
            oc = c2 if ph['cls'][x] == c1 else c1
            ck.need(all(ph['cls'][y] == oc for y in others), "(b): partner classes")
        return phase(inst, v0, ph, ck, costly + 1, marks) or first
    # rule (c)
    for lit, others in occ.items():
        ck.need(len(others) < ph['h'][ph['cls'][lit[0]]], "(c) entered although (b) applicable")
    cntl = {}
    for li in alive:
        for t in range(3):
            x = inst.lines[li][t]
            if ph['cls'][x] == c3:
                cntl.setdefault((x, inst.signs[li][t]), []).append(li)
    (x, s), ls = max(cntl.items(), key=lambda kv: (len(kv[1]), kv[0]))
    nK3 = sum(1 for y in range(inst.n) if ph['cls'][y] == c3)
    ck.need(len(ls) >= len(alive) / (2 * nK3) - 1e-9, "(c): averaging")
    ck.need(len(ls) >= ph['g'] - 1e-9, "(c): fewer than g new marks")
    v1 = list(val); v1[x] = s
    first = phase(inst, v1, ph, ck, costly, marks)
    if first and not EXHAUST:
        return True
    v0 = list(val); v0[x] = 1 - s
    ck.c_costly += 1
    new = []
    for li in ls:
        rest = [y for y in inst.lines[li] if y != x]
        ck.need(sorted(ph['cls'][y] for y in rest) == sorted((c1, c2)), "(c): mark classes")
        new.append(tuple(rest))
    flat = [y for m in new for y in m]
    ck.need(len(flat) == len(set(flat)), "(c): new marks not disjoint")
    return phase(inst, v0, ph, ck, costly + 1, marks + new) or first


def random_signs(inst, planted=None):
    signs = []
    for l in inst.lines:
        while True:
            s = tuple(rng.randint(0, 1) for _ in range(3))
            if planted is None or any(planted[l[t]] == s[t] for t in range(3)):
                break
        signs.append(s)
    return signs


def structured_signs(inst):
    """signings that keep many clauses alive: mostly negative literals plus noise."""
    q = rng.choice([0.05, 0.15, 0.3])
    return [tuple(1 if rng.random() < q else 0 for _ in range(3)) for _ in inst.lines]


def main():
    total = dict(n=0, sat=0, phases=0, b=0, c=0)
    worst = 0.0
    for (p, k, reps, exact) in [(2, 3, 60, True), (2, 4, 60, True), (2, 5, 40, False),
                                (3, 2, 60, True), (3, 3, 40, False), (5, 2, 40, False)]:
        base = Inst(p, k)
        for r in range(reps):
            mode = r % 4
            if mode == 3:        # unsatisfiable instance (rejection sampling), if any is found
                for _ in range(200):
                    signs = random_signs(base)
                    if dpll(Inst(p, k, signs), [None] * base.n) is None:
                        break
            elif mode == 0:
                signs = random_signs(base)
            elif mode == 1:
                signs = random_signs(base, planted=[rng.randint(0, 1) for _ in range(base.n)])
            else:
                signs = structured_signs(base)
            inst = Inst(p, k, signs)
            ck = Checker()
            got = solve(inst, [None] * inst.n, ck)
            ref = brute(inst) if (exact and inst.n <= 16) else (dpll(inst, [None] * inst.n) is not None)
            assert got == ref, (p, k, r, got, ref)
            assert not ck.viol, (p, k, r, ck.viol[:5])
            total['n'] += 1; total['sat'] += int(ref)
            total['phases'] += ck.phases; total['b'] += ck.b_costly; total['c'] += ck.c_costly
            worst = max(worst, ck.max_ratio)
        print(f"p={p} k={k}: {reps} instances, {base.n} points, {len(base.lines)} lines  OK")
    print("V1 PASS  instances:", total['n'], " satisfiable:", total['sat'], " unsatisfiable:", total['n'] - total['sat'])
    print("V2 PASS  phases:", total['phases'], " costly (b):", total['b'], " costly (c):", total['c'],
          " max costly/J on a path: %.3f" % worst)


if __name__ == "__main__":
    main()
