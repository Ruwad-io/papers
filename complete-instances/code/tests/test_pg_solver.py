#!/usr/bin/env python3
"""Test of the search procedure of Section 5 (Algorithm 2) on small geometries.

The procedure is implemented as described in the paper (unit propagation,
base case, phases with rules (a) heavy points, (b) literals in >= h marked-
eligible binary clauses, (c) most frequent literal among ternary clauses
inside M, fallback).  The asymptotic running-time bound cannot be tested at
these sizes; what is tested is
  S1  correctness: same verdict as exhaustive search (k=3,4) and as an
      independent DPLL (k=5), for random signings, planted signings and
      random thresholds (B, L, U, h are randomised so that every rule fires);
  S2  the accounting invariants used in the analysis, asserted at run time:
      - a costly (b)-decision assigns >= h+1 points of M, or ends in a conflict;
      - at a (c)-decision every literal lies in < h binary clauses inside M;
      - the literal chosen in (c) occurs in >= 3 E_M / (2 |M cap S|) ternary
        clauses inside M  (E_M = number of such clauses);
      - marks created by one costly (c)-decision form a matching;
      - every point touches fewer than 2h+1 live marks at all times, and the
        number of marks created along a path of a phase is < (2h+1)|M|;
      - decisions (b),(c) are taken on points of M only, after all heavy points.
Standalone: python3 test_pg_solver.py   (about a minute)
"""
import itertools, math, random, sys

sys.setrecursionlimit(10000)
rng = random.Random(1984)

def make_lines(k):
    n = 2 ** k
    return [(x, y, x ^ y) for x in range(1, n) for y in range(x + 1, n) if (x ^ y) > y]

class Stats:
    def __init__(self):
        self.rule = {"base": 0, "a": 0, "b": 0, "c": 0, "fallback": 0, "phases": 0}
        self.viol = 0

class Instance:
    def __init__(self, k, signs):
        self.k = k
        self.n = 2 ** k - 1
        self.lines = make_lines(k)
        self.signs = signs                      # line index -> (sx,sy,sz), 1 = positive literal
        self.at = [[] for _ in range(self.n + 1)]
        for li, l in enumerate(self.lines):
            for t in range(3):
                self.at[l[t]].append((li, t))

    def lit_true(self, li, t, val):
        return val[self.lines[li][t]] == self.signs[li][t]

    def propagate(self, val):
        """unit propagation in place; returns False on conflict."""
        changed = True
        while changed:
            changed = False
            for li, l in enumerate(self.lines):
                sg = self.signs[li]
                sat = False
                free = []
                for t in range(3):
                    v = val[l[t]]
                    if v == -1:
                        free.append(t)
                    elif v == sg[t]:
                        sat = True
                        break
                if sat:
                    continue
                if not free:
                    return False
                if len(free) == 1:
                    val[l[free[0]]] = sg[free[0]]
                    changed = True
        return True

    def residual(self, val):
        """(ternary, binary): ternary = list of line indices inside S;
        binary = list of (li, t1, t2) for unsatisfied clauses with exactly two free points."""
        ter, bi = [], []
        for li, l in enumerate(self.lines):
            sg = self.signs[li]
            free = [t for t in range(3) if val[l[t]] == -1]
            if len(free) == 3:
                ter.append(li)
            elif len(free) == 2:
                (t0,) = [t for t in range(3) if t not in free]
                if val[l[t0]] != sg[t0]:
                    bi.append((li, free[0], free[1]))
        return ter, bi

    def check(self, val):
        return all(any(val[l[t]] == self.signs[li][t] for t in range(3)) for li, l in enumerate(self.lines))

def reference_dpll(inst, val=None):
    val = [-1] * (inst.n + 1) if val is None else list(val)
    if not inst.propagate(val):
        return False
    try:
        p = next(p for p in range(1, inst.n + 1) if val[p] == -1)
    except StopIteration:
        return True
    for bit in (0, 1):
        v2 = list(val); v2[p] = bit
        if reference_dpll(inst, v2):
            return True
    return False

def brute(inst):
    n = inst.n
    for a in range(2 ** n):
        val = [-1] + [(a >> i) & 1 for i in range(n)]
        if inst.check(val):
            return True
    return False

def solve(inst, val, par, st):
    """Algorithm 2.  par = dict(B, R0, eL, eU, eh) (exponents as in the paper by default)."""
    val = list(val)
    if not inst.propagate(val):
        return False
    ter, bi = inst.residual(val)
    if not ter:
        return reference_dpll(inst, val)          # stands for the 2-SAT step
    E = len(ter)
    R = E / par["B"]
    if R <= par["R0"]:
        st.rule["base"] += 1
        p = inst.lines[ter[0]][0]
        for bit in (1, 0):
            v2 = list(val); v2[p] = bit
            if solve(inst, v2, par, st):
                return True
        return False
    # ---- start a phase
    st.rule["phases"] += 1
    d0 = {}
    for li in ter:
        for p in inst.lines[li]:
            d0[p] = d0.get(p, 0) + 1
    Lth, Uth, h = R ** par["eL"], R ** par["eU"], R ** par["eh"]
    H = {p for p, d in d0.items() if d > Uth}
    M = {p for p, d in d0.items() if Lth <= d <= Uth}
    phase = dict(E=E, H=H, M=M, h=h)
    return phase_step(inst, val, par, st, phase, marks=frozenset(), created=0, heavy_done=False)

def phase_step(inst, val, par, st, ph, marks, created, heavy_done):
    val = list(val)
    if not inst.propagate(val):
        return False
    ter, bi = inst.residual(val)
    if len(ter) <= ph["E"] / 2:
        return solve(inst, val, par, st)
    M, H, h = ph["M"], ph["H"], ph["h"]
    # live marks and invariant
    live = frozenset(m for m in marks if all(val[p] == -1 for p in m))
    touch = {}
    for m in live:
        for p in m:
            touch[p] = touch.get(p, 0) + 1
    if touch and max(touch.values()) >= 2 * h + 1:
        st.viol += 1
    if created > 0 and created >= (2 * h + 1) * len(M):
        st.viol += 1
    # (a) heavy points
    heavy = [p for p in H if val[p] == -1]
    if heavy:
        if heavy_done:
            st.viol += 1
        st.rule["a"] += 1
        p = min(heavy)
        for bit in (1, 0):
            v2 = list(val); v2[p] = bit
            if phase_step(inst, v2, par, st, ph, live, created, False):
                return True
        return False
    # binary clauses inside M, per literal
    occ2 = {}
    for li, t1, t2 in bi:
        l = inst.lines[li]; sg = inst.signs[li]
        if l[t1] in M and l[t2] in M:
            for t, o in ((t1, t2), (t2, t1)):
                occ2.setdefault((l[t], sg[t]), []).append(l[o])
    best = max(occ2.items(), key=lambda kv: len(kv[1])) if occ2 else None
    if best is not None and len(best[1]) >= h:
        # (b)
        st.rule["b"] += 1
        (p, s), partners = best
        if p not in M:
            st.viol += 1
        if len(set(partners)) != len(partners):
            st.viol += 1
        # ordinary: literal true
        v2 = list(val); v2[p] = s
        if phase_step(inst, v2, par, st, ph, live, created, True):
            return True
        # costly: literal false
        v2 = list(val); v2[p] = 1 - s
        v3 = list(v2)
        if inst.propagate(v3):
            newly = sum(1 for q in M if val[q] == -1 and v3[q] != -1)
            if newly < h + 1 - 1e-9:
                st.viol += 1
        return phase_step(inst, v2, par, st, ph, live, created, True)
    # (c)
    occ3 = {}
    EM = 0
    for li in ter:
        l = inst.lines[li]; sg = inst.signs[li]
        if all(p in M for p in l):
            EM += 1
            for t in range(3):
                occ3.setdefault((l[t], sg[t]), []).append(tuple(l[o] for o in range(3) if o != t))
    if not occ3:
        st.rule["fallback"] += 1
        p = inst.lines[ter[0]][0]
        for bit in (1, 0):
            v2 = list(val); v2[p] = bit
            if phase_step(inst, v2, par, st, ph, live, created, True):
                return True
        return False
    st.rule["c"] += 1
    # invariant: rule (b) failed, so every literal is in < h binary clauses inside M
    if occ2 and max(len(v) for v in occ2.values()) >= h:
        st.viol += 1
    (p, s), pairs = max(occ3.items(), key=lambda kv: len(kv[1]))
    freeM = sum(1 for q in M if val[q] == -1)
    if len(pairs) < 3 * EM / (2 * freeM) - 1e-9:
        st.viol += 1
    flat = [q for pr in pairs for q in pr]
    if len(flat) != len(set(flat)):
        st.viol += 1                                 # marks must form a matching
    # ordinary
    v2 = list(val); v2[p] = s
    if phase_step(inst, v2, par, st, ph, live, created, True):
        return True
    # costly: the ternary clauses containing the literal become marked binary clauses
    v2 = list(val); v2[p] = 1 - s
    new_marks = live | frozenset(frozenset(pr) for pr in pairs)
    return phase_step(inst, v2, par, st, ph, new_marks, created + len(pairs), True)

def random_instance(k, planted):
    lines = make_lines(k)
    n = 2 ** k - 1
    if planted:
        w = [0] + [rng.randint(0, 1) for _ in range(n)]
        signs = []
        for l in lines:
            while True:
                sg = tuple(rng.randint(0, 1) for _ in range(3))
                if any(w[l[t]] == sg[t] for t in range(3)):
                    break
            signs.append(sg)
    else:
        signs = [tuple(rng.randint(0, 1) for _ in range(3)) for _ in lines]
    return Instance(k, signs)

GADGET_PATTERN = [2, 4, 5, 4, 5, 1, 3, 5, 4, 2, 4, 6, 4, 7, 1, 7, 6, 7, 2, 7,
                  1, 2, 5, 5, 2, 3, 6, 1, 3, 3, 4, 2, 4, 4, 4]

def near_gadget_instance():
    """k=4: the forcing gadget of Section 4 (unique model) with one to three clauses
    re-signed (one of them all-positive): instances with very few models
    (unsatisfiable ones are rare at k=4; they occur at k=5)."""
    pat = list(GADGET_PATTERN)
    pat[rng.randrange(35)] = 0            # an all-positive clause: kills the all-zero model
    for _ in range(rng.randint(0, 2)):
        pat[rng.randrange(35)] = rng.randrange(8)
    signs = [(1 - (p & 1), 1 - ((p >> 1) & 1), 1 - ((p >> 2) & 1)) for p in pat]
    return Instance(4, signs)

def run(k, trials, reference):
    bad = 0
    st = Stats()
    nsat = 0
    for tr in range(trials):
        if k == 4 and tr % 2 == 1:
            inst = near_gadget_instance()
        else:
            inst = random_instance(k, planted=(tr % 2 == 0))
        truth = reference(inst)
        nsat += truth
        if tr % 3 == 0:
            par = dict(B=rng.choice((1, 2, 4)), R0=1, eL=0.7, eU=1.01, eh=0.35)       # paper's exponents
        else:
            par = dict(B=rng.choice((0.5, 1, 2)), R0=rng.choice((1, 2)), eL=rng.choice((0.0, 0.2, 0.4)),
                       eU=rng.choice((0.3, 0.5, 1.01)), eh=rng.choice((0.0, 0.2, 0.35)))
        got = solve(inst, [-1] * (inst.n + 1), par, st)
        if got != truth:
            bad += 1
    print("     k=%d: %d instances (%d satisfiable); rule counts %s; invariant violations %d"
          % (k, trials, nsat, st.rule, st.viol))
    return trials, bad + st.viol

def report(name, n, bad):
    print(("PASS" if bad == 0 else "FAIL"), name, "- cases: %d, violations: %d" % (n, bad))
    return bad == 0

if __name__ == "__main__":
    ok = True
    ok &= report("S1/S2 k=3 vs exhaustive search", *run(3, 200, brute))
    ok &= report("S1/S2 k=4 vs exhaustive search", *run(4, 60, brute))
    ok &= report("S1/S2 k=5 vs independent DPLL", *run(5, 40, reference_dpll))
    print("ALL PASS" if ok else "SOME FAIL")
