#!/usr/bin/env python3
"""Tests for the padding reductions of Section 3.2 and Proposition 3.6(c).

  P1  3-SAT -> simple signed NAE-3-SAT (Lemma 3.3): equisatisfiable, every
      clause on three distinct variables, at most one clause per triple,
      m' = N + M + 1 variables and 2M clauses.
  P2  NAE padding (Lemma 3.4): core on m variables + f new variables;
      the padded instance is satisfiable iff the core is; the number of
      missing triples is  f*C(m,2) + C(m,3) - #core clauses  <= N m^2 / 2.
  P3  3-CSP padding (Proposition 3.6(c)): all triples meeting the new
      variables get a clause containing a negative new literal; only core
      triples are missing; equisatisfiable.
All by exhaustive search on small random instances.
Standalone: python3 test_padding.py
"""
import itertools, math, random

rng = random.Random(7)

def sat_cnf(clauses, n):
    for w in itertools.product((0, 1), repeat=n):
        if all(any(w[v] == s for v, s in cl) for cl in clauses):
            return True
    return False

def nae_ok(inst, w):
    for tri, s in inst.items():
        v = [w[x] ^ b for x, b in zip(tri, s)]
        if v[0] == v[1] == v[2]:
            return False
    return True

def sat_nae(inst, n):
    return any(nae_ok(inst, w) for w in itertools.product((0, 1), repeat=n))

def random_3cnf(N, M):
    """clauses on 3 distinct variables; literal (v, s) is true iff x_v == s."""
    cls = []
    for _ in range(M):
        vs = rng.sample(range(N), 3)
        cls.append(tuple((v, rng.randint(0, 1)) for v in vs))
    return cls

def sat3_to_nae(cls, N):
    """NAE(l1,l2,w_c) and NAE(not w_c, l3, z): variables 0..N-1, z=N, w_c=N+1+c.
    Signed NAE clause stored as triple(sorted vars) -> signs, where the clause
    forbids x = signs and x = complement on the triple; literal (v,s) (true iff
    x_v == s) contributes sign s' with literal value x_v XOR (1-s)... we simply
    store sign = 1 - s so that literal value = x_v XOR sign XOR ... (see below)."""
    inst = {}
    z = N
    def add(lits):
        # lits: list of (var, s) with literal value [x_var == s]; NAE of the three values.
        # all literal values equal 1 iff x_var = s for all; equal 0 iff x_var = 1-s for all.
        lits = sorted(lits)
        tri = tuple(v for v, _ in lits)
        assert len(set(tri)) == 3, "repeated variable"
        assert tri not in inst, "two clauses on one triple"
        inst[tri] = tuple(s for _, s in lits)   # forbidden words: s and complement
    for c, (l1, l2, l3) in enumerate(cls):
        w = N + 1 + c
        add([l1, l2, (w, 1)])
        add([(w, 0), l3, (z, 1)])
    return inst, N + 1 + len(cls)

def nae_ok_words(inst, w):
    for tri, s in inst.items():
        val = tuple(w[v] for v in tri)
        if val == s or val == tuple(1 - b for b in s):
            return False
    return True

def sat_nae_words(inst, n):
    return any(nae_ok_words(inst, w) for w in itertools.product((0, 1), repeat=n))

def test_P1(trials=60):
    bad = 0
    nsat = 0
    for tr in range(trials):
        N = rng.randint(3, 4)
        if tr % 2 == 0:
            M = rng.randint(1, 7)
            cls = random_3cnf(N, M)
        else:
            # unsatisfiable source: all 8 sign patterns on one triple (+ maybe one more clause)
            vs = rng.sample(range(N), 3)
            cls = [tuple(zip(vs, s)) for s in itertools.product((0, 1), repeat=3)]
            if rng.random() < 0.5:
                cls.pop(rng.randrange(8))      # 7 patterns: satisfiable again
            rng.shuffle(cls)
        M = len(cls)
        inst, n2 = sat3_to_nae(cls, N)
        if n2 != N + M + 1 or len(inst) != 2 * M:
            bad += 1
        a = sat_cnf(cls, N)
        nsat += a
        if a != sat_nae_words(inst, n2):
            bad += 1
    print("     P1 mix: %d satisfiable, %d unsatisfiable sources" % (nsat, trials - nsat))
    return trials, bad

def random_core(m, pmiss):
    inst = {}
    for t in itertools.combinations(range(m), 3):
        if rng.random() >= pmiss:
            inst[t] = tuple(rng.randint(0, 1) for _ in range(3))
    return inst

def pad_nae(core, m, f):
    """new variables m..m+f-1.  Triples with >= 2 new variables: forbidden words
    chosen so that two NEW variables get opposite forbidden bits (so that the
    all-zero setting of the new variables violates nothing)."""
    N = m + f
    inst = dict(core)
    for t in itertools.combinations(range(N), 3):
        new = [v for v in t if v >= m]
        if len(new) >= 2:
            s = [0, 0, 0]
            s[t.index(new[0])] = 0
            s[t.index(new[1])] = 1
            inst[t] = tuple(s)
    return inst, N

def test_P2(trials=120):
    bad = 0
    nsat = 0
    for _ in range(trials):
        m = rng.randint(3, 6)
        f = rng.randint(2, 5)
        core = random_core(m, rng.choice((0.0, 0.2, 0.5)))
        inst, N = pad_nae(core, m, f)
        q = math.comb(N, 3) - len(inst)
        if q != f * math.comb(m, 2) + math.comb(m, 3) - len(core):
            bad += 1
        if q > N * m * m / 2:
            bad += 1
        a = sat_nae_words(core, m)
        nsat += a
        if a != sat_nae_words(inst, N):
            bad += 1
    print("     P2 mix: %d satisfiable, %d unsatisfiable cores" % (nsat, trials - nsat))
    return trials, bad

def test_P3(trials=120):
    bad = 0
    nsat = 0
    for _ in range(trials):
        m = rng.randint(3, 6)
        f = rng.randint(1, 4)
        N = m + f
        core = {}
        dens = rng.choice((0.5, 1.0))
        for t in itertools.combinations(range(m), 3):
            if rng.random() < dens:
                # one forbidden word (a 3-clause), or several (a general predicate)
                core[t] = {tuple(rng.randint(0, 1) for _ in range(3)) for _ in range(rng.choice((1, 1, 3)))}
        inst = dict(core)
        for t in itertools.combinations(range(N), 3):
            new = [v for v in t if v >= m]
            if new:
                # clause containing the literal "not y" for the first new variable y,
                # other literals positive: forbidden word has y=1, others 0.
                inst[t] = {tuple(1 if v == new[0] else 0 for v in t)}
        q = math.comb(N, 3) - len(inst)
        if q != math.comb(m, 3) - len(core):
            bad += 1
        def sat(I, n):
            return any(all(tuple(w[v] for v in t) not in fb for t, fb in I.items())
                       for w in itertools.product((0, 1), repeat=n))
        a = sat(core, m)
        nsat += a
        if a != sat(inst, N):
            bad += 1
    print("     P3 mix: %d satisfiable, %d unsatisfiable cores" % (nsat, trials - nsat))
    return trials, bad

def report(name, res):
    n, bad = res
    print(("PASS" if bad == 0 else "FAIL"), name, "- cases: %d, violations: %d" % (n, bad))
    return bad == 0

if __name__ == "__main__":
    ok = True
    ok &= report("P1 3-SAT -> simple NAE-3-SAT", test_P1())
    ok &= report("P2 NAE padding: equisatisfiable, missing count", test_P2())
    ok &= report("P3 3-CSP padding: equisatisfiable, missing count", test_P3())
    print("ALL PASS" if ok else "SOME FAIL")
