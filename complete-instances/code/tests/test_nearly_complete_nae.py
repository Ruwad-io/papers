#!/usr/bin/env python3
"""Tests for Section 3 (nearly complete NAE-3-SAT and Boolean 3-CSPs).

Checked by brute force on small random instances:
  T1  Pajor's inequality: |F| <= number of sets shattered by F.
  T2  Pivot algorithm (Algorithm 1) decides signed NAE-3-SAT with missing
      triples exactly like exhaustive search, and at every level the number
      of surviving prefixes is <= cl(M_p[prefix]) <= cl(M_p) <= 1+(n-1)2^d.
  T3  sum over pivots of |E(M_p)| = 3q; best pivot has degeneracy
      d <= sqrt(6q/n).
  T4  complete instances (q=0): at most j+1 prefixes on j non-pivot variables,
      and the order-type signing attains it.
  T5  general Boolean 3-CSP with missing triples: number of models
      <= number of sets all of whose triples are missing (cliques of the
      missing 3-graph, including all sets of size <= 2).
  T6  clique-counting bounds: graph with e edges has <= 1+v*2^sqrt(2e)
      cliques; 3-graph with q edges has <= 2^(3 q^(1/3)) + 6 q^(5/3) 2^(sqrt(2) q^(1/3))
      cliques of size >= 3.
Standalone: python3 test_nearly_complete_nae.py   (about a minute)
"""
import itertools, math, random

rng = random.Random(20261217)

# ---------------------------------------------------------------- T1
def shattered_sets(F, n):
    cnt = 0
    for r in range(n + 1):
        for S in itertools.combinations(range(n), r):
            proj = {tuple(w[i] for i in S) for w in F}
            if len(proj) == 2 ** r:
                cnt += 1
    return cnt

def test_pajor(trials=300):
    bad = 0
    for _ in range(trials):
        n = rng.randint(1, 6)
        allw = list(itertools.product((0, 1), repeat=n))
        F = [w for w in allw if rng.random() < rng.choice((0.1, 0.3, 0.6))]
        if len(F) > shattered_sets(F, n):
            bad += 1
    return trials, bad

# ---------------------------------------------------------------- instances
def random_nae_instance(n, pmiss):
    """dict triple -> signs (s_i,s_j,s_k); clause NAE(x_i^s_i, x_j^s_j, x_k^s_k)
    forbids x=(s) and x=(1-s) on the triple."""
    inst = {}
    for t in itertools.combinations(range(n), 3):
        if rng.random() >= pmiss:
            inst[t] = tuple(rng.randint(0, 1) for _ in range(3))
    return inst

def nae_ok(inst, w):
    for (i, j, k), (a, b, c) in inst.items():
        v = (w[i] ^ a, w[j] ^ b, w[k] ^ c)
        if v[0] == v[1] == v[2]:
            return False
    return True

def brute_nae(inst, n):
    return [w for w in itertools.product((0, 1), repeat=n) if nae_ok(inst, w)]

def link_graph(inst, n, p):
    """missing graph M_p: pairs {i,j} (i,j != p) with no clause on {p,i,j}."""
    E = set()
    for i, j in itertools.combinations([v for v in range(n) if v != p], 2):
        if tuple(sorted((p, i, j))) not in inst:
            E.add((i, j))
    return E

def count_cliques(vertices, E):
    vs = list(vertices)
    adj = {v: set() for v in vs}
    for a, b in E:
        if a in adj and b in adj:
            adj[a].add(b); adj[b].add(a)
    def rec(cands):
        total = 1
        cands = list(cands)
        for idx, v in enumerate(cands):
            total += rec([u for u in cands[idx + 1:] if u in adj[v]])
        return total
    return rec(vs)

def degeneracy(vertices, E):
    vs = set(vertices)
    adj = {v: set() for v in vs}
    for a, b in E:
        adj[a].add(b); adj[b].add(a)
    d = 0
    while vs:
        v = min(vs, key=lambda u: len(adj[u]))
        d = max(d, len(adj[v]))
        for u in adj[v]:
            adj[u].discard(v)
        vs.remove(v)
    return d

def pivot_algorithm(inst, n, p):
    """Returns (satisfiable?, list of level sizes, order)."""
    # forbidden pair patterns under x_p = 0
    forb = {}
    for (i, j, k), s in inst.items():
        if p in (i, j, k):
            tri = (i, j, k)
            pos = tri.index(p)
            # forbidden words: s and complement; keep the one with value 0 at p
            word = s if s[pos] == 0 else tuple(1 - b for b in s)
            others = [(tri[t], word[t]) for t in range(3) if t != pos]
            forb[(others[0][0], others[1][0])] = (others[0][1], others[1][1])
    order = [v for v in range(n) if v != p]
    prefixes = [dict()]
    sizes = []
    for idx, v in enumerate(order):
        new = []
        for pre in prefixes:
            for bit in (0, 1):
                ok = True
                for u in order[:idx]:
                    key = (min(u, v), max(u, v))
                    if key in forb:
                        fu, fv = forb[key]
                        val = (pre[key[0]] if key[0] != v else bit, pre[key[1]] if key[1] != v else bit)
                        if val == (fu, fv):
                            ok = False
                            break
                if ok:
                    q = dict(pre); q[v] = bit
                    new.append(q)
        prefixes = new
        sizes.append(len(prefixes))
    sat = False
    for pre in prefixes:
        w = [0] * n
        for v, b in pre.items():
            w[v] = b
        if nae_ok(inst, w):
            sat = True
            break
    return sat, sizes, order

def test_pivot(trials=250):
    bad = 0
    checks = 0
    for _ in range(trials):
        n = rng.randint(4, 9)
        inst = random_nae_instance(n, rng.choice((0.0, 0.05, 0.2, 0.5)))
        q = math.comb(n, 3) - len(inst)
        truth = len(brute_nae(inst, n)) > 0
        tot_edges = 0
        best = None
        for p in range(n):
            E = link_graph(inst, n, p)
            tot_edges += len(E)
            if best is None or len(E) < best[1]:
                best = (p, len(E), E)
            sat, sizes, order = pivot_algorithm(inst, n, p)
            checks += 1
            if sat != truth:
                bad += 1
            d = degeneracy(order, E)
            cl_all = count_cliques(order, E)
            if cl_all > 1 + (n - 1) * 2 ** d:
                bad += 1
            for idx, sz in enumerate(sizes):
                cl = count_cliques(order[:idx + 1], E)
                if sz > cl or cl > cl_all:
                    bad += 1
        if tot_edges != 3 * q:
            bad += 1
        p, e, E = best
        d = degeneracy([v for v in range(n) if v != p], E)
        if d > math.sqrt(6 * q / n) + 1e-9:
            bad += 1
    return checks, bad

def test_complete(trials=40):
    bad = 0
    for _ in range(trials):
        n = rng.randint(4, 10)
        inst = random_nae_instance(n, 0.0)
        for p in range(n):
            sat, sizes, order = pivot_algorithm(inst, n, p)
            for idx, sz in enumerate(sizes):
                if sz > idx + 2:
                    bad += 1
    # extremal signing NAE(x_i, not x_j, x_k), i<j<k : with x_0 = 0 exactly n words
    for n in range(4, 11):
        inst = {t: (0, 1, 0) for t in itertools.combinations(range(n), 3)}
        sat, sizes, order = pivot_algorithm(inst, n, 0)
        models0 = [w for w in brute_nae(inst, n) if w[0] == 0]
        if sizes[-1] != n or len(models0) != n:
            bad += 1
    return trials + 7, bad

# ---------------------------------------------------------------- T5 / T6
def cliques3(n, missing):
    """number of subsets S of range(n) all of whose 3-subsets are in `missing`
    (all sets of size <= 2 count)."""
    cnt = 0
    big = 0
    for r in range(n + 1):
        for S in itertools.combinations(range(n), r):
            if all(t in missing for t in itertools.combinations(S, 3)):
                cnt += 1
                if r >= 3:
                    big += 1
    return cnt, big

def test_general_csp(trials=150):
    bad = 0
    for _ in range(trials):
        n = rng.randint(3, 8)
        cons = {}
        missing = set()
        for t in itertools.combinations(range(n), 3):
            if rng.random() < rng.choice((0.0, 0.1, 0.4)):
                missing.add(t)
            else:
                # arbitrary nontrivial predicate: nonempty set of forbidden words
                words = list(itertools.product((0, 1), repeat=3))
                fb = {w for w in words if rng.random() < 0.3}
                if not fb:
                    fb = {rng.choice(words)}
                cons[t] = fb
        models = 0
        for w in itertools.product((0, 1), repeat=n):
            if all((w[i], w[j], w[k]) not in fb for (i, j, k), fb in cons.items()):
                models += 1
        cl, big = cliques3(n, missing)
        q = len(missing)
        if models > cl:
            bad += 1
        if q >= 1:
            bound = 2 ** (3 * q ** (1 / 3)) + 6 * q ** (5 / 3) * 2 ** (math.sqrt(2) * q ** (1 / 3))
            if big > bound:
                bad += 1
    return trials, bad

def test_graph_cliques(trials=300):
    bad = 0
    for _ in range(trials):
        n = rng.randint(1, 11)
        E = {e for e in itertools.combinations(range(n), 2) if rng.random() < rng.choice((0.1, 0.5, 0.9))}
        cl = count_cliques(range(n), E)
        d = degeneracy(range(n), E)
        if d * (d + 1) / 2 > len(E) + 1e-9:
            bad += 1
        if cl > 1 + n * 2 ** d or cl > 1 + n * 2 ** math.sqrt(2 * len(E)):
            bad += 1
    return trials, bad

def report(name, res):
    n, bad = res
    print(("PASS" if bad == 0 else "FAIL"), name, "- cases: %d, violations: %d" % (n, bad))
    return bad == 0

if __name__ == "__main__":
    ok = True
    ok &= report("T1 Pajor inequality", test_pajor())
    ok &= report("T2/T3 pivot algorithm vs brute force, clique and degeneracy bounds", test_pivot())
    ok &= report("T4 complete instances: at most j+1 prefixes, extremal signing", test_complete())
    ok &= report("T5 Boolean 3-CSP: #models <= #cliques of missing 3-graph; 3-clique bound", test_general_csp())
    ok &= report("T6 clique count of graphs via degeneracy", test_graph_cliques())
    print("ALL PASS" if ok else "SOME FAIL")
