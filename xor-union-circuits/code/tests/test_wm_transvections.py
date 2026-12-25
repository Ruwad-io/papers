"""Proposition 11.11: the 3-CNFs F_m of Corollary 1.9 (whose model sets need exponentially many
nodes with unions, sums, resets, set-to-1 and translations) have circuits made of ONE singleton
leaf, m union nodes and unary nodes of the two elementary kinds
    x_i <- x_i + x_j   (i != j)          and        x_i <- x_i + 1 ,
at most m + (n-m)m(m+1)/2 of them, over F_2^n itself (no auxiliary coordinate).
We build F_m for small m with random codes E (as in test_sidon_cnf_and_wiremaps.py), build the circuit
literally, and check that it produces exactly Mod(F_m); we also check that the projection on
the output variables is a Sidon set of distance d >= 3, so that Theorem 1.8(b) applies to it.
"""
import random
from lib_wm import *
from wm_cnf_fm import build_cnf


def random_code(k, N, dmin, rng, tries=20000):
    def enc(G, x):
        y = 0; i = 0
        while x:
            if x & 1: y ^= G[i]
            x >>= 1; i += 1
        return y
    for _ in range(tries):
        G = [rng.randrange(1, 1 << N) for _ in range(k)]
        if min(popcount(enc(G, x)) for x in range(1, 1 << k)) >= dmin:
            return G, enc
    return None, enc


def elementary_circuit(words, m, n):
    """words[x] = model word for input x (bits 0..m-1 = x). Returns the list of node
    descriptions and the produced set, built from elementary operations only."""
    p0 = words[0]
    b = [words[1 << u] ^ p0 for u in range(m)]
    a = {(v, u): words[(1 << u) | (1 << v)] ^ words[1 << u] ^ words[1 << v] ^ p0
         for u in range(m) for v in range(u)}
    nodes = [('leaf', p0)]
    W = {p0}
    n_unary = 0
    for u in range(m):
        cur = set(W)
        # z-part updates first (they read y_v, v < u, which this step does not change)
        for i in range(m, n):
            if b[u] >> i & 1:
                cur = {x ^ (1 << i) for x in cur}; n_unary += 1; nodes.append(('flip', i))
            for v in range(u):
                if a[(v, u)] >> i & 1:
                    cur = {x ^ ((x >> v & 1) << i) for x in cur}; n_unary += 1
                    nodes.append(('cnot', i, v))
        # then y_u (bit u of b[u] is 1, bit u of a[(v,u)] is 0 since x is part of the word)
        assert b[u] >> u & 1 and all(not (a[(v, u)] >> u & 1) for v in range(u))
        assert all(not (a[(v, u)] >> v & 1) for v in range(u))
        cur = {x ^ (1 << u) for x in cur}; n_unary += 1; nodes.append(('flip', u))
        W = W | cur
        nodes.append(('union',))
    return nodes, frozenset(W), n_unary


rng = random.Random(5)
ok = True
for m, N, dmin in [(2, 8, 3), (3, 12, 4), (4, 20, 6), (5, 24, 6)]:
    G, enc = random_code(2 * m, N, dmin, rng)
    n, clauses, tvars, ev, gates, poly = build_cnf(m, G, N)
    models = [ev(x) for x in range(1 << m)]
    words = [sum(val[v] << v for v in range(n)) for val in models]
    Mod = frozenset(words)
    # sanity: these are all the models (each model is determined by x: Tseitin)
    assert all(all(any((val[abs(l) - 1] == 1) == (l > 0) for l in c) for c in clauses) for val in models)
    nodes, W, n_unary = elementary_circuit(words, m, n)
    T = frozenset(sum(val[v] << o for o, v in enumerate(tvars)) for val in models)
    d = min(min_distance(T), min_four_weight(T) if len(T) >= 4 else 10 ** 9)
    good = (W == Mod) and n_unary <= m + (n - m) * m * (m + 1) // 2 and is_sidon(T) and d >= 3
    ok &= good
    print(f"m={m}: n={n} variables, {len(clauses)} clauses; circuit with 1 leaf, {m} unions, "
          f"{n_unary} elementary unary nodes (bound m+(n-m)m(m+1)/2 = {m + (n - m) * m * (m + 1) // 2}) "
          f"produces Mod(F_m): {W == Mod}; projection on the {N} output variables is a Sidon "
          f"set of distance {d}")
print("PASS" if ok else "FAIL")
import sys as _sys
_sys.exit(0 if ok else 1)
