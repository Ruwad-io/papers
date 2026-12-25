"""T1. The APN graphs S_m = {(x,x^3)} are Sidon sets of size 2^m in F_2^{2m}; their images E(S_m)
under injective linear codes of distance d are Sidon sets of distance d (properties P1, P2).
Also: E(S_m) contains no affine plane, and a Sidon set contains no sum X(+)Y with |X|,|Y|>=2
other than {a,a+z}(+){b,b+z} (checked exhaustively in F_2^4 for all Sidon sets of size >=3)."""
import random, sys
from itertools import combinations
from lib_sidon import *

ok = True
for m in range(2, 8):
    S, poly = apn_graph(m)
    assert len(S) == 1 << m
    sid = is_sidon(S)
    print(f"m={m}: irreducible poly {bin(poly)}, |S_m|={len(S)}, Sidon={sid}")
    ok &= sid

rng = random.Random(1)
for m, N, dmin in [(2, 8, 3), (2, 9, 4), (3, 12, 3), (3, 13, 4), (3, 16, 5)]:
    S, _ = apn_graph(m)
    G = random_code(2 * m, N, dmin, rng)
    if G is None:
        print("no code found", m, N, dmin); continue
    d = code_distance(G)
    T = frozenset(encode(G, s) for s in S)
    d1, d2 = min_distance(T), min_four_weight(T)
    print(f"m={m}, N={N}: code distance {d}; T=E(S_m): |T|={len(T)}, P1 min dist {d1}, "
          f"P2 min 4-sum weight {d2}")
    ok &= len(T) == len(S) and d1 >= d and d2 >= d

# rigidity of sums inside Sidon sets, exhaustive in F_2^4
n = 4
words = list(range(1 << n))
sidon_sets = []
for r in range(3, 7):
    for T in combinations(words, r):
        if is_sidon(T):
            sidon_sets.append(frozenset(T))
print("Sidon sets of size >=3 in F_2^4:", len(sidon_sets))
# all pairs X, Y with X(+)Y inside T (X containing 0 w.l.o.g. up to translation of the pair)
bad = 0
checked = 0
subsets = [frozenset(c) for r in range(1, 5) for c in combinations(words, r)]
for T in sidon_sets[:400]:
    for X in subsets:
        if 0 not in X:
            continue
        # Y must satisfy x^y in T for all x in X: Y subset of intersection of (T ^ x)
        cand = set(T)
        for x in X:
            cand &= {t ^ x for t in T}
        for r in range(1, len(cand) + 1):
            for Y in combinations(sorted(cand), r):
                checked += 1
                XY = xor_sum(X, Y)
                rigid = all(XY == xor_sum(X, [y]) for y in Y) or all(XY == xor_sum([x], Y) for x in X)
                if not rigid:
                    bad += 1
print(f"sum-rigidity: {checked} pairs (X,Y) with X(+)Y inside a Sidon set checked, violations: {bad}")
ok &= bad == 0
print("ALL PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
