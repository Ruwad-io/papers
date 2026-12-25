"""Tests of Lemma 6.1 (local complementation acts on the 'Pauli patterns' coordinatewise) and
Theorem 6.2 (c(G,sigma) >= F(n) for every sigma in {X,Y,Z}^n when G has no isolated vertex).
Pattern of v at vertex k: (v_k, (Av)_k) in {I=(0,0), X=(1,0), Z=(0,1), Y=(1,1)}.
c(G,sigma) = #{v : pattern_k(v) != sigma_k for all k}."""
import sys; sys.path.insert(0, '.')
from parity_lib import *
import itertools
SYM = {(0, 0): 'I', (1, 0): 'X', (0, 1): 'Z', (1, 1): 'Y'}

def code(adj):
    n = len(adj)
    return {tuple(SYM[(v >> k & 1, Avec(adj, v) >> k & 1)] for k in range(n)) for v in range(1 << n)}

def lc(adj, i):
    a = adj[i]; new = list(adj)
    for v in range(len(adj)):
        if a >> v & 1: new[v] ^= a & ~(1 << v)
    return new

AT_I = {'I': 'I', 'X': 'X', 'Z': 'Y', 'Y': 'Z'}       # at the vertex i
AT_NB = {'I': 'I', 'Z': 'Z', 'X': 'Y', 'Y': 'X'}      # at neighbours of i

def perm(word, adj, i):
    return tuple(AT_I[s] if k == i else (AT_NB[s] if adj[i] >> k & 1 else s) for k, s in enumerate(word))

def c(cw, sigma): return sum(1 for w in cw if all(w[k] != sigma[k] for k in range(len(sigma))))

for n in range(1, 6):
    cnt = 0
    for adj in all_graphs(n):
        C = code(adj)
        for i in range(n):
            C2 = code(lc(adj, i))
            assert {perm(w, adj, i) for w in C} == C2
            cnt += 1
        if all(adj):
            m = min(c(C, s) for s in itertools.product('XYZ', repeat=n))
            assert m >= F(n)
            mxy = min(c(C, s) for s in itertools.product('XY', repeat=n))
            assert m == mxy
            # sigma in {X,Y}^n  <->  N(G,h) with h_k = [sigma_k = X]
            for s in itertools.product('XY', repeat=n):
                h = sum(1 << k for k in range(n) if s[k] == 'X')
                assert c(C, s) == N(adj, h)
    print(f"PASS n={n}: LC acts coordinatewise ({cnt} (graph,vertex) pairs); c(G,sigma) >= F(n) for all sigma; min over XYZ = min over XY")
print("ALL PASS t4")
