"""Tests of Section 5 (identities):
 (a) N(G,h) = sum_T 2^{-rho(T)} [h_T in im A[T,V-T]]  (rho = cut-rank)          -- Proposition 5.1
 (b) N(G,h) <= N(G,0) and sum_h N(G,h) = 3^n                                    -- Cor 5.2
 (c) Q(G;4) = sum_{R subset S} 2^{null((A+I_R)[S])} = 2^n N(G,0)   (Aigner-van der Holst closed form)
 (d) Q(G;x) >= 3^n for x = 3,4,5,6 and Q(G;3) = 3^n
 (e) average of e(G)=N(G,0) over all labelled graphs on n vertices = 2(3/2)^n - 1   (Theorem 5.3(c))
 (f) e(G) >= L(n) = sum_k C(n,k) 2^{-min(k,n-k)}
All labelled graphs on n <= 5 vertices; random graphs for n = 6..9 for (a),(b),(f)."""
import sys, random, math; sys.path.insert(0, '.')
from parity_lib import *
from fractions import Fraction

def nullity_sym(adj, S, R):
    verts = [v for v in range(len(adj)) if S >> v & 1]
    rows = []
    for v in verts:
        r = 0
        for k, w in enumerate(verts):
            if (adj[v] >> w & 1) or (v == w and R >> v & 1): r |= 1 << k
        rows.append(r)
    return len(verts) - rank_f2(rows)

def Q(adj, x):
    n = len(adj); tot = 0
    for S in range(1 << n):
        R = S
        while True:
            tot += Fraction(x - 2) ** nullity_sym(adj, S, R)
            if R == 0: break
            R = (R - 1) & S
    return tot

def Lbound(n): return sum(Fraction(math.comb(n, k), 2 ** min(k, n - k)) for k in range(n + 1))

def check_identity(adj):
    n = len(adj); full = (1 << n) - 1
    rho = [cut_rank(adj, T) for T in range(1 << n)]
    Ns = []
    for h in range(1 << n):
        rhs = sum(Fraction(1, 2 ** rho[T]) for T in range(1 << n) if in_image(adj, T, h & T))
        NN = N(adj, h); assert rhs == NN, (adj, h, rhs, NN); Ns.append(NN)
    assert max(Ns) == Ns[0] and sum(Ns) == 3 ** n
    assert Ns[0] >= Lbound(n)
    return Ns[0]

for n in range(1, 6):
    graphs = list(all_graphs(n)); tot_e = 0
    for adj in graphs:
        e = check_identity(adj); tot_e += e
        if n <= 4:
            assert Q(adj, 4) == 2 ** n * e
            assert Q(adj, 3) == 3 ** n
            for x in (5, 6): assert Q(adj, x) >= 3 ** n
    avg = Fraction(tot_e, len(graphs))
    assert avg == 2 * Fraction(3, 2) ** n - 1, (n, avg)
    print(f"PASS n={n}: (a),(b),(f) for all {len(graphs)} labelled graphs and all h; "
          f"{'(c),(d) checked; ' if n <= 4 else ''}average e(G) = {avg} = 2(3/2)^n - 1")
rng = random.Random(3)
for n in range(6, 10):
    for _ in range(4 if n < 9 else 2):
        adj = random_graph(n, rng.choice([0.3, 0.5, 0.7]), rng, no_iso=False); check_identity(adj)
    print(f"PASS n={n}: (a),(b),(f) on random graphs, all h")
adj = random_graph(5, 0.5, rng); print("example Q(G;4) =", Q(adj, 4), " 2^n e(G) =", 2 ** 5 * N(adj, 0))
print("ALL PASS t3")
