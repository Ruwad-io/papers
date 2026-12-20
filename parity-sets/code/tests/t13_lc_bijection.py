# t13_lc_bijection.py -- the explicit involution  x -> x + (a.x + l_i + 1) e_i
# maps S_l(G*i) onto S_{l + l_i a}(G)   (a = indicator of N(i)).
# All labelled graphs n <= 5, all i, all l: image of the solution set is compared as a set.
import itertools
def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for m in range(1 << len(pairs)):
        adj = [0] * n
        for b, (u, v) in enumerate(pairs):
            if m >> b & 1:
                adj[u] |= 1 << v; adj[v] |= 1 << u
        yield adj
def lc(adj, n, i):
    b = list(adj)
    for u in range(n):
        if adj[i] >> u & 1: b[u] ^= adj[i] & ~(1 << u)
    return b
def par(x): return bin(x).count("1") & 1
def sols(adj, n, l):
    return {S for S in range(1 << n) if all(not (S >> v & 1) or par(adj[v] & S) == (l >> v & 1) for v in range(n))}
out = []
for n in range(1, 6):
    bad = 0; tested = 0
    for adj in all_graphs(n):
        for i in range(n):
            B = lc(adj, n, i)
            for l in range(1 << n):
                li = l >> i & 1
                img = {S ^ ((1 << i) if par(adj[i] & S) == li else 0) for S in sols(B, n, l)}
                tested += 1
                if img != sols(adj, n, l ^ (adj[i] if li else 0)): bad += 1
    out.append(f"n={n}: (G,i,l) tested={tested} failures={bad}")
    print(out[-1], flush=True)
open("/tmp/dt-H/tests/t13_lc_bijection.out", "w").write("\n".join(out) + "\n")
