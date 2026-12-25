# t12_pivot.py -- the pivot G^{ij} of the paper (toggle adjacency between vertices lying in
# different classes among N(i)\N[j], N(j)\N[i], N(i) cap N(j); then exchange the names of
# i and j) equals G*i*j*i (as labelled graphs).  All labelled graphs n <= 6,
# all edges ij.  Also: the multiset {N_l} is the same for G and G^{ij} (n <= 5).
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
        if adj[i] >> u & 1:
            b[u] ^= adj[i] & ~(1 << u)
    return b

def swap_names(adj, n, i, j):
    p = list(range(n)); p[i], p[j] = j, i
    b = [0] * n
    for u in range(n):
        for v in range(n):
            if adj[u] >> v & 1: b[p[u]] |= 1 << p[v]
    return b

def pivot(adj, n, i, j):
    bi, bj = 1 << i, 1 << j
    c1 = adj[i] & ~adj[j] & ~bj
    c2 = adj[j] & ~adj[i] & ~bi
    c3 = adj[i] & adj[j]
    b = list(adj)
    cls = [c1, c2, c3]
    for u in range(n):
        for a in range(3):
            if cls[a] >> u & 1:
                other = (c1 | c2 | c3) & ~cls[a]
                b[u] ^= other
    return swap_names(b, n, i, j)

def spectrum(adj, n):
    res = []
    par = [sum(((bin(adj[v] & S).count("1") & 1) << v) for v in range(n)) for S in range(1 << n)]
    for l in range(1 << n):
        res.append(sum(1 for S in range(1 << n) if (par[S] ^ l) & S == 0))
    return sorted(res)

out = []
for n in range(2, 7):
    bad = 0; tested = 0; badspec = 0
    for adj in all_graphs(n):
        sp = spectrum(adj, n) if n <= 5 else None
        for i in range(n):
            for j in range(n):
                if i != j and adj[i] >> j & 1:
                    P = pivot(adj, n, i, j)
                    Q = lc(lc(lc(adj, n, i), n, j), n, i)
                    tested += 1
                    if P != Q: bad += 1
                    if sp is not None and spectrum(P, n) != sp: badspec += 1
    out.append(f"n={n}: (G,i,j) tested={tested} pivot != G*i*j*i: {bad}; spectrum mismatches (n<=5): {badspec}")
    print(out[-1], flush=True)
open("/tmp/dt-H/tests/t12_pivot.out", "w").write("\n".join(out) + "\n")
