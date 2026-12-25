# Exploration: graphs without isolated vertices whose number of odd induced
# subgraphs (l == 1, empty set included) equals F(n); labelled exhaustive n <= 6.
import itertools

def F(n):
    if n == 0: return 1
    return 2 ** (n // 2) if n % 2 == 0 else 3 * 2 ** ((n - 3) // 2)

def graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for m in range(1 << len(pairs)):
        adj = [0] * n
        for b, (u, v) in enumerate(pairs):
            if m >> b & 1:
                adj[u] |= 1 << v; adj[v] |= 1 << u
        if all(adj):
            yield adj

def N1(adj, n):
    c = 0
    for S in range(1 << n):
        ok = True
        for v in range(n):
            if S >> v & 1 and bin(adj[v] & S).count("1") % 2 == 0:
                ok = False; break
        c += ok
    return c

def canon(adj, n):
    best = None
    for p in itertools.permutations(range(n)):
        key = tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1))
        if best is None or key < best: best = key
    return best

def is_corona(adj, n):
    deg = [bin(a).count("1") for a in adj]
    for v in range(n):
        if deg[v] >= 2:
            if sum(1 for u in range(n) if adj[v] >> u & 1 and deg[u] == 1) != 1:
                return False
    return True

for n in range(2, 7):
    ext = {}
    tot = 0
    for adj in graphs(n):
        tot += 1
        if N1(adj, n) == F(n):
            ext[canon(adj, n)] = (sorted(bin(a).count("1") for a in adj), is_corona(adj, n))
    print("n", n, "labelled graphs", tot, "extremal iso classes for l=1:", len(ext))
    for k, v in sorted(ext.items(), key=lambda t: len(t[0])):
        print("   edges", list(k), "deg", v[0], "corona" if v[1] else "")
