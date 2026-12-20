"""Test of Theorem 1.1 (bound) and Theorem 4.1 (recursive characterisation of equality).
For every graph without isolated vertices produced by geng (n <= 6 all graphs, n = 7 all graphs,
every bias h), compare  N(G,h) == F(n)  with the recursive predicate EXT of Theorem 4.1,
and check N(G,h) >= F(n)."""
import os, shutil
import sys, subprocess; sys.path.insert(0, '.')
from parity_lib import *
import networkx as nx

def strip_isolated(adj, h):
    keep = [v for v in range(len(adj)) if adj[v]]
    iso = [v for v in range(len(adj)) if not adj[v]]
    u = sum(1 for v in iso if not (h >> v & 1))
    return induced(adj, keep), sum(1 << k for k, v in enumerate(keep) if h >> v & 1), len(iso), u

def EXT(adj, h, every=False):
    n = len(adj)
    assert all(adj)
    if n == 0: return True
    pr = reducible_pair(adj, h)
    if pr:
        i, j, kind = pr
        res = None
        ch = pair_children(adj, h, i, j, kind)
        (cadj, h1, *_), (_, h2, *_) = ch
        g1, hh1, b, u = strip_isolated(cadj, h1)
        g2, hh2, b2, u2 = strip_isolated(cadj, h2)
        assert b == b2 and u + u2 == b
        c = n - 2 - b
        if 2 ** u + 2 ** (b - u) != 2 * F(b): return False
        if F(b) * F(c) != F(b + c): return False
        return EXT(g1, hh1) and EXT(g2, hh2)
    if n % 2 == 0: return False
    for i in ([0] if not every else range(n)):
        js = [(adj[i] & -adj[i]).bit_length() - 1] if not every else [j for j in range(n) if adj[i] >> j & 1]
        brs = [branch_X(adj, h, i), branch_D(adj, h, i)] + [branch_Y(adj, h, i, j) for j in js]
        for (cadj, chh, *_ ) in brs:
            if not all(cadj): return False
            if not EXT(cadj, chh): return False
    return True

geng = os.environ.get('GENG') or shutil.which('geng') or shutil.which('nauty-geng')
for n in range(2, 8):
    out = subprocess.run([geng, '-q', str(n), '-d1'], capture_output=True, text=True).stdout.split()
    ext_pairs = 0; ext_graphs = 0; tot = 0
    for g6 in out:
        G = nx.from_graph6_bytes(g6.encode())
        adj = [0] * n
        for a, b in G.edges(): adj[a] |= 1 << b; adj[b] |= 1 << a
        any_ext = False
        for h in range(1 << n):
            NN = N(adj, h); tot += 1
            assert NN >= F(n), (g6, h)
            e = EXT(adj, h)
            assert e == (NN == F(n)), (g6, h, NN, e)
            if e:
                ext_pairs += 1; any_ext = True
                if n <= 6: assert EXT(adj, h, every=True)
        ext_graphs += any_ext
    print(f"PASS n={n}: {len(out)} graphs, {tot} (G,h) pairs; bound holds; EXT == (N==F(n)) for all; "
          f"extremal graphs {ext_graphs}, extremal (G,h) pairs {ext_pairs}")
print("ALL PASS t2")
