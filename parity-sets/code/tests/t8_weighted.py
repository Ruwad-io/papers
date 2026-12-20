"""Exploration for Question 8.3 (weighted count M_{l,x}(G) = sum over admissible S of x^{|S|}):
minimum over graphs without isolated vertices (geng, n <= 7) and all labellings, compared with the
perfect-matching value m_x(n) = (1+min(x,x^2))^{n/2} (n even)."""
import os, shutil
import sys, subprocess; sys.path.insert(0, '.')
from parity_lib import *
import networkx as nx
xs = [0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]
for n in range(2, 8):
    gs = subprocess.run([os.environ.get('GENG') or shutil.which('geng') or shutil.which('nauty-geng'), '-q', str(n), '-d1'], capture_output=True, text=True).stdout.split()
    best = {x: (float('inf'), None) for x in xs}
    for g6 in gs:
        G = nx.from_graph6_bytes(g6.encode()); adj = [0] * n
        for a, b in G.edges(): adj[a] |= 1 << b; adj[b] |= 1 << a
        A = [Avec(adj, s) for s in range(1 << n)]
        for h in range(1 << n):
            sizes = [popc(s) for s in range(1 << n) if ((A[s] ^ h) & s) == 0]
            for x in xs:
                M = sum(x ** k for k in sizes)
                if M < best[x][0] - 1e-12: best[x] = (M, (g6, h))
    line = []
    for x in xs:
        mm = (1 + min(x, x * x)) ** (n / 2) if n % 2 == 0 else None
        line.append(f"x={x}: min={best[x][0]:.4f}" + (f" match={mm:.4f}" if mm else "") + f" [{best[x][1][0]},h={best[x][1][1]:b}]")
    print(f"n={n}: " + " | ".join(line))
