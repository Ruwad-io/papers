"""Hardness side: gadgets, rigidity tables, exact spectral certificates, reduction identity.

(1) K5+satellite: table, threshold T_B = 2.09823273..., exact certificate at T = 2.098233, L = 45.
(2) K4-relay gadget (10 vertices, found by exhaustive search): table and T_B = 2.0942720...
(3) K6-relay ladder gadgets: rigidity by brute force for k = 1, 2, 3; thresholds for k <= 12;
    exact certificate at T = 2.0852 for k = 7 and L = 61.
(4) The reduction identity c(H) = n c0 + c(G) on small cubic graphs, through the port tables
    (cost of an odd path between ports = [equal colours]).
(5) Whole graphs H: numerical lambda_min(H) for K4, K33, Petersen sources.
"""
from fractions import Fraction
from itertools import combinations, product
import numpy as np
import networkx as nx
from lib import (cost_table, is_rigid, adjacency, block_certificate, threshold_float,
                 k5_satellite, k6_ladder_gadget, k4_ladder_gadget, b_L)


def check_gadget(name, n, edges, ports, expect_T=None, brute=True):
    if brute:
        tab = cost_table(n, edges, ports)
        assert is_rigid(tab), (name, tab)
        c0 = int(tab.min())
        assert all(int(t) >= c0 + 1 for i, t in enumerate(tab) if i not in (0, 7))
    else:
        tab, c0 = None, None
    A = adjacency(n, edges)
    T = threshold_float(A, ports)
    deg = max(sum(1 for e in edges if v in e) + (1 if v in ports else 0) for v in range(n))
    print(f"{name}: n={n}, table={None if tab is None else tab.tolist()}, T_B={T:.9f}, max degree in H={deg}")
    if expect_T is not None:
        assert abs(T - expect_T) < 1e-7
    return A, T, c0


def build_H(G, n, edges, ports, L):
    """Replace every vertex of cubic G by the gadget and every edge by a path of length L."""
    H = nx.Graph()
    inc = {v: 0 for v in G}
    for v in G:
        for (a, b) in edges:
            H.add_edge((v, a), (v, b))
    for (u, v) in G.edges():
        pu = (u, ports[inc[u]])
        pv = (v, ports[inc[v]])
        inc[u] += 1
        inc[v] += 1
        prev = pu
        for t in range(1, L):
            cur = ('p', u, v, t)
            H.add_edge(prev, cur)
            prev = cur
        H.add_edge(prev, pv)
    return H


def compressed_identity(G, tab):
    """min over port colours of sum of gadget tables + [equal] per edge, vs n c0 + c(G)."""
    Gl = nx.convert_node_labels_to_integers(G)
    n = Gl.number_of_nodes()
    inc = {v: [] for v in Gl}
    E = list(Gl.edges())
    for j, (u, v) in enumerate(E):
        inc[u].append(2 * j)
        inc[v].append(2 * j + 1)
    best = None
    for bits in product((0, 1), repeat=2 * len(E)):
        c = sum(bits[2 * j] == bits[2 * j + 1] for j in range(len(E)))
        c += sum(int(tab[bits[r[0]] + 2 * bits[r[1]] + 4 * bits[r[2]]]) for r in inc.values())
        best = c if best is None else min(best, c)
    cG = min(sum(x[u] == x[v] for u, v in E) for x in product((0, 1), repeat=n))
    return best, cG


def main():
    # (1)
    n, e, P = k5_satellite()
    A, T, c0 = check_gadget("K5+satellite", n, e, P, 2.0982327305)
    ok, piv, b = block_certificate(A, P, Fraction(2098233, 10**6), 45)
    assert ok
    print(f"  exact certificate T=2.098233, L=45: PD, smallest LDL pivot={float(piv):.3e}, b_L={float(b):.9f}")
    tab = cost_table(n, e, P)
    for G in (nx.complete_graph(4), nx.complete_bipartite_graph(3, 3), nx.circular_ladder_graph(3)):
        best, cG = compressed_identity(G, tab)
        assert best == G.number_of_nodes() * c0 + cG
    print("  reduction identity c(H) = n c0 + c(G) on K4, K33, prism: OK")
    # (2)
    n, e, P = k4_ladder_gadget(1)
    check_gadget("K5+satellite with one K4 relay (10 vertices)", n, e, P, 2.0942719906)
    # (3)
    Ts = []
    for k in range(1, 13):
        n, e, P = k6_ladder_gadget(k)
        A, T, c0 = check_gadget(f"K6 ladder k={k}", n, e, P, brute=(k <= 3))
        if k <= 3:
            assert c0 == 4 + 6 * k
        Ts.append(T)
    assert all(Ts[i] > Ts[i + 1] for i in range(len(Ts) - 1))
    n, e, P = k6_ladder_gadget(7)
    A = adjacency(n, e)
    ok, piv, b = block_certificate(A, P, Fraction(20852, 10**4), 61)
    assert ok
    print(f"  exact certificate k=7, T=2.0852, L=61: PD, smallest LDL pivot={float(piv):.3e}")
    tab = cost_table(*k6_ladder_gadget(1))
    for G in (nx.complete_graph(4), nx.complete_bipartite_graph(3, 3)):
        best, cG = compressed_identity(G, tab)
        assert best == G.number_of_nodes() * int(tab.min()) + cG
    print("  reduction identity with the k=1 ladder gadget on K4, K33: OK")
    # (5) whole graphs
    for name, (n, e, P), L, T in [("K5+sat", k5_satellite(), 45, 2.098233),
                                  ("K6 ladder k=7", k6_ladder_gadget(7), 61, 2.0852)]:
        for G in (nx.complete_graph(4), nx.complete_bipartite_graph(3, 3), nx.petersen_graph()):
            H = build_H(G, n, e, P, L)
            lam = np.linalg.eigvalsh(nx.to_numpy_array(H))[0]
            assert lam > -T
            print(f"  {name}, source {G.number_of_nodes()} vertices, L={L}: |V(H)|={H.number_of_nodes()}, "
                  f"lambda_min={lam:.9f} > -{T}")
    # necessity of T_*: bipartite source K33 with the K5+satellite gadget
    n, e, P = k5_satellite()
    for L in (5, 15, 45):
        H = build_H(nx.complete_bipartite_graph(3, 3), n, e, P, L)
        lam = np.linalg.eigvalsh(nx.to_numpy_array(H))[0]
        assert lam < -2.0982327
        print(f"  K33 source, L={L}: lambda_min={lam:.9f} < -T_* (T_* = 2.09823273...)")
    print("PASS")


if __name__ == '__main__':
    main()
