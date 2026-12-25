"""Shared code for the A-poly study (Max-Cut / Ising with field for lambda_min > -lambda, lambda < lambda').

Graph constructions of Acharya--Jiang (arXiv:2404.13136v3), spectral limits via the
Green function of a semi-infinite path (their Lemma 3.4), and the 2-core algorithm.
Graphs are networkx graphs with integer labels 0..n-1 unless stated otherwise.
"""
from fractions import Fraction
from itertools import product
import numpy as np
import networkx as nx
import sympy as sp

import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import lib as L1  # paper I tests/lib.py

# ------------------------------------------------------------------ constants

x = sp.symbols('x')


def lambda_star():
    rho = max(r for r in sp.Poly(x**3 - x - 1).nroots(n=50) if abs(sp.im(r)) < 1e-30)
    rho = sp.re(rho)
    return float(sp.sqrt(rho) + 1 / sp.sqrt(rho))


def lambda_prime():
    g = [sp.re(r) for r in sp.Poly(x**4 + x**3 - x**2 - 2).nroots(n=50) if abs(sp.im(r)) < 1e-30 and sp.re(r) > 0]
    assert len(g) == 1
    g = g[0]
    return float(g + 1 / g)


LSTAR = lambda_star()      # 2.0198008871...
LPRIME = lambda_prime()    # 2.0212...

# ------------------------------------------------------------------ spectra


def lmin(G):
    if G.number_of_nodes() == 0:
        return float('inf')
    A = nx.to_numpy_array(G, nodelist=sorted(G.nodes()))
    return float(np.linalg.eigvalsh(A)[0])


def lmin_A(A):
    return float(np.linalg.eigvalsh(np.asarray(A, dtype=float))[0])


def psd_plus2(G):
    """Exact test of A + 2I >= 0."""
    nodes = sorted(G.nodes())
    A = nx.to_numpy_array(G, nodelist=nodes, dtype=int)
    M = [[int(A[i][j]) + (2 if i == j else 0) for j in range(len(nodes))] for i in range(len(nodes))]
    return L1.is_psd_exact(M)

# ------------------------------------------------------------------ constructions (AJ Def. 1.2, 2.4, 7.1)


def path_extension(F, R, ell):
    """(F_R, ell): add path v0..v_ell, v0 joined to all of R. Returns (G, list of path vertices)."""
    G = nx.convert_node_labels_to_integers(F)
    mp = {v: i for i, v in enumerate(F.nodes())}
    n = G.number_of_nodes()
    path = list(range(n, n + ell + 1))
    G.add_nodes_from(path)
    for r in R:
        G.add_edge(mp[r], path[0])
    for a, b in zip(path, path[1:]):
        G.add_edge(a, b)
    return G, path


def augmented_path_extension(F, R, ell):
    """(F_R, ell, fork): path v0..v_ell, v0 ~ R, v_ell ~ a and v_ell ~ b, b ~ c (a, c leaves).
    For F empty this is E_{ell+4} = T(1,2,ell+1)."""
    G, path = path_extension(F, R, ell)
    n = G.number_of_nodes()
    a, b, c = n, n + 1, n + 2
    G.add_edges_from([(path[-1], a), (path[-1], b), (b, c)])
    return G


def twisted_path_extension(F, R, ell):
    """(F_R, ell, twisted gadget): v_ell ~ u1, u2 (u1 ~ u2) and v_ell ~ uc (leaf). (AJ Def. 7.1)"""
    G, path = path_extension(F, R, ell)
    n = G.number_of_nodes()
    u1, u2, uc = n, n + 1, n + 2
    G.add_edges_from([(path[-1], u1), (path[-1], u2), (u1, u2), (path[-1], uc)])
    return G


def E_graph(n):
    """E_n = T(1,2,n-4): augmented path extension of the empty rooted graph with ell=n-4."""
    return augmented_path_extension(nx.Graph(), [], n - 4) if n >= 4 else None


def E_prime(n):
    """E'_n = (twisted gadget, n-4) of AJ Prop. 8.3: path v0..v_{n-4}, v0 ~ p,q,s, p ~ q."""
    G = nx.path_graph(n - 3)
    p, q, s = n - 3, n - 2, n - 1
    G.add_edges_from([(0, p), (0, q), (p, q), (0, s)])
    return G


def has_witness(G):
    """Witnesses (u0,u1,u2,uc) for an augmented path extension (AJ Def. 6.2 / Sect. 6.2)."""
    out = []
    for u1 in G.nodes():
        if G.degree(u1) != 2:
            continue
        for u2 in G.neighbors(u1):
            if G.degree(u2) != 1:
                continue
            u0 = [w for w in G.neighbors(u1) if w != u2][0]
            for uc in G.neighbors(u0):
                if uc not in (u1, u2) and G.degree(uc) == 1:
                    out.append((u0, u1, u2, uc))
    return out

# ------------------------------------------------------------------ Green function limits (AJ Lemma 3.4)


def r_of(x):
    return x / 2 - np.sqrt(x * x / 4 - 1)


def ray_threshold(A, D, lo=2.0, hi=3.0, it=60):
    """T(A, D) = inf{x >= 2 : A + xI - r(x) D >= 0}, D = diag(number of semi-infinite rays at each vertex).
    Returns 2.0 when A + 2I - D >= 0.  -T is the bottom of the spectrum of the graph with rays attached,
    i.e. the limit of lambda_min of the graphs where the rays are long paths (AJ Lemmas 3.3, 3.4)."""
    A = np.asarray(A, float)
    D = np.diag(np.asarray(D, float))
    n = len(A)
    f = lambda t: np.linalg.eigvalsh(A + t * np.eye(n) - r_of(t) * D)[0]
    if f(lo) >= -1e-12:
        return lo
    if f(hi) < 0:
        return float('nan')
    for _ in range(it):
        mid = (lo + hi) / 2
        if f(mid) >= 0:
            hi = mid
        else:
            lo = mid
    return hi

# ------------------------------------------------------------------ the 2-core algorithm


def fold_leaves(A, h):
    """Iterated leaf elimination for E(s) = s^T A s + h^T s (A symmetric 0/1, zero diagonal).
    Returns (core vertex list, new field (dict), constant, back-substitution list).
    Removing a leaf v with neighbour u: min_{s_v} (2 A_uv s_u s_v + h_v s_v) = c + beta s_u with
    beta = -clamp(h_v, -2, 2), c = -(|h_v+2| + |h_v-2|)/2."""
    n = len(A)
    adj = {i: set(j for j in range(n) if A[i][j]) for i in range(n)}
    h = {i: Fraction(h[i]) for i in range(n)}
    const = Fraction(0)
    alive = set(range(n))
    order = []
    stack = [v for v in alive if len(adj[v]) <= 1]
    while stack:
        v = stack.pop()
        if v not in alive or len(adj[v]) > 1:
            continue
        if len(adj[v]) == 0:
            # isolated vertex (end of a tree): min over s_v of h_v s_v
            const += -abs(h[v])
            order.append((v, None, h[v]))
            alive.discard(v)
            continue
        (u,) = tuple(adj[v])
        hv = h[v]
        beta = -min(max(hv, Fraction(-2)), Fraction(2))
        c = -(abs(hv + 2) + abs(hv - 2)) / 2
        h[u] += beta
        const += c
        order.append((v, u, hv))
        adj[u].discard(v)
        adj[v].clear()
        alive.discard(v)
        if len(adj[u]) <= 1:
            stack.append(u)
    return sorted(alive), h, const, order


def back_substitute(s, order):
    for v, u, hv in reversed(order):
        if u is None:
            s[v] = -1 if hv > 0 else 1
        else:
            t = 2 * s[u] + hv
            s[v] = -1 if t > 0 else 1
    return s


def solve_by_core(A, h, brute_limit=22):
    """Exact minimum of s^T A s + h^T s for an unsigned graph:
    fold pendant trees, then solve each core component by Theorem A (if A+2I >= 0) or brute force.
    Returns (value, s, info)."""
    n = len(A)
    core, hnew, const, order = fold_leaves(A, h)
    s = [0] * n
    info = []
    total = const
    Gc = nx.Graph()
    Gc.add_nodes_from(core)
    for i in core:
        for j in core:
            if i < j and A[i][j]:
                Gc.add_edge(i, j)
    for comp in nx.connected_components(Gc):
        comp = sorted(comp)
        Ac = [[int(A[i][j]) for j in comp] for i in comp]
        hc = [hnew[i] for i in comp]
        M = [[Ac[i][j] + (2 if i == j else 0) for j in range(len(comp))] for i in range(len(comp))]
        if L1.is_psd_exact(M):
            val, sc, types = L1.ade_min(Ac, hc)
            info.append(('ThmA', len(comp), types))
        else:
            assert len(comp) <= brute_limit, f"core component of size {len(comp)} with lambda_min < -2"
            val, sc = L1.brute_min(Ac, hc)
            info.append(('brute', len(comp), lmin_A(Ac)))
        total += val
        for i, x_ in zip(comp, sc):
            s[i] = x_
    s = back_substitute(s, order)
    return total, s, info


def energy(A, h, s):
    return L1.energy(A, h, s)
