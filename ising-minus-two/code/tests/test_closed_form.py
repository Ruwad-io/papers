"""Proposition (zero field, types A and D): min ||sum s_i v_i||^2 equals the number of
odd-degree coordinates, plus 4 if every degree is even and prod(-a_i b_i) = -1.
Checked against brute force on random connected incidence structures."""
import random
from itertools import product
import networkx as nx
from lib import ade_min, brute_min

rng = random.Random(7)


def formula(vecs):
    m = len(vecs[0])
    deg = [sum(1 for v in vecs if v[t]) for t in range(m)]
    odd = sum(1 for d in deg if d % 2)
    prod = 1
    for v in vecs:
        a, b = [x for x in v if x]
        prod *= -a * b
    return odd + (4 if odd == 0 and prod == -1 else 0)


def brute(vecs):
    m = len(vecs[0])
    best = None
    for s in product((1, -1), repeat=len(vecs)):
        S = [sum(si * v[t] for si, v in zip(s, vecs)) for t in range(m)]
        val = sum(x * x for x in S)
        best = val if best is None else min(best, val)
    return best


def main():
    tested = 0
    while tested < 400:
        m = rng.randint(2, 7)
        N = rng.randint(1, 11)
        vecs = []
        for _ in range(N):
            u, w = rng.sample(range(m), 2)
            v = [0] * m
            v[u], v[w] = rng.choice((1, -1)), rng.choice((1, -1))
            vecs.append(v)
        used = [t for t in range(m) if any(v[t] for v in vecs)]
        H = nx.Graph()
        H.add_nodes_from(used)
        for v in vecs:
            u, w = [t for t in range(m) if v[t]]
            H.add_edge(u, w)
        if not nx.is_connected(H):
            continue
        assert brute(vecs) == formula(vecs)
        # also through the matrix route: s^T A s = min - 2N
        G = [[sum(a * b for a, b in zip(vecs[i], vecs[j])) for j in range(N)] for i in range(N)]
        A = [[G[i][j] - 2 * (i == j) for j in range(N)] for i in range(N)]
        val, _ = brute_min(A, [0] * N)
        assert val == formula(vecs) - 2 * N
        tested += 1
    print("closed form for zero field (types A/D): %d random connected instances agree" % tested)
    print("PASS")


if __name__ == '__main__':
    main()


def line_graph_check():
    """Corollary in the text: least number of uncut edges of L(K) for connected K."""
    import networkx as nx
    from itertools import product as pr
    cnt = 0
    for seed in range(300):
        K = nx.gnm_random_graph(rng.randint(2, 7), rng.randint(1, 10), seed=seed)
        K = K.subgraph(max(nx.connected_components(K), key=len)).copy()
        if K.number_of_edges() == 0 or K.number_of_edges() > 13:
            continue
        L = nx.line_graph(K)
        nodes = list(L.nodes())
        idx = {v: i for i, v in enumerate(nodes)}
        E = [(idx[a], idx[b]) for a, b in L.edges()]
        best = min(sum(s[a] == s[b] for a, b in E) for s in pr((0, 1), repeat=len(nodes)))
        odd = sum(1 for v in K if K.degree(v) % 2)
        euler_odd = 1 if (odd == 0 and K.number_of_edges() % 2 == 1) else 0
        val = Fraction(L.number_of_edges(), 2) - Fraction(K.number_of_edges(), 2) + Fraction(odd, 4) + euler_odd
        assert val == best, (list(K.edges()), val, best)
        cnt += 1
    print("line-graph formula checked on %d random connected graphs K" % cnt)


if __name__ == '__main__':
    from fractions import Fraction
    line_graph_check()
    print("PASS")
