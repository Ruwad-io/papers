"""Independent re-verification of the computer-assisted inputs of AJ Theorem 8.1 (arXiv:2404.13136v3):
  Prop 2.11: for every connected 7-vertex graph F containing E6 (induced), F not E7, and every 8-vertex graph
             F with two vertices v6, v7 such that F-{v6,v7} = E6 and F-v6 = F-v7 = E7, and every nonempty R:
             lim_l lambda_1(F_R, l) < -95/47.
  Prop 8.4 : for every minimal forbidden induced subgraph F of the generalized line graphs other than E6,
             lim_l lambda_1(F_R, l) < -95/47 for every R, except (E6', R of Fig. 12) whose limit is -lambda'.
The minimal forbidden subgraphs are recomputed here from the definition (Def. 2.1); we expect 31 of them.
Test (as in AJ Appendix A): A_(F_R,0) + (95/47)I - (6/7)E_v0 not PSD (exact rational arithmetic), which
implies the claim since r(95/47) = 95/94 - 3 sqrt(21)/94 > 6/7."""
import itertools, subprocess, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction
import numpy as np, networkx as nx
import ajlib as J
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import lib as L1  # paper I tests/lib.py

def g6list(n, conn=True):
    args = ['nauty-geng', '-q'] + (['-c'] if conn else []) + [str(n)]
    return [nx.from_graph6_bytes(s.encode()) for s in subprocess.run(args, capture_output=True, text=True).stdout.split()]

class IsoSet:
    def __init__(self): self.d = {}
    def key(self, G): return (G.number_of_nodes(), G.number_of_edges(), nx.weisfeiler_lehman_graph_hash(G))
    def add(self, G):
        k = self.key(G); L = self.d.setdefault(k, [])
        if any(nx.is_isomorphic(G, H) for H in L): return False
        L.append(G); return True
    def __contains__(self, G):
        return any(nx.is_isomorphic(G, H) for H in self.d.get(self.key(G), []))

# ---- generalized line graphs on <= 6 vertices
def glg(H, petals):
    edges = [(u, v) for u, v in H.edges()]
    nid = max(H.nodes(), default=-1) + 1
    for v, a in petals.items():
        for _ in range(a):
            edges += [(v, nid), (v, nid)]; nid += 1
    G = nx.Graph(); G.add_nodes_from(range(len(edges)))
    for i, j in itertools.combinations(range(len(edges)), 2):
        if len(set(edges[i]) & set(edges[j])) == 1:
            G.add_edge(i, j)
    return G

GLG = IsoSet()   # connected generalized line graphs on <= 6 vertices (the class is closed under disjoint union,
                 # so minimal forbidden subgraphs are connected and only connected GLGs are needed)
for k in range(1, 8):
    for H in g6list(k, conn=True):
        e = H.number_of_edges()
        if e > 6: continue
        for pet in itertools.product(range(4), repeat=k):
            m = e + 2 * sum(pet)
            if m > 6 or m == 0: continue
            G = glg(H, dict(enumerate(pet)))
            if nx.is_connected(G):
                GLG.add(G)
print("connected generalized line graphs on <= 6 vertices (up to iso):", sum(len(v) for v in GLG.d.values()))

def is_glg(G):
    return all(nx.convert_node_labels_to_integers(G.subgraph(c)) in GLG for c in nx.connected_components(G))

minimal = []
for n in range(2, 7):
    for G in g6list(n, conn=True):
        if G in GLG: continue
        if all(is_glg(G.subgraph([u for u in G if u != v])) for v in G):
            minimal.append(G)
print("minimal forbidden subgraphs for generalized line graphs found:", len(minimal), " (AJ Thm 2.3 / CDS, RSV: 31)")

E6 = J.E_graph(6); E7 = J.E_graph(7); E6p = J.E_prime(6)
q = Fraction(95, 47); c = Fraction(6, 7)

def bad_roots(F):
    """root sets R for which the exact test fails (i.e. we cannot certify lim < -95/47), with T = -lim."""
    F = nx.convert_node_labels_to_integers(F); k = F.number_of_nodes()
    out = []
    A = nx.to_numpy_array(F, nodelist=range(k), dtype=int)
    for m in range(1, k + 1):
        for R in itertools.combinations(range(k), m):
            M = [[Fraction(int(A[i][j])) + (q if i == j else 0) for j in range(k)] + [Fraction(1 if i in R else 0)] for i in range(k)]
            M.append([Fraction(1 if j in R else 0) for j in range(k)] + [q - c])
            if L1.is_psd_exact(M):
                Ab = np.array([[float(x) for x in row] for row in M]) - np.diag([float(q)] * k + [float(q - c)])
                T = J.ray_threshold(Ab, [0] * k + [1])
                out.append((R, T))
    return out

print("\nProp 8.4 check:")
for F in minimal:
    br = bad_roots(F)
    tag = "E6" if nx.is_isomorphic(F, E6) else ("E6'" if nx.is_isomorphic(F, E6p) else "")
    if br:
        print(f"  F n={F.number_of_nodes()} edges={sorted(F.edges())} {tag}: uncertified roots (R, T=-lim):",
              [(R, round(T, 8)) for R, T in br][:6], "..." if len(br) > 6 else "")
nbad = [F for F in minimal if bad_roots(F) and not nx.is_isomorphic(F, E6) and not nx.is_isomorphic(F, E6p)]
print("  minimal forbidden graphs other than E6, E6' with an uncertified root set:", len(nbad))

print("\nProp 2.11 check (7-vertex supergraphs of E6, not E7):")
cnt = 0; fails = 0
for F in g6list(7):
    if nx.is_isomorphic(F, E7): continue
    if not any(nx.is_isomorphic(F.subgraph([u for u in F if u != v]), E6) for v in F): continue
    cnt += 1
    if bad_roots(F): fails += 1
print(f"  {cnt} graphs, {fails} with an uncertified root set")
cnt = 0; fails = 0
for F in g6list(8):
    ok = False
    for v6, v7 in itertools.combinations(F.nodes(), 2):
        rest = [u for u in F if u not in (v6, v7)]
        if nx.is_isomorphic(F.subgraph(rest), E6) and nx.is_isomorphic(F.subgraph(rest + [v7]), E7) \
           and nx.is_isomorphic(F.subgraph(rest + [v6]), E7):
            ok = True; break
    if not ok: continue
    cnt += 1
    if bad_roots(F): fails += 1
    print("   8-vertex graph:", sorted(F.edges()), " uncertified:", bool(bad_roots(F)))
print(f"  {cnt} eight-vertex graphs (AJ Fig. 5 shows 4), {fails} with an uncertified root set")
print("lambda' =", J.LPRIME, "< 95/47 =", 95 / 47)
