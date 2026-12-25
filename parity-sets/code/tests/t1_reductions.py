"""Test of Lemma 3.1 (three branches), Lemma 3.2 (new isolated vertices) and Lemma 3.5 (pair step):
for every labelled graph on n <= 5 vertices (n = 6: random sample), every bias h, every vertex i
(and every neighbour j for the Y-branch):
  * each child's admissible sets lift injectively ONTO the parent sets in the branch;
  * 2N = N_X + N_Y + N_D;
  * if G has no isolated vertex, the isolated vertices of the children are exactly the predicted
    ones (leaves of i / true twins of i / i-leaf & false twins of i) with the predicted biases;
  * pair step: N = N1 + N2 with disjoint lifts covering S.
"""
import sys, random; sys.path.insert(0, '.')
from parity_lib import *

def check_branch(adj, h, br):
    cadj, ch, lift, test, verts = br
    Sp = set(S_set(adj, h)); Sc = S_set(cadj, ch)
    img = [lift(y) for y in Sc]
    assert len(set(img)) == len(img), "lift not injective"
    assert set(img) == {x for x in Sp if test(x)}, "lift image wrong"
    return len(Sc)

def predicted_isolated(adj, h, i, kind, j=None):
    n = len(adj); out = {}
    hi = h >> i & 1
    for k in range(n):
        if k == i: continue
        if kind == 'X' and adj[k] == (1 << i): out[k] = h >> k & 1
        if kind == 'D' and (adj[i] >> k & 1) and (adj[k] | (1 << k)) == (adj[i] | (1 << i)):
            out[k] = (h >> k & 1) ^ hi
        if kind == 'Y' and not (adj[i] >> k & 1) and adj[k] == adj[i]:
            out[k] = (h >> k & 1) ^ hi
    if kind == 'Y' and adj[i] == (1 << j): out[j] = hi
    return out

def child_isolated(br):
    cadj, ch, lift, test, verts = br
    return {verts[k]: ch >> k & 1 for k in range(len(cadj)) if cadj[k] == 0}

def run(graphs, label):
    cnt = 0; cntpair = 0
    for adj in graphs:
        n = len(adj); noiso = all(adj)
        for h in range(1 << n):
            NN = N(adj, h)
            for i in range(n):
                if adj[i] == 0: continue
                bX = branch_X(adj, h, i); bD = branch_D(adj, h, i)
                nX = check_branch(adj, h, bX); nD = check_branch(adj, h, bD)
                js = [j for j in range(n) if adj[i] >> j & 1]
                for j in js:
                    bY = branch_Y(adj, h, i, j); nY = check_branch(adj, h, bY)
                    assert 2 * NN == nX + nY + nD
                    if noiso:
                        assert child_isolated(bY) == predicted_isolated(adj, h, i, 'Y', j)
                if noiso:
                    assert child_isolated(bX) == predicted_isolated(adj, h, i, 'X')
                    assert child_isolated(bD) == predicted_isolated(adj, h, i, 'D')
                cnt += 1
            if noiso:
                # every reducible pair, not only the first one
                for i in range(n):
                    for j in range(n):
                        if i == j: continue
                        kinds = []
                        if (h >> i & 1) and adj[i] == (1 << j): kinds.append('leaf')
                        if i < j and (h >> i & 1) != (h >> j & 1) and (adj[i] & ~(1 << j)) == (adj[j] & ~(1 << i)):
                            kinds.append('twin')
                        for kind in kinds:
                            ch = pair_children(adj, h, i, j, kind)
                            tot = 0; imgs = []
                            for (cadj, chh, lift, test, R) in ch:
                                Sc = S_set(cadj, chh); im = [lift(y) for y in Sc]
                                assert set(im) == {x for x in S_set(adj, h) if test(x)}
                                imgs += im; tot += len(Sc)
                            assert tot == NN and len(set(imgs)) == NN
                            cntpair += 1
    print(f"PASS {label}: {cnt} (graph,bias,vertex) triples, {cntpair} reducible pairs checked")

for n in range(1, 6):
    run(list(all_graphs(n)), f"all labelled graphs n={n}")
rng = random.Random(1)
run([random_graph(6, rng.choice([0.3, 0.5, 0.7]), rng, no_iso=False) for _ in range(60)], "60 random graphs n=6")
run([random_graph(7, rng.choice([0.3, 0.5]), rng) for _ in range(8)], "8 random graphs n=7 (no isolated)")
print("ALL PASS t1")
