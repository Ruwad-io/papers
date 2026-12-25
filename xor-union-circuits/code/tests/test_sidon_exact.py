# Exhaustive check of the exact (cup,xor)-complexity of Sidon sets on small cases.
# Claim (thm:sidon(a), new form): a nonempty Sidon set T has complexity exactly 2*ceil(|T|/2)-1.
# Hence a circuit with s nodes produces Sidon sets of size at most 2 (s=1,2), 4 (s=3,4), 6 (s=5,6).
# We enumerate ALL circuits (leaves = all affine subspaces and the empty set, DAGs with reuse,
# g op g allowed) with s <= 4 nodes over F_2^4 and with s <= 3 nodes over F_2^5, and record the
# largest Sidon set produced by the last node.  No structural pruning is used.
import numpy as np, itertools, time

def affine_subspaces(n):
    full = 1 << n
    subs = set()
    # linear subspaces by closure
    lin = {frozenset([0])}
    frontier = [frozenset([0])]
    while frontier:
        new = []
        for V in frontier:
            for v in range(1, full):
                if v not in V:
                    W = frozenset(V | {x ^ v for x in V})
                    if W not in lin:
                        lin.add(W); new.append(W)
        frontier = new
    for V in lin:
        for a in range(full):
            m = 0
            for x in V:
                m |= 1 << (x ^ a)
            subs.add(m)
    return sorted(subs)

def xor_shift(B, a, n):
    # image of the set B (bitmask array) under x -> x ^ a
    B = B.copy()
    for k in range(n):
        if (a >> k) & 1:
            step = 1 << k
            M = 0
            for x in range(1 << n):
                if not (x >> k) & 1:
                    M |= 1 << x
            M = np.uint64(M)
            B = ((B & M) << np.uint64(step)) | ((B >> np.uint64(step)) & M)
    return B

def mink(A, B, n):
    res = np.zeros_like(A)
    for a in range(1 << n):
        sel = ((A >> np.uint64(a)) & np.uint64(1)).astype(bool)
        if sel.any():
            res[sel] |= xor_shift(B[sel], a, n)
    return res

def popcount(x):
    x = x.copy(); c = np.zeros(x.shape, dtype=np.int64)
    while True:
        nz = x != 0
        if not nz.any(): break
        c += nz
        x &= x - np.uint64(1)
        x[~nz] = 0
    return c

def is_sidon(T, n):
    # T Sidon iff every nonzero z is the difference of at most one unordered pair:
    # |T & (T+z)| <= 2 for all z != 0
    ok = np.ones(T.shape, dtype=bool)
    for z in range(1, 1 << n):
        ok &= popcount(T & xor_shift(T, z, n)) <= 2
    return ok

def record(best, s, out, n):
    pc = popcount(out)
    cand = pc > best.get(s, 0)
    if cand.any():
        o = out[cand]; p = pc[cand]
        sid = is_sidon(o, n)
        if sid.any():
            best[s] = int(p[sid].max())

def run(n, smax):
    leaves = np.array(affine_subspaces(n) + [0], dtype=np.uint64)
    L = len(leaves)
    best = {}
    # s = 1
    record(best, 1, leaves, n)
    # s = 2 : node2 = leaf or S1 op S1  (output = node 2)
    S1 = leaves
    record(best, 2, mink(S1, S1, n), n)
    best[2] = max(best[2], best[1])
    if smax >= 3:
        # prefixes (S1,S2): S2 a leaf or S1+S1
        a = np.repeat(leaves, L); b = np.tile(leaves, L)
        P1 = np.concatenate([a, leaves]); P2 = np.concatenate([b, mink(leaves, leaves, n)])
        best[3] = best[2]
        for X, Y in ((P1, P1), (P1, P2), (P2, P2)):
            record(best, 3, X | Y, n); record(best, 3, mink(X, Y, n), n)
    if smax >= 4:
        best[4] = best[3]
        npref = 0
        # third node: a leaf, or op on (S1,S2)
        thirds = [('leaf', i) for i in range(L)]
        for (i, j) in ((0, 0), (0, 1), (1, 1)):
            thirds.append(('u', i, j)); thirds.append(('x', i, j))
        for t in thirds:
            if t[0] == 'leaf':
                P3 = np.full(P1.shape, leaves[t[1]], dtype=np.uint64)
            else:
                X = (P1, P2)[t[1]]; Y = (P1, P2)[t[2]]
                P3 = (X | Y) if t[0] == 'u' else mink(X, Y, n)
            npref += len(P3)
            Ps = (P1, P2, P3)
            # the output must use the third node (otherwise it is a circuit with <= 3 nodes)
            for i in range(3):
                record(best, 4, Ps[i] | P3, n)
                record(best, 4, mink(Ps[i], P3, n), n)
        print('  prefixes of 3 nodes enumerated:', npref)
    return L, best

for n, smax in ((3, 4), (4, 4), (5, 3)):
    t0 = time.time()
    L, best = run(n, smax)
    pred = {1: 2, 2: 2, 3: 4, 4: 4}
    print(f'n={n}: {L} leaves (affine subspaces and empty set); max Sidon size by number of nodes:',
          best, '| predicted', {s: pred[s] for s in best}, '| time %.0fs' % (time.time() - t0))
    assert all(best[s] == pred[s] for s in best)

# constructive side: 2*ceil(k/2)-1 nodes for a Sidon set with k words (pairs as affine leaves)
def circuit_pairs(words):
    words = list(words); nodes = 0; cur = None
    for i in range(0, len(words), 2):
        leaf = set(words[i:i + 2]); nodes += 1
        if cur is None: cur = leaf
        else: cur = cur | leaf; nodes += 1
    return cur, nodes
# a 6-element Sidon set in F_2^4: {0,1,2,4,8,15}
T = [0, 1, 2, 4, 8, 15]
arr = np.array([sum(1 << x for x in T)], dtype=np.uint64)
assert is_sidon(arr, 4)[0]
S, nodes = circuit_pairs(T)
print('6-element Sidon set of F_2^4 produced with', nodes, 'nodes:', sorted(S) == sorted(T))
S, nodes = circuit_pairs(T[:5]); print('5-element subset with', nodes, 'nodes')
print('ALL CHECKS PASSED')
