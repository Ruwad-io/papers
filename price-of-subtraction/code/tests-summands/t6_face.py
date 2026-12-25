"""Test of Lemma 3.1 (face selection), exact rationals, n = 6 and 7:
G = a bipartite graph without forced edges on an N x N block, Z a perfect matching of the complementary rows/columns,
D = Lam 1_Z + D_off + (a (+) b - s) with s > 0 on block cells outside E(G), s = 0 on E(G), D_off small, Lam large.
Checks: argmax_{perfect matchings} <D, 1_M> = {Z u pi : pi in PM(G)}; for a zonotope Q = sum [0, g_i] whose generators are
not in L_G, the face Q^D is a single vertex (all <g_i, D> != 0); a generator in L_G (an alternating cycle of G) has
<g, D> = 0 for every such D, so the hypothesis cannot be dropped."""
import itertools, random
from fractions import Fraction as Fr
rng = random.Random(11); npass = 0
for n, N, trials in ((6, 4, 20), (7, 5, 10)):
    for tr in range(trials):
        blockR = rng.sample(range(n), N); blockC = rng.sample(range(n), N)
        offR = [i for i in range(n) if i not in blockR]; offC = [j for j in range(n) if j not in blockC]
        Z = list(zip(offR, rng.sample(offC, len(offC))))
        # G = union of 2 or 3 random perfect matchings of the block (no forced edge if they are pairwise disjoint)
        while True:
            perms = [rng.sample(blockC, N) for _ in range(rng.choice([2, 3]))]
            EG = {(blockR[i], p[i]) for p in perms for i in range(N)}
            if len(EG) == N * len(perms): break
        a = {i: Fr(rng.randint(-10**6, 10**6), 997) for i in range(n)}; b = {j: Fr(rng.randint(-10**6, 10**6), 991) for j in range(n)}
        D = {}
        for i in range(n):
            for j in range(n):
                if i in blockR and j in blockC:
                    D[(i, j)] = a[i] + b[j] - (0 if (i, j) in EG else Fr(rng.randint(1, 10**6), 10**5 + 3))
                else:
                    D[(i, j)] = Fr(rng.randint(-10**6, 10**6), 10**9 + 7)
        for z in Z: D[z] += 10 ** 7
        vals = {}
        for p in itertools.permutations(range(n)):
            vals[p] = sum(D[(i, p[i])] for i in range(n))
        best = max(vals.values()); arg = {p for p, v in vals.items() if v == best}
        expect = set()
        for p in itertools.permutations(range(n)):
            M = {(i, p[i]) for i in range(n)}
            if set(Z) <= M and all(e in EG for e in M if e[0] in blockR): expect.add(p)
        assert arg == expect and len(arg) > 0
        # generators: random zero-margin 4-cycles with a cell outside E(G), random non-zero-margin vectors
        gens = []
        for _ in range(6):
            i, i2 = rng.sample(range(n), 2); j, j2 = rng.sample(range(n), 2)
            g = {(i, j): 1, (i2, j2): 1, (i, j2): -1, (i2, j): -1}
            if all(c in EG for c in g): continue
            gens.append(g)
        for _ in range(4):
            gens.append({(rng.randrange(n), rng.randrange(n)): rng.randint(1, 3) for _ in range(3)})
        # tiny generic perturbation of D inside the open set (random small potentials on E(G) only change D by a (+) b)
        for g in gens:
            ip = sum(D[c] * v for c, v in g.items())
            assert ip != 0, 'face of Q not a vertex'
        # an alternating cycle of G built from two of the matchings is in L_G and is orthogonal to D
        p0, p1 = perms[0], perms[1]
        cyc = {}
        for i in range(N):
            cyc[(blockR[i], p0[i])] = cyc.get((blockR[i], p0[i]), 0) + 1
            cyc[(blockR[i], p1[i])] = cyc.get((blockR[i], p1[i]), 0) - 1
        assert sum(D[c] * v for c, v in cyc.items()) == 0
        npass += 1
    print(f'PASS n={n}, block side {N}: {trials} random (G, Z, D, Q): B_n^D = Z + PM(G), Q^D a vertex, L_G orthogonal to D')
print(f'ALL PASS ({npass} instances)')
