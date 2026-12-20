"""Tests of Theorem 7.1 (avoidance / listing) and Theorem 7.3 (sampler with max-probability <= 1/F(n)).
The algorithm follows the proof of Theorem 1.1: isolated vertices, then a reducible pair if any,
otherwise the three branches X, Y, D at a vertex.  Quotas: q(G,h) = 2^{z0} F(m) where z0 = number of
isolated vertices of bias 0 and m = number of non-isolated vertices.  At every step we assert
sum(child quotas) >= multiplicity * parent quota  (inequality (8) of the paper)."""
import sys, random, math; sys.path.insert(0, '.')
from parity_lib import *
from fractions import Fraction

def quota(adj, h):
    iso = [v for v in range(len(adj)) if adj[v] == 0]
    z0 = sum(1 for v in iso if not (h >> v & 1)); m = len(adj) - len(iso)
    assert m != 1
    return 2 ** z0 * int(F(m))

def project_Y(adj, h, i, j, x, verts):
    """inverse of the Y-lift: child coordinate 0 carries u = y_j, others x_k."""
    u = (popc(adj[j] & x) & 1) ^ (h >> j & 1)
    y = u
    for k, v in enumerate(verts):
        if k and (x >> v & 1): y |= 1 << k
    return y

def children(adj, h):
    """Return (multiplicity, [(cadj, ch, lift, test, project)])."""
    n = len(adj)
    iso = [v for v in range(n) if adj[v] == 0]
    if iso:
        v = iso[0]; verts = [w for w in range(n) if w != v]
        cadj = induced(adj, verts); ch = sum(1 << k for k, w in enumerate(verts) if h >> w & 1)
        proj = lambda x, verts=verts: sum(1 << k for k, w in enumerate(verts) if x >> w & 1)
        out = [(cadj, ch, (lambda y, verts=verts: sum(1 << w for k, w in enumerate(verts) if y >> k & 1)),
                (lambda x, v=v: not (x >> v & 1)), proj)]
        if not (h >> v & 1):
            out.append((cadj, ch, (lambda y, verts=verts, v=v: (1 << v) | sum(1 << w for k, w in enumerate(verts) if y >> k & 1)),
                        (lambda x, v=v: bool(x >> v & 1)), proj))
        return 1, out
    pr = reducible_pair(adj, h)
    if pr:
        i, j, kind = pr; out = []
        for (cadj, ch, lift, test, R) in pair_children(adj, h, i, j, kind):
            proj = lambda x, R=R: sum(1 << k for k, w in enumerate(R) if x >> w & 1)
            out.append((cadj, ch, lift, test, proj))
        return 1, out
    i = 0; j = (adj[i] & -adj[i]).bit_length() - 1
    out = []
    for br in (branch_X(adj, h, i), branch_D(adj, h, i)):
        cadj, ch, lift, test, verts = br
        out.append((cadj, ch, lift, test, (lambda x, verts=verts: sum(1 << k for k, w in enumerate(verts) if x >> w & 1))))
    cadj, ch, lift, test, verts = branch_Y(adj, h, i, j)
    out.append((cadj, ch, lift, test, (lambda x, verts=verts, i=i, j=j: project_Y(adj, h, i, j, x, verts))))
    return 2, out

def avoid(adj, h, L):
    """Return an admissible set of (adj,h) not in L, provided |L cap S| < quota(adj,h)."""
    L = [x for x in set(L) if admissible(adj, h, x)]
    q = quota(adj, h); assert len(L) < q
    if len(adj) == 0:
        return 0
    mu, ch = children(adj, h)
    qs = [quota(c[0], c[1]) for c in ch]
    assert sum(qs) >= mu * q, (sum(qs), mu, q)
    for (cadj, chh, lift, test, proj), qc in zip(ch, qs):
        Lc = [proj(x) for x in L if test(x)]
        if len(Lc) < qc:
            y = avoid(cadj, chh, Lc); x = lift(y)
            assert admissible(adj, h, x) and x not in L
            return x
    raise AssertionError("no child with small mass: contradicts (7.1)")

def list_sets(adj, h, K):
    out = []
    for _ in range(K): out.append(avoid(adj, h, out))
    return out

def sampler_dist(adj, h):
    """Exact output distribution of the quota sampler (dict x -> probability)."""
    if len(adj) == 0: return {0: Fraction(1)}
    mu, ch = children(adj, h)
    qs = [quota(c[0], c[1]) for c in ch]; tot = sum(qs); D = {}
    for (cadj, chh, lift, test, proj), qc in zip(ch, qs):
        for y, p in sampler_dist(cadj, chh).items():
            x = lift(y); D[x] = D.get(x, 0) + Fraction(qc, tot) * p
    return D

# exhaustive small cases
for n in range(2, 6):
    cnt = 0
    for adj in no_isolated_graphs(n):
        for h in range(1 << n):
            Fn = int(F(n)); lst = list_sets(adj, h, Fn)
            assert len(set(lst)) == Fn and all(admissible(adj, h, x) for x in lst)
            D = sampler_dist(adj, h)
            assert abs(sum(D.values()) - 1) == 0 and all(admissible(adj, h, x) for x in D)
            assert max(D.values()) <= Fraction(1, Fn)
            cnt += 1
    print(f"PASS n={n}: listing of F(n) distinct admissible sets and sampler max-prob <= 1/F(n), {cnt} (G,h) pairs")
# larger random instances: list 300 sets (or F(n) if smaller)
rng = random.Random(5)
for n in (12, 20, 30, 40):
    for t in range(3):
        adj = random_graph(n, rng.choice([0.1, 0.3, 0.5]), rng); h = rng.getrandbits(n)
        if t == 0: h = (1 << n) - 1                 # all-odd labelling
        K = min(300, int(F(n))); lst = list_sets(adj, h, K)
        assert len(set(lst)) == K and all(admissible(adj, h, x) for x in lst)
    print(f"PASS n={n}: listed {K} distinct admissible sets on 3 random instances (incl. all-ones labelling)")
# stars (the extremal family): list all F(n) sets
for n in (8, 10, 11):
    adj = [0] * n
    for v in range(1, n): adj[0] |= 1 << v; adj[v] |= 1
    p = n // 2 if n % 2 == 0 else (n + 1) // 2      # leaves with bias 1
    h = sum(1 << v for v in range(1, p + 1))
    assert N(adj, h) == F(n)
    lst = list_sets(adj, h, int(F(n))); assert set(lst) == set(S_set(adj, h))
    print(f"PASS star K_1,{n-1}: N = F(n) = {F(n)} and the listing recovers all of S")
print("ALL PASS t5")
