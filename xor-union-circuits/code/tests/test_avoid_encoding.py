"""(2a) Perfectness of the AIK encoding on random mod-2 branching programs:
for every input x, r -> Enc(x,r) is injective with image S_{f(x)}, where S_b = upper parts
(entries on and above the diagonal) with determinant b; |S_0|=|S_1|=2^{|r|}; output length
= |r|+1 (stretch preserving). Also: the second step (sum decomposition into NC0) is perfect."""
import random, itertools, numpy as np
from lib_avoid_aik import *

rng = random.Random(7); ok = True; count = 0
for ell in range(1, 6):
    for trial in range(6 if ell < 5 else 3):
        n = rng.randint(1, 3)
        adj = {}
        for a in range(ell + 1):
            for b in range(a + 1, ell + 1):
                adj[(a, b)] = affine(rng.getrandbits(1), rng.getrandbits(1), rng.randrange(n))
        outs, nr = encode(ell, adj, n)
        if len(outs) != nr + 1: ok = False
        rand = list(range(n, n + nr))
        # all upper parts and their determinants
        m = len(outs)
        dets = np.array([det2([(u >> t) & 1 for t in range(m)], ell) for u in range(1 << m)], dtype=np.uint8)
        S = [set(np.nonzero(dets == b)[0].tolist()) for b in (0, 1)]
        if len(S[0]) != 1 << nr or len(S[1]) != 1 << nr: ok = False
        for xb in range(1 << n):
            x = {v: (xb >> v) & 1 for v in range(n)}
            fixed = {v: np.uint8(x[v]) for v in range(n)}
            img = rows_to_int(eval_polys(outs, fixed, rand))
            fx = bp_value(ell, adj, x)
            if len(set(img.tolist())) != 1 << nr or set(img.tolist()) != S[fx]: ok = False
        count += 1
print(f"t2a: degree-3 AIK encoding checked on {count} random BPs, ell = 1..5 (|r| up to 14): ", "ok" if ok else "BAD")

# second step: NC0 version (sum decomposition) on small BPs, exhaustive
ok2 = True; locs = []
for ell in range(1, 4):
    for trial in range(4):
        n = rng.randint(1, 2)
        adj = {}
        for a in range(ell + 1):
            for b in range(a + 1, ell + 1):
                adj[(a, b)] = affine(rng.getrandbits(1), rng.getrandbits(1), rng.randrange(n))
        outs, nr = encode(ell, adj, n)
        outs2, ns, loc = decompose_sum(outs, n + nr)
        locs.append(loc)
        tot = nr + ns
        if len(outs2) != tot + 1: ok2 = False
        if tot > 22: continue
        rand = list(range(n, n + tot))
        imgs = []
        for xb in range(1 << n):
            x = {v: (xb >> v) & 1 for v in range(n)}
            fixed = {v: np.uint8(x[v]) for v in range(n)}
            img = rows_to_int(eval_polys(outs2, fixed, rand))
            if len(set(img.tolist())) != 1 << tot: ok2 = False
            imgs.append((bp_value(ell, adj, x), set(img.tolist())))
        # images for f=0 and f=1 must be disjoint and (if both occur) partition F_2^{tot+1}
        by = {}
        for b, I in imgs:
            if b in by and by[b] != I: ok2 = False
            by[b] = I
        if 0 in by and 1 in by:
            if by[0] & by[1] or len(by[0] | by[1]) != 1 << (tot + 1): ok2 = False
print(f"t2a: NC0 version (sum decomposition) checked; localities observed {sorted(set(locs))}:", "ok" if ok2 else "BAD")
print("t2a_aik_perfect:", "PASS" if ok and ok2 else "FAIL")
