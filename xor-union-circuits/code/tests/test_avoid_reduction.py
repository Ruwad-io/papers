"""(2b) Reduction Avoid(chain, D<N) -> Avoid(perfect encoding), exhaustively on small chains.
Chain of length D=2, width w=2, N=3 outputs (D<N). Output bit i is the BP
s -> a (label (M1(c1) v0)_a, affine in c1) -> t (label lambda_i M2(c2) e_a, affine in c2), ell = w+1.
Each bit is encoded with the degree-3 AIK encoding with its own randomness; then
  input length  = D + sum|r_i|,  output length = N + sum|r_i|   (stretch preserved),
  range(f^) = union over y in range(chain) of S^1_{y_1} x ... x S^N_{y_N},
and every z outside range(f^) decodes (blockwise determinant) to y outside range(chain)."""
import random, itertools, numpy as np
from lib_avoid import *
from lib_avoid_aik import *

def chain_bits_bp(v0, As, Bs, lam, i, w):
    A1, B1 = As[0], Bs[0]; A2, B2 = As[1], Bs[1]
    adj = {}
    a0 = apply(A1, v0); a1 = apply(B1, v0)
    for a in range(w):
        al = (a0 >> a) & 1; be = ((a0 ^ a1) >> a) & 1
        adj[(0, 1 + a)] = affine(al, be, 0)
        u0 = (apply(lam, apply(A2, 1 << a)) >> i) & 1
        u1 = (apply(lam, apply(B2, 1 << a)) >> i) & 1
        adj[(1 + a, w + 1)] = affine(u0, u0 ^ u1, 1)
    return w + 1, adj

rng = random.Random(3); ok = True; inst = 0; nontriv = 0
D, w, N = 2, 2, 3
for trial in range(40):
    v0 = rng.randrange(1, 1 << w)
    As = [rand_map(w, w, rng) for _ in range(D)]; Bs = [rand_map(w, w, rng) for _ in range(D)]
    lam = rand_map(w, N, rng)
    R = chain_range_by_seeds(v0, As, Bs, lam)
    encs = []; k = D
    for i in range(N):
        ell, adj = chain_bits_bp(v0, As, Bs, lam, i, w)
        # BP value must equal the output bit
        for c in range(1 << D):
            x = {0: c & 1, 1: (c >> 1) & 1}
            if bp_value(ell, adj, x) != (chain_eval(v0, As, Bs, lam, c) >> i) & 1: ok = False
        outs, nr = encode(ell, adj, k)
        encs.append((ell, outs, list(range(k, k + nr)))); k += nr
    allout = [p for e in encs for p in e[1]]
    nin = k; nout = len(allout)
    if nout - nin != N - D: ok = False
    img = rows_to_int(eval_polys(allout, {}, list(range(nin))))
    Rhat = set(img.tolist())
    # expected range
    blocks = []; off = 0
    for ell, outs, rv in encs:
        m = len(outs)
        dets = [det2([(u >> t) & 1 for t in range(m)], ell) for u in range(1 << m)]
        blocks.append((off, m, dets)); off += m
    def decode(z):
        y = 0
        for i, (o, m, dets) in enumerate(blocks):
            y |= dets[(z >> o) & ((1 << m) - 1)] << i
        return y
    exp = {z for z in range(1 << nout) if decode(z) in R}
    if exp != Rhat: ok = False
    for z in range(1 << nout):
        if z not in Rhat and decode(z) in R: ok = False
    inst += 1; nontriv += len(R) < (1 << N)
print(f"t2b: {inst} random chains (D=2,w=2,N=3); encoded map has {nin} inputs -> {nout} outputs (stretch N-D={N-D} kept); {nontriv} instances with range != F_2^3")
print("t2b_reduction:", "PASS" if ok else "FAIL")
