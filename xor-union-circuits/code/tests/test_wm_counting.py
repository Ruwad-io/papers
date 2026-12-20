"""Theorem 11.1 (counting). A WM circuit over F_2^{n'} with s nodes, nodes in topological order
with the output last, and a linear output map to F_2^N, is encoded by a bit string of length
    s * (2 + 2*ceil(log2 s) + 2n'^2 + 2n') + N n'
(leaf: type, empty flag, point, n' spanning columns; inner node: type, two input indices,
two affine maps). We implement the encoding, decode it back and check that the decoded circuit
produces the same set (so the count of circuits is at most 2^{length}). Then we print the
numerical consequences used in the text.
"""
import random, math
from lib_wm import *

def clog(s):
    return max(1, math.ceil(math.log2(s))) if s > 1 else 1

def encode(circ, lam, n, N):
    s = len(circ); L = clog(s)
    bits = []
    def put(v, k):
        bits.extend((v >> i) & 1 for i in range(k))
    for nd in circ:
        if nd[0] == 'leaf':
            put(0, 2)
            if nd[1] is None:
                put(1, 1); put(0, n + n * n)
            else:
                pt, basis = nd[1]
                cols = list(basis) + [0] * (n - len(basis))
                put(0, 1); put(pt, n)
                for c in cols[:n]:
                    put(c, n)
            put(0, 2 * L + 2 * n * n + 2 * n - (1 + n + n * n))   # padding to a fixed length
        else:
            k = nd[0]
            wires = [nd[1], nd[1]] if k == 'un' else [nd[1], nd[2]]
            put({'union': 1, 'sum': 2, 'un': 1}[k], 2)
            for (i, f) in wires:
                put(i, L)
            for (i, f) in wires:
                for c in f[0]:
                    put(c, n)
                put(f[1], n)
    for c in lam[0]:
        put(c, N)
    return bits

def decode(bits, s, n, N):
    L = clog(s); pos = [0]
    def get(k):
        v = sum(bits[pos[0] + i] << i for i in range(k)); pos[0] += k; return v
    circ = []
    for _ in range(s):
        t = get(2)
        if t == 0:
            empty = get(1); pt = get(n); cols = [get(n) for _ in range(n)]
            get(2 * L + 2 * n * n + 2 * n - (1 + n + n * n))
            circ.append(('leaf', None if empty else (pt, [c for c in cols if c])))
        else:
            i = get(L); j = get(L)
            f = ([get(n) for _ in range(n)], get(n)); g = ([get(n) for _ in range(n)], get(n))
            circ.append(({1: 'union', 2: 'sum'}[t], (i, f), (j, g)))
    lam = ([get(N) for _ in range(n)], 0)
    return circ, lam

rng = random.Random(3)
ok = True
for trial in range(500):
    n = rng.randrange(1, 4); s = rng.randrange(1, 9); N = rng.randrange(1, 4)
    circ = random_wm(n, s, rng, ops=('union', 'sum', 'un'), leaf_dim_max=n)
    lam = ([rng.getrandbits(N) for _ in range(n)], 0)
    b = encode(circ, lam, n, N)
    length = s * (2 + 2 * clog(s) + 2 * n * n + 2 * n) + N * n
    c2, l2 = decode(b, s, n, N)
    S1 = frozenset(apply_aff(lam, x) for x in evaluate_wm(circ)[-1])
    S2 = frozenset(apply_aff(l2, x) for x in evaluate_wm(c2)[-1])
    ok &= len(b) == length and S1 == S2
print(f"encoding of 500 random WM circuits has the stated length and decodes to a circuit "
      f"producing the same set: {ok}")

# consequences
def B(s, n, N):
    return s * (2 + 2 * clog(s) + 2 * n * n + 2 * n) + N * n + 1
for N in (10, 16, 24, 32):
    n = N
    s = 2 ** N // (5 * n * n)
    print(f"N={N}, n'=N: circuits with <= 2^N/(5n'^2) = {s} nodes number at most 2^{B(s, n, N)}, "
          f"against 2^(2^N) = 2^{2 ** N} subsets; log2 of the fraction of producible subsets "
          f"<= {B(s, n, N) - 2 ** N}")
    ok &= B(s, n, N) - 2 ** N <= -(2 ** N) // 10
for N in (420, 840):
    M = 2 ** (N // 4); n = N
    s = M // (5 * n * n)
    print(f"Sidon subsets of T_0 (N={N}, |T_0| = 2^{N // 4}): s = 2^(N/4)/(5N^2) ~ 2^{math.log2(s):.1f} "
          f"gives log2(#circuits) - log2(#subsets) <= {math.log2(B(s, n, N)) :.1f}-bit number minus 2^{N // 4}: "
          f"{B(s, n, N) < M}")
    ok &= B(s, n, N) < M
print("PASS" if ok else "FAIL")
import sys as _sys
_sys.exit(0 if ok else 1)
