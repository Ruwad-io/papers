"""(1) A vector of k-local functions f: F_2^n -> F_2^N is converted into a linear choice
chain of length D = n (same seed), width sum_i 2^{|S_i|} <= N 2^k. Block i holds a unit
vector e_idx, idx = the bits of the variables of S_i read so far; at step j (seed c_j),
A = identity, B moves e_idx to e_{idx | 2^p} on blocks where x_j is the p-th variable of S_i.
lambda_i = sum of the coordinates idx of block i with f_i(idx) = 1.
Checks range(chain) == range(f) exhaustively, and also the seed-wise identity chain(c)=f(c)."""
import random, itertools
from lib_avoid import *

def nc0_to_chain(n, S, tables):
    offs = []; w = 0
    for Si in S:
        offs.append(w); w += 1 << len(Si)
    v0 = 0
    for o in offs: v0 |= 1 << o
    As, Bs = [], []
    for j in range(n):
        A = [1 << b for b in range(w)]
        B = list(A)
        for i, Si in enumerate(S):
            if j in Si:
                p = Si.index(j)
                for idx in range(1 << len(Si)):
                    B[offs[i] + idx] = 1 << (offs[i] + (idx | (1 << p)))
        As.append(A); Bs.append(B)
    lam = [0] * w
    for i, Si in enumerate(S):
        for idx in range(1 << len(Si)):
            if tables[i][idx]:
                lam[offs[i] + idx] = 1 << i
    return v0, As, Bs, lam, w

def f_eval(S, tables, x):
    y = 0
    for i, Si in enumerate(S):
        idx = sum(((x >> v) & 1) << p for p, v in enumerate(Si))
        if tables[i][idx]: y |= 1 << i
    return y

rng = random.Random(1)
ok = True; trials = 0; maxw = 0
for trial in range(300):
    n = rng.randint(1, 10); k = rng.randint(1, min(4, n)); N = rng.randint(n + 1, n + 6)
    S = [sorted(rng.sample(range(n), rng.randint(1, k))) for _ in range(N)]
    tables = [[rng.getrandbits(1) for _ in range(1 << len(Si))] for Si in S]
    v0, As, Bs, lam, w = nc0_to_chain(n, S, tables)
    assert w <= N * (1 << k); maxw = max(maxw, w)
    for c in range(1 << n):
        if chain_eval(v0, As, Bs, lam, c) != f_eval(S, tables, c):
            ok = False; break
    rf = {f_eval(S, tables, x) for x in range(1 << n)}
    if chain_range(v0, As, Bs, lam) != rf: ok = False
    trials += 1
print(f"t1: {trials} random NC0_k instances (n<=10, k<=4, N=n+1..n+6), D=n, max width {maxw}")
print("t1_nc0_to_chain:", "PASS" if ok else "FAIL")
