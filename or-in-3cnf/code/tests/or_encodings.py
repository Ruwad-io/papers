"""Generators for the constructions of the paper (3-CNF, clauses of length <= 3).
Literals are nonzero ints (DIMACS style).  Inputs are variables 1..n.

  H_or(n)            : aux count of the recursive encodings (same for all variants)
  encode_or(n, mode) : mode in {"unique", "count", "exist"}
      unique : #ext(x) = [x != 0]                (lexicographically first pair)
      count  : #ext(x) = |x|  (number of ones)   (drop the lex-first clauses)
  encode_th2(n)      : 3-CNF whose projection is Th_2 (at least two ones)
"""
import math
from functools import lru_cache

class Pool:
    def __init__(self, first):
        self.next = first
    def new(self):
        self.next += 1
        return self.next - 1

def grid_params(n):
    N = 2
    while N * (N - 1) // 2 < n:
        N += 1
    m = max(2, math.isqrt(N - 1) + 1)  # smallest m with m*m >= N
    return N, m

@lru_cache(None)
def H_or(n):
    """number of auxiliary variables used by or_lits on n literals"""
    if n <= 3:
        return 0
    best = n - 3                       # chain
    N, m = grid_params(n)
    if m < n:
        best = min(best, N + 4 * m + 1 + 4 * H_or(m))
    return best

def chain_unique(lits, pool, out):
    m = len(lits)
    if m <= 3:
        out.append(list(lits)); return
    a = lits
    z = pool.new()
    out += [[a[0], a[1], z], [-a[0], -z], [-a[1], -z]]
    for i in range(2, m - 2):          # z_new <-> z and not a[i]
        z2 = pool.new()
        out += [[-z, a[i], z2], [-z2, z], [-z2, -a[i]]]
        z = z2
    out.append([-z, a[m - 2], a[m - 1]])

def or_lits(lits, pool, out, mode="unique", force_grid=False):
    """Append clauses representing OR(lits) with unique extension (mode unique)
    or with #ext = number of true literals (mode count; only at top level)."""
    n = len(lits)
    N, m = grid_params(n)
    if mode == "unique" and n <= 3 and not force_grid:
        out.append(list(lits)); return
    if mode == "unique" and not force_grid and n - 3 <= N + 4 * m + 1 + 4 * H_or(m):
        chain_unique(lits, pool, out); return
    # mode "count" always uses the grid (needed for #ext = |x|)
    cells = [(i, j) for i in range(m) for j in range(m)][:N]
    idx = {c: k for k, c in enumerate(cells)}
    y = [pool.new() for _ in range(N)]
    R, C, S, D = ([pool.new() for _ in range(m)] for _ in range(4))
    t = pool.new()
    for X in (R, C, S, D):                    # exactly one per group
        for i in range(m):
            for j in range(i + 1, m):
                out.append([-X[i], -X[j]])
        or_lits(X, pool, out, "unique", max(0, int(force_grid) - 1))
    for i in range(m):                        # a < b in row-major order, t = [row a = row b]
        for j in range(m):
            if i > j:
                out.append([-R[i], -S[j]])
            elif i == j:
                out.append([-R[i], -S[i], t])
            else:
                out.append([-R[i], -S[j], -t])
            if i >= j:
                out.append([-t, -C[i], -D[j]])
    for i in range(m):                        # missing cells
        for j in range(m):
            if (i, j) not in idx:
                out += [[-R[i], -C[j]], [-S[i], -D[j]]]
    for (i, j), k in idx.items():             # y_u <-> (R_i & C_j) | (S_i & D_j)
        u = y[k]
        out += [[-R[i], -C[j], u], [-S[i], -D[j], u]]
        for A in (R[i], C[j]):
            for B in (S[i], D[j]):
                out.append([-u, A, B])
    pairs = [(u, v) for u in range(N) for v in range(u + 1, N)]
    for k, (u, v) in enumerate(pairs):
        if k < n:
            out.append([-y[u], -y[v], lits[k]])
        else:
            out.append([-y[u], -y[v]])
    if mode != "unique":
        return
    for k in range(n):                        # lits[k] => (a,b) <=_lex pair k
        u, v = pairs[k]
        (i, j), (l, p) = cells[u], cells[v]
        x = lits[k]
        for i2 in range(i + 1, m):
            out.append([-x, -R[i2]])
        for j2 in range(j + 1, m):
            out.append([-x, -R[i], -C[j2]])
        for l2 in range(l + 1, m):
            out.append([-x, -y[u], -S[l2]])
        for w in range(v + 1, N):
            if cells[w][0] == l:
                out.append([-x, -y[u], -y[w]])

def encode_or(n, mode="unique", force_grid=False):
    pool = Pool(n + 1); out = []
    or_lits(list(range(1, n + 1)), pool, out, mode, force_grid)
    return pool.next - 1 - n, out

def encode_th2(n):
    """Th_2(x_1..x_n) = at least two ones: grid with two selections."""
    pool = Pool(n + 1); out = []
    N, m = n, max(2, math.isqrt(n - 1) + 1)
    cells = [(i, j) for i in range(m) for j in range(m)][:N]
    idx = {c: k for k, c in enumerate(cells)}
    R1, C1, R2, C2 = ([pool.new() for _ in range(m)] for _ in range(4))
    t = pool.new()
    for X in (R1, C1, R2, C2):
        or_lits(X, pool, out, "unique")
    for i in range(m):
        out.append([-R1[i], -R2[i], t]); out.append([-C1[i], -C2[i], -t])
        for j in range(m):
            for (Rr, Cr) in ((R1, C1), (R2, C2)):
                if (i, j) in idx:
                    out.append([-Rr[i], -Cr[j], idx[(i, j)] + 1])
                else:
                    out.append([-Rr[i], -Cr[j]])
    return pool.next - 1 - n, out
