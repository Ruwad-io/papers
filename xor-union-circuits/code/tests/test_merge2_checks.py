"""Checks added in the second merge (Sections 10-12 and the corrections of the referee reports).

Each check prints PASS/FAIL; the script exits with status 1 if one fails.
 1. Corollary 1.9: the corrected variable count n < (5 + 64/3 + 256/9) m^2 = (493/9) m^2 < 55 m^2
    (the displayed chain of the addendum, m + 5m^2 + (493/9)m^2 < 55 m^2, was false);
    the measured n of F_m for m = 18, 54 (encoder of test_sidon_cnf_and_wiremaps.py).
 2. Scale of Corollary 1.9 and Corollary 10.15(a): the values quoted in Section 1.5.
 3. Proposition 11.11: 1 + 2m + (n-m)m(m+1)/2 < 30 m^4 for n < 55 m^2, m >= 18.
 4. Theorem 11.5(c): the Hadamard code has ch <= w+1 but rc >= 2^w (pairwise distinct outputs).
 5. Section 11.4: every invertible matrix over F_2 is a product of at most n^2 transvections;
    an exchange is a product of three.
 6. Theorem 11.2: rc(Mod F) <= 4n + l for the circuit of (a); the count 3 sigma + 2 of
    (ii)=>(iii); at most (2n+1)^3 sets of at most three literals.
 7. Remark 11.10: the chain simulating a small-space source produces its support; rectangles
    inside {<x,z> = 0} have at most 2^{N/2} words.
 8. Arithmetic of Theorem 11.1, Lemma 10.14, Corollary 10.15, Corollary 1.9, Theorem 11.12.
"""
import itertools, math, random, sys

results = []


def check(name, cond, info=""):
    results.append(bool(cond))
    print(("PASS " if cond else "FAIL ") + name + (f" ({info})" if info else ""))


def H(p):
    return 0.0 if p <= 0 or p >= 1 else -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def params(m):
    r = 1
    while r * 2 ** (r - 1) < 2 * m:
        r += 1
    q = 2 ** r
    K = -(-2 * m // r)
    return r, q, K


# ------------------------------------------------------------------ 1. variable count
ok = True
for l in range(2, 9):
    m = 2 * 3 ** l
    r, q, K = params(m)
    ok &= r >= 4 and (r - 1) * q < 8 * m and K <= q // 2
    ok &= 3 * q * r <= 4 * (r - 1) * q                     # qr <= (4/3)(r-1)q
    ok &= 9 * q * r * (2 * m - 1) < 192 * m * m           # qr(2m-1) < 64m^2/3
    ok &= 9 * r * q * q < 256 * m * m                     # rq^2 < 256m^2/9
    ok &= m + m * m + m * m + (m * m - 2 * m + 1) + m * (2 * m - 1) <= 5 * m * m
check("Cor 1.9: inputs+(i)-(iv) <= 5m^2, qr(2m-1) < 64m^2/3, rq^2 < 256m^2/9 for m = 2*3^l, l = 2..8", ok)
check("Cor 1.9: 5 + 64/3 + 256/9 = 493/9 < 55", abs(5 + 64 / 3 + 256 / 9 - 493 / 9) < 1e-12 and 493 / 9 < 55)
check("Cor 1.9: the addendum's chain m + 5m^2 + (493/9)m^2 < 55m^2 is false (m = 18)",
      18 + 5 * 18 ** 2 + 493 / 9 * 18 ** 2 > 55 * 18 ** 2)

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
_src = open(__import__('os').path.join(sys.path[0], 'test_sidon_cnf_and_wiremaps.py')).read()
_src = _src.split('for m in (6, 18, 54):')[0]
_ns = {'__name__': 'helper'}
_old_stdout = sys.stdout
sys.stdout = open(__import__('os').devnull, 'w')
exec(compile(_src, 'test_sidon_cnf_and_wiremaps', 'exec'), _ns)
sys.stdout = _old_stdout
measured = {}
for m in (18, 54):
    n, N, db, r, q, K, good = _ns['explicit_cnf_count'](m, check_words=4)
    measured[m] = n
    check(f"Cor 1.9: F_{m} built literally has n = {n} < (493/9) m^2 = {493 * m * m / 9:.0f}; encoder correct",
          good and 9 * n < 493 * m * m)

# ------------------------------------------------------------------ 2. scale
vals = {m: 2 ** ((m - 3) / 9) / 3 for m in (18, 54, 162, 486)}
check("Sec 1.5: 2^((m-3)/9)/3 = 1.06, 16.9, 6.9e4 for m = 18, 54, 162",
      abs(vals[18] - 1.06) < 0.005 and abs(vals[54] - 16.9) < 0.05 and 6.9e4 <= vals[162] < 7.0e4,
      ", ".join(f"m={m}: {v:.4g}" for m, v in vals.items()))
check("Sec 1.5: the bound is below n for m = 18, 54 (measured n) and m = 162 (n > 2.5e5),"
      " above 55 m^2 for m = 486",
      vals[18] < measured[18] and vals[54] < measured[54] and vals[162] < 2.5e5
      and vals[486] > 55 * 486 ** 2)
check("Cor 10.15(a): 2^(N/84)/4 = 8 at N = 420", 2 ** (420 / 84) / 4 == 8)

# ------------------------------------------------------------------ 3. Prop 11.11
ok = all(1 + 2 * m + (55 * m * m - m) * m * (m + 1) / 2 < 30 * m ** 4 for m in range(18, 3000))
check("Prop 11.11: 1 + 2m + (55m^2 - m)m(m+1)/2 < 30 m^4 for 18 <= m < 3000", ok)
check("Prop 11.11: with the measured n of F_18", 1 + 36 + (measured[18] - 18) * 18 * 19 / 2 < 30 * 18 ** 4)

# ------------------------------------------------------------------ 4. Hadamard example
ok = True
for w in range(1, 7):
    # chain: v0 = (0,1), A_j = id, B_j(x,t) = (x + t e_j, t); produced set {(x,1)}
    Z = {(0, 1)}
    for j in range(w):
        Z = Z | {(x ^ (t << j), t) for (x, t) in Z}
    ok &= Z == {(x, 1) for x in range(2 ** w)}
    T = [tuple(bin(jj & x).count('1') & 1 for jj in range(2 ** w)) for (x, _) in Z]
    cols = list(zip(*T))
    ok &= len(set(cols)) == 2 ** w          # output coordinates pairwise distinct functions
check("Thm 11.5(c): Hadamard code produced by a chain of width w+1, its 2^w output coordinates "
      "are pairwise distinct (w <= 6), so rc >= 2^w", ok)

# ------------------------------------------------------------------ 5. transvections
def gauss_transvections(M, n):
    """M: list of row bitmasks (row i = bits). Returns list of (i, j) meaning row_i += row_j
    (left multiplication by I + E_ij), reducing M to the identity."""
    M = list(M)
    ops = []
    for k in range(n):
        if not M[k] >> k & 1:
            i = next(i for i in range(k + 1, n) if M[i] >> k & 1)
            M[k] ^= M[i]; ops.append((k, i))
        for i in range(n):
            if i != k and M[i] >> k & 1:
                M[i] ^= M[k]; ops.append((i, k))
    assert all(M[i] == 1 << i for i in range(n))
    return ops


def apply_ops(x, ops):          # x as bitmask vector; op (i, j): x_i += x_j
    for i, j in ops:
        if x >> j & 1:
            x ^= 1 << i
    return x


def matvec(M, x, n):
    return sum((bin(M[i] & x).count('1') & 1) << i for i in range(n))


rng = random.Random(4)
ok = True
cnt = 0
for _ in range(400):
    n = rng.randrange(1, 9)
    M = [rng.getrandbits(n) for _ in range(n)]
    # invertible?
    rows, rank = list(M), 0
    for c in range(n):
        piv = next((i for i in range(rank, n) if rows[i] >> c & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(n):
            if i != rank and rows[i] >> c & 1:
                rows[i] ^= rows[rank]
        rank += 1
    if rank < n:
        continue
    ops = gauss_transvections(M, n)
    ok &= len(ops) <= n * n
    # M = product of the same transvections in reverse order: x -> M x equals applying ops reversed
    ok &= all(apply_ops(x, list(reversed(ops))) == matvec(M, x, n) for x in range(2 ** n))
    cnt += 1
swap_ok = all(apply_ops(x, [(0, 1), (1, 0), (0, 1)]) == ((x & ~3) | ((x & 1) << 1) | ((x >> 1) & 1))
              for x in range(16))
check("Sec 11.4: invertible matrices are products of at most n^2 transvections", ok,
      f"{cnt} random invertible matrices, n <= 8")
check("Sec 11.4: an exchange of two coordinates is a product of three transvections", swap_ok)

# ------------------------------------------------------------------ 6. Theorem 11.2 counts
ok = True
for _ in range(300):
    n = rng.randrange(1, 8)
    k = rng.randrange(1, 8)
    clauses = [rng.sample(range(n), rng.randrange(1, min(3, n) + 1)) for _ in range(k)]
    ell = sum(len(c) for c in clauses)
    x0 = [rng.randrange(2) for _ in range(n)]
    # circuit of (a): n inputs, <= n negations, ell - 1 gates for F, per bit 1 AND (+1 NOT)
    size = n + n + (ell - 1) + sum(1 + x0[i] for i in range(n))
    ok &= size <= 4 * n + ell
check("Thm 11.2(a): the circuit for x0 + F(x)(x + x0) has at most 4n + l nodes", ok)
ok = True
for _ in range(300):
    m = rng.randrange(1, 8)
    bits = []
    for _ in range(rng.randrange(1, 6)):
        if rng.random() < 0.15:
            bits.append([])                           # constant bit
        else:
            bits.append([rng.randrange(1, rng.randrange(1, 4) + 1) for _ in range(rng.randrange(1, 4))])
    sig_i = [sum(t) for t in bits]                     # literal occurrences per output bit
    sigma = sum(sig_i)
    if sigma == 0:
        continue
    used_inputs = min(m, sigma)
    size = used_inputs + used_inputs + sum(max(0, s - 1) for s in sig_i) + (2 if 0 in sig_i else 0)
    ok &= size <= 3 * sigma + 2
check("Thm 11.2(c), (ii)=>(iii): range complexity at most 3 sigma + 2", ok)
check("Thm 11.2(c), (iii)=>(i): sum_{w<=3} C(2n,w) <= (2n+1)^3 for n <= 200",
      all(sum(math.comb(2 * n, w) for w in range(4)) <= (2 * n + 1) ** 3 for n in range(1, 201)))

# ------------------------------------------------------------------ 7. small-space sources
def random_source(N, b, rng):
    """layers 0..N; layer 0 has the start vertex 0; edges: dict (j, v) -> list of (v', bit)."""
    W = 2 ** b
    edges = {}
    reach = {0}
    for j in range(N):
        nxt = set()
        for v in reach:
            k = rng.randrange(1, 2 * W + 1)
            outs = list({(rng.randrange(W), rng.randrange(2)) for _ in range(k)})
            edges[(j, v)] = outs
            nxt |= {u for u, _ in outs}
        reach = nxt
    return edges


def support(edges, N):
    cur = {(0, 0)}      # (vertex, word)
    for j in range(N):
        cur = {(u, w | (bit << j)) for (v, w) in cur for (u, bit) in edges[(j, v)]}
    return {w for _, w in cur}


def chain_support(edges, N, b):
    """the chain of Remark 11.10, run on its states (pairs (unit vector index, output word))."""
    W = 2 ** b
    states = {((0, ''), 0)}
    for j in range(N):
        for step in range(b + 1):     # binary steps: (v, gamma) -> (v, gamma0) or (v, gamma1)
            states = {((v, g + c), y) for ((v, g), y) in states for c in '01'}
        new = set()
        for ((v, g), y) in states:    # last step, A_j = B_j: map to the pair assigned to gamma
            outs = edges.get((j, v))
            u, bit = outs[int(g, 2) % len(outs)]
            new.add(((u, ''), y | (bit << j)))
        states = new
    width = W * (2 ** (b + 2) - 1) + N
    return {y for (_, y) in states}, width


ok = True
cnt = 0
for _ in range(200):
    N = rng.randrange(1, 7)
    b = rng.randrange(0, 3)
    edges = random_source(N, b, rng)
    sup = support(edges, N)
    chs, width = chain_support(edges, N, b)
    ok &= chs == sup and width < 2 ** (2 * b + 2) + N
    cnt += 1
check("Rem 11.10: the chain of width < 2^(2b+2)+N, length N(b+2), produces the support", ok,
      f"{cnt} random sources, N <= 6, b <= 2")
ok = True
for half in (1, 2, 3):
    pts = range(2 ** half)
    ip0 = {(x, z) for x in pts for z in pts if bin(x & z).count('1') % 2 == 0}
    ok &= len(ip0) == 2 ** (2 * half - 1) + 2 ** (half - 1)
    best = 0
    subsets = [frozenset(s) for k in range(1, 2 ** half + 1) for s in itertools.combinations(pts, k)]
    for P in subsets:
        Qmax = [z for z in pts if all(bin(x & z).count('1') % 2 == 0 for x in P)]
        best = max(best, len(P) * len(Qmax))
    ok &= best <= 2 ** half
check("Rem 11.10: rectangles inside {<x,z>=0} have at most 2^(N/2) words, |set| > 2^(N-1) (N <= 6)", ok)

# ------------------------------------------------------------------ 8. arithmetic
ok = all(N * 2 ** (N / 3) + 1 <= 2 ** N / 10 for N in range(10, 400))
ok &= all(N * 2 ** (N / 12) + 1 <= 2 ** (N / 4) / 10 for N in range(420, 4000, 4))
ok &= all(2 * n * n - 4 * n - 2 >= 0 for n in range(3, 100))
check("Thm 11.1: N 2^(N/3) + 1 <= 2^N/10 (N >= 10), N 2^(N/12) + 1 <= 2^(N/4)/10 (N >= 420), 4n'+2 <= 2n'^2", ok)
check("Lemma 10.14: H(1/10) < 0.47 and H(1/10) < 1/2", H(0.1) < 0.47)
ok = all(N / 20 - 1 >= N / 21 for N in range(420, 10000, 4)) and 2 ** (-1 / 7) / 3 > 0.25
ok &= all(N / 8 - 1 >= N / 9 for N in range(256, 10000)) and 9 * math.sqrt(55) < 67
ok &= 2 ** (-1 / 3) / 3 > 0.25
check("Cor 10.15 and Cor 1.9: a > N/21 (N >= 420), a > N/9 (N >= 256), 9 sqrt(55) < 67, constants", ok)
ok = True
for N in range(600, 20000):
    m = N // 12
    d = -(-N // 12)
    a = -(-d // 2) - 1
    ok &= d >= 50 and a >= N / 25 and -(-N // a) <= 25 and (m - 3) / 25 >= N / 300 - 4 / 25
ok &= 2 ** (-4 / 25) / 3 > 0.25
ok &= 1 - H(0.25) > 0.18872 and H(0.25) - H(1 / 12) > 0.39746
ok &= 601 * (2 ** (-0.0220 * 600) + 2 ** (-0.0641 * 600)) < 0.07 and 1 / (0.0220 * math.log(2)) < 600
check("Thm 11.12: d >= 50, a >= N/25, ceil(N/a) <= 25, constants, union bound < 0.07 at N = 600", ok)

print(f"SUMMARY merge2_checks: {sum(results)} passed, {len(results) - sum(results)} failed")
sys.exit(0 if all(results) else 1)
