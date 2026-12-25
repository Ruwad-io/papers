"""Explicit Sidon sets of polynomial range complexity with short chains of HIGH difference rank:
 (a) Gold graph G_m = {(x, x^3)} in F_{2^m}^2, m odd (APN => Sidon), chain of Prop. cnot of C (m choice steps);
 (b) inversion graph (Remark inverse of C): m+1 choice steps.
We print the ranks r_j of the choice differences, check Sidon, and compare with Theorem 2:
any chain whose choice differences have rank <= r needs D >= (2^m-1)/(2^r-1) choice steps."""
from lib_rank import *
POLY = {3: 0b1011, 5: 0b100101, 7: 0b10000011, 9: 0b1000010001}
def gmul(a, b, m):
    p = POLY[m]; r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> m: a ^= p
    return r
for m in (3, 5, 7, 9):
    q = lambda x: gmul(x, gmul(x, x, m), m)
    # coordinates: y = bits 0..m-1, z = bits m..2m-1, t = bit 2m (constant 1)
    w = 2 * m + 1; t = 1 << (2 * m)
    I = [1 << i for i in range(w)]
    e = [1 << i for i in range(m)]
    b = [q(e[u]) for u in range(m)]
    a = {(u, v): q(e[u] ^ e[v]) ^ q(e[u]) ^ q(e[v]) for u in range(m) for v in range(u)}
    steps = []
    for u in range(m):
        B = list(I)
        B[2 * m] = t | e[u] | (b[u] << m)          # t -> t + e_u + b_u (in z part)
        for v in range(u):
            B[v] = e[v] | (a[(u, v)] << m)          # y_v -> y_v + y_v a_uv
        steps.append((I, B))
    v0 = t; lam = [1 << i if i < 2 * m else 0 for i in range(w)]
    out = run_chain(v0, steps, lam)
    G = {x | (q(x) << m) for x in range(2 ** m)}
    T = set(out.values())
    assert T == G, "chain does not produce the Gold graph"
    ranks = [rank(add(A, B)) for A, B in steps]
    sid = is_sidon(T)
    # Theorem 2 check and the forced rank for D=m steps
    assert diff_rank_bound(steps) >= len(T) - 1
    print(f"Gold m={m}: |T|={len(T)} Sidon={sid} ranks={ranks}  "
          f"rank-1 chains need D >= {len(T)-1};  with D=m steps some rank >= {max(r for r in range(m+2) if m*(2**r-1) < len(T)-1)+1}")
    # inversion graph: (alpha^k, alpha^-k) plus (0,0)
    alpha = 2  # x is primitive for these polys? check
    order = 1; y = alpha
    while y != 1: y = gmul(y, alpha, m); order += 1
    if order != 2 ** m - 1: print("  alpha not primitive, skip inversion"); continue
    inv = lambda x: [z for z in range(1, 2 ** m) if gmul(x, z, m) == 1][0]
    def mulmat(c):  # matrix of x -> c x on F^m
        return [gmul(c, 1 << i, m) for i in range(m)]
    w2 = 2 * m
    steps2 = []; pw = alpha
    for j in range(m):
        Bm = mulmat(pw); Cm = mulmat(inv(pw))
        B = Bm + [c << m for c in Cm]
        steps2.append(([1 << i for i in range(w2)], B))
        pw = gmul(pw, pw, m)
    out2 = run_chain(1 | (1 << m), steps2, [1 << i for i in range(w2)])
    T2 = set(out2.values()) | {0}
    target = {0} | {x | (inv(x) << m) for x in range(1, 2 ** m)}
    assert T2 == target
    print(f"   inversion m={m}: Sidon={is_sidon(T2)} ranks={[rank(add(A,B)) for A,B in steps2]} (+1 union with the point 0)")
