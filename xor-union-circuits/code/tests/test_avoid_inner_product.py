"""(3) T_n = {(x,z) in F_2^n x F_2^n : <x,z> = 0} is the range of a linear choice chain.
State coordinates: t (constant 1), x_1..x_n, z_1..z_n, p. For i < n: seed adds t to x_i;
seed adds t to z_i and x_i to p (so p = sum_{i<n} x_i z_i, linear in the state).
Last pair: x_n := p (A=B), seed adds (t+p) to x_n; z_n := p (A=B), seed adds (t+x_n) to z_n.
lambda = (x, z). Output: |T_n| = 2^{2n-1}+2^{n-1}, seed D = 2n, width 2n+2, length 2n+2."""
from lib_avoid import *

def build(n):
    w = 2 * n + 2
    T = 0; X = lambda i: 1 + i; Zc = lambda i: 1 + n + i; P = 2 * n + 1
    I = lambda: [1 << b for b in range(w)]
    As, Bs = [], []
    for i in range(n - 1):
        A = I(); B = I(); B[T] ^= 1 << X(i); As.append(A); Bs.append(B)
        A = I(); B = I(); B[T] ^= 1 << Zc(i); B[X(i)] ^= 1 << P; As.append(A); Bs.append(B)
    # x_n := p  (x_n is 0 before): add p into x_n
    A = I(); A[P] ^= 1 << X(n - 1); As.append(A); Bs.append(list(A))
    A = I(); B = I(); B[T] ^= 1 << X(n - 1); B[P] ^= 1 << X(n - 1); As.append(A); Bs.append(B)
    A = I(); A[P] ^= 1 << Zc(n - 1); As.append(A); Bs.append(list(A))
    A = I(); B = I(); B[T] ^= 1 << Zc(n - 1); B[X(n - 1)] ^= 1 << Zc(n - 1); As.append(A); Bs.append(B)
    lam = [0] * w
    for i in range(n):
        lam[X(i)] = 1 << i; lam[Zc(i)] = 1 << (n + i)
    return 1 << T, As, Bs, lam, w

ok = True
for n in range(1, 8):
    v0, As, Bs, lam, w = build(n)
    R = chain_range(v0, As, Bs, lam)
    Tn = {y for y in range(1 << 2 * n) if bin((y & ((1 << n) - 1)) & (y >> n)).count("1") % 2 == 0}
    seeds = sum(1 for A, B in zip(As, Bs) if A != B)
    good = R == Tn
    ok &= good
    print(f"n={n}: |T|={len(Tn)} log2|T|={__import__('math').log2(len(Tn)):.3f} width={w} length={len(As)} seed bits={seeds} range==T_n: {good}")
print("t3_inner_product:", "PASS" if ok else "FAIL")
