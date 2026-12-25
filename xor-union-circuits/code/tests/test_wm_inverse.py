"""Remark 11.9 (inversion): the chain v0=(1,1), A_j = id, B_j(x,y) = (alpha^{2^{j-1}} x, alpha^{-2^{j-1}} y)
over F_2^{2m} produces {(x, x^{-1}) : x != 0}; with the point (0,0) this is the graph of
x -> x^{2^m-2}, a Sidon set for odd m (APN). alpha = a primitive element (found by search)."""
from lib_wm import *
ok = True
for m in (3, 4, 5, 6, 7):
    poly = irreducible(m)
    def mul(a, b): return gf_mul(a, b, m, poly)
    def pw(a, e):
        r = 1
        while e:
            if e & 1: r = mul(r, a)
            a = mul(a, a); e >>= 1
        return r
    q = (1 << m) - 1
    alpha = next(a for a in range(2, 1 << m) if len({pw(a, k) for k in range(q)}) == q)
    def lin_mult(c):  # multiplication by c as an F_2-linear map of F_2^m (columns)
        return [mul(c, 1 << i) for i in range(m)]
    W = {1 | (1 << m)}
    for j in range(m):
        c = pw(alpha, 1 << j); ci = pw(alpha, q - ((1 << j) % q))
        W = W | {mul(c, w & ((1 << m) - 1)) | (mul(ci, w >> m) << m) for w in W}
    graph = {x | (pw(x, (1 << m) - 2) << m) for x in range(1, 1 << m)}
    G = graph | {0}
    sid = is_sidon(G)
    good = W == graph and (sid if m % 2 == 1 else True)
    ok &= good
    print(f"m={m}: chain with m={m} union nodes produces {{(x,x^-1): x!=0}}: {W == graph}; "
          f"graph of x^(2^m-2) (with 0) is Sidon: {sid}")
print("PASS" if ok else "FAIL")
import sys as _sys
_sys.exit(0 if ok else 1)
