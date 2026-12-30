#!/usr/bin/env python3
"""Fact (C8), end: the lower bounds Y_k, from the edges written by c8.rs.

STATEMENT. Start at distance d>=H from the fold of a line. At the k-th arrival at distance <=d0 from a fold,
    d x (stretch until this arrival) >= Y_k.

METHOD. A state is (family of folds, class of distances). An edge (state, arrival) has a certified lower bound
of the stretch. The minimum of the product over all chains of k edges is computed backwards. An arrival after an
exit from Z may be at any state. An arrival in a hole ends the chain. The product is multiplied by 1-1e-12 at
each step, which covers the rounding. The stretch is measured on the abscissa; division by 1.031 > sqrt(1+1/16)
at the start gives lengths.

USAGE.  chains.py edges... [widths=file] [kmax=24] [show=14] [chain=k]
        widths: ../c9c11/reduced_widths.txt; show: number of lines; chain=k prints the chain with the least
        product.
OUTPUT. Y_k, and for k<=14 the comparison with the table of the article ("ok" if the computed number is not
        smaller).
"""

import sys, math

fi = [a for a in sys.argv[1:] if "=" not in a]
op = dict(a.split("=", 1) for a in sys.argv[1:] if "=" in a)
kmax = int(op.get("kmax", 24))
A = {}
F = {}
par = None
for f in fi:
    for l in open(f):
        t = l.split()
        if t[0] == "#":
            p = (float(t[2]), float(t[4]), float(t[6]), int(t[8]))
            assert par in (None, p)
            par = p
        elif t[0] == "F":
            b = tuple(map(float, t[2:]))
            assert F.setdefault(int(t[1]), b) == b
        elif t[0] == "A":
            k = tuple(map(int, t[1:6]))
            g = float(t[6])
            A[k] = min(A.get(k, 9e99), g)
cr, s0, d0, nc = par
bounds_ = [s0 * cr**i for i in range(nc)] + [d0]
# least possible half-width in each family: a free point is never closer to the fold
H = [1.065e-7] * len(F)
for l in open(op["widths"]) if "widths" in op else []:
    if l.startswith("#") or not l.strip():
        continue
    x, y, h = map(float, l.split()[:3])
    for f, (a, b, c, d) in F.items():
        if a - 1e-6 <= x <= b + 1e-6 and c - 1e-6 <= y <= d + 1e-6:
            H[f] = min(H[f], h)
if "widths" not in op:
    H = [s0] * len(F)
ok = lambda f, i: bounds_[i + 1] > H[f]
S = {}
for (f, i, g, u, v), x in A.items():
    if ok(f, i):
        S.setdefault((f, i), []).append((g, u, v, x))
print(
    f"{len(fi)} files, {len(A)} edges, {len(F)} families, {nc} classes; "
    f"least half-widths {min(H):.3g} to {max(H):.3g}; {len(S)} starts"
)
N9 = 10.0


# rounding
def below(x):
    return x * (1 - 1e-12)


V = {k: 1.0 for k in S}
Y = []
C = []
VV = [V]
for k in range(1, kmax + 1):
    U = min(V.values())
    qU = min(V, key=V.get)
    W = {}
    P = {}
    for q, es in S.items():
        m = 9e99
        pr = None
        for g, u, v, x in es:
            if k == 1:
                y = x
                r = None
            elif g == 65535:
                y = x * U
                r = qU
            elif v == 65535 and u == 0:
                continue  # arrival in a hole: no longer chain
            else:
                y, r = min(
                    ((V[(g, c)], (g, c)) for c in range(u, min(v, nc - 1) + 1) if (g, c) in V), default=(9e99, None)
                )
                y *= x
            y = below(y)
            if y < m:
                m = y
                pr = (g, u, v, x, r)
        W[q] = m
        P[q] = pr
    V = W
    C.append(P)
    VV.append(V)
    # the stretch is measured by |dx|; for lengths, divide by sqrt(1+1/16)<1.031 at the start
    Y.append(min((below(max(bounds_[i], H[f]) / 1.031 * m), f, i) for (f, i), m in V.items()))
N = [1.5e-10, 4.5e-7, 4.5e-7, 4.7e-4, 1.3e-3, 2.6e-2, 0.24, 30, 720, 1.4e4, 1.3e5, 1.6e7, 3.9e8, 7.9e9]
for k, (y, f, i) in enumerate(Y, 1):
    if k <= int(op.get("show", 14)):
        print(
            f"k={k:2d}  Y_k >= {y:.3e}"
            + (f'   article {N[k-1]:.2g}  {"ok" if y>=N[k-1] else "SMALLER"}' if k <= 14 else "")
        )
if "chain" in op:
    k = int(op["chain"])
    y, f, i = Y[k - 1]
    q = (f, i)
    print("chain with the least stretch:")
    while k > 0 and q:
        e = C[k - 1][q]
        goal = "exit from Z, any arrival" if e[0] == 65535 else f"arrival at line {e[0]} classes {e[1]} to {e[2]}"
        print(
            f"   line {q[0]} (x {F[q[0]][0]:.7f}, y {F[q[0]][2]:.6f}) d={max(bounds_[q[1]],H[q[0]]):.3g}: x{e[3]:.3g} {goal}"
        )
        q = e[4]
        k -= 1
