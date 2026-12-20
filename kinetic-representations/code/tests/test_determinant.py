"""Lemma 4.2 (determinantal projection), exact symbolic checks on random integer G:
  chi = sum_J det(G_J)^2 prod_{i not in J} y_i = (-1)^n det S,
  K   = sum_J det(G_J)^2 prod_{i not in J} y_i G G_J^{-1} E_J = (-1)^n G [adj S]_{21},
  K G = chi G,  K = chi * G (G^T D^{-1} G)^{-1} G^T D^{-1}  (Shahshahani projection),
  K is 'kinetic': entry (i,j), i != j, divisible by y_i; diagonal entries have
  nonnegative coefficients... (we check the precise statement used: for every J,
  row i of G G_J^{-1} E_J is e_i^T when i in J)."""
import random
from itertools import combinations
import sympy as sp

random.seed(7)
for (m, n) in [(3, 1), (4, 2), (5, 2), (5, 3), (6, 3)]:
    for trial in range(2):
        while True:
            G = sp.Matrix(m, n, lambda i, j: random.randint(-3, 3))
            if G.rank() == n and all(any(G[i, j] for j in range(n)) for i in range(m)):
                break
        y = sp.symbols(f"y0:{m}", positive=True)
        D = sp.diag(*y)
        chi = 0
        K = sp.zeros(m, m)
        for J in combinations(range(m), n):
            GJ = G.extract(list(J), list(range(n)))
            dJ = GJ.det()
            if dJ == 0:
                continue
            w = dJ**2 * sp.Mul(*[y[i] for i in range(m) if i not in J])
            chi += w
            EJ = sp.zeros(n, m)
            for r, i in enumerate(J):
                EJ[r, i] = 1
            M = G * GJ.inv() * EJ
            for i in J:   # rows in J give the identity row
                assert list(M.row(i)) == [1 if c == i else 0 for c in range(m)]
            K += w * M
        S = sp.BlockMatrix([[D, G], [G.T, sp.zeros(n, n)]]).as_explicit()
        assert sp.expand(chi - (-1)**n * S.det(method="berkowitz")) == 0
        adj = S.adjugate(method="berkowitz")
        K2 = (-1)**n * G * adj[m:, :m]
        assert (K - K2).applyfunc(sp.expand) == sp.zeros(m, m)
        assert (K * G - chi * G).applyfunc(sp.expand) == sp.zeros(m, n)
        Sig = G.T * D.inv() * G
        K3 = chi * G * Sig.inv() * G.T * D.inv()
        assert (K - K3).applyfunc(lambda e: sp.simplify(e)) == sp.zeros(m, m)
        # kinetic structure of K: off-diagonal entry (i,j) divisible by y_i
        for i in range(m):
            for j in range(m):
                if i != j and K[i, j] != 0:
                    assert sp.rem(sp.Poly(sp.expand(K[i, j]), *y), sp.Poly(y[i], *y)).is_zero
        print(f"m={m}, n={n}, trial {trial}: chi, K, adjugate, projection identities verified")
print("determinantal identities passed")
