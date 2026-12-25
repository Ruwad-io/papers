"""Exact check of the refined upper bound (Theorem thm:upper, adaptive form).

Claim checked.  For a polytope with simple facet arrangement, d = m - n, and
beta_L = ceil(B_L) + 1 for each circuit L, the recursive construction

    Psi_C = 1                                   if the rows of C are independent,
    Psi_C = sum_{c y^gamma in Theta_L} c y^gamma Psi_{C \\ supp gamma}   (L a circuit inside C)

gives Psi = Psi_[m] in R_{>=0}[y] with
  (i)   Psi(g(x)) = 1 identically,
  (ii)  every monomial has an independent complement of its support,
  (iii) deg Psi <= sum of the d largest beta_L  (<= sum over all circuits, the old bound),
and the lift W = sum_monomials c y^gamma G G_J^{-1} E_J Wtilde satisfies (K), (C), (E)
with degree <= deg Wtilde + (iii).
All arithmetic is exact (sympy rationals).
"""
import itertools, math, random, sys, functools
print = functools.partial(print, flush=True)
import sympy as sp

def analyse(name, G, b, rule="min", field="centre", verbose=True, cap=None):
    G = sp.Matrix(G); b = sp.Matrix(b)
    m, n = G.shape; d = m - n
    xs = sp.symbols(f"x0:{n}"); ys = sp.symbols(f"y0:{m}")
    X = sp.Matrix(xs)
    g = list(b + G * X)
    # vertices
    verts = []
    for J in itertools.combinations(range(m), n):
        GJ = G.extract(list(J), list(range(n)))
        if GJ.det() == 0: continue
        v = GJ.solve(-b.extract(list(J), [0]))
        sl = [(b[i] + (G[i, :] * v)[0]) for i in range(m)]
        if all(s >= 0 for s in sl):
            if not any(v == w for w, _ in verts):
                verts.append((v, sl))
    # every vertex simple and each inequality is a facet (n-1 dim): assumed by construction of examples
    def rank(S):
        return G.extract(sorted(S), list(range(n))).rank() if S else 0
    def independent(S):
        return rank(S) == len(S)
    # circuits
    circuits = []
    for k in range(2, n + 2):
        for S in itertools.combinations(range(m), k):
            if rank(S) == k - 1 and all(independent(set(S) - {i}) for i in S):
                circuits.append(frozenset(S))
    data = {}
    for L in circuits:
        Ls = sorted(L)
        mu = G.extract(Ls, list(range(n))).T.nullspace()[0]
        c = sum(mu[t] * b[Ls[t]] for t in range(len(Ls)))
        if c == 0:
            return None  # arrangement not simple
        nu = {Ls[t]: mu[t] / c for t in range(len(Ls))}
        assert sp.expand(sum(nu[i] * g[i] for i in Ls)) == 1
        neg = {i: -nu[i] for i in Ls if nu[i] < 0}
        aL = sum(nu[i] * ys[i] for i in Ls if nu[i] > 0)
        if not neg:
            data[L] = dict(B=sp.Integer(0), beta=1, Theta=sp.Poly(aL, *ys))
            continue
        vals = [sum(neg[i] * sl[i] for i in neg) for _, sl in verts]
        B = max(vals); assert B > 0
        vstar, slstar = verts[vals.index(B)]
        A = [i for i in range(m) if slstar[i] == 0]
        assert len(A) == n and independent(A), "vertex not simple"
        # B - b_L = sum_{i in A} pi_i g_i  (affine Farkas at the maximising vertex)
        grad = -sum((neg[i] * G[i, :] for i in neg), sp.zeros(1, n))
        pi = G.extract(A, list(range(n))).T.solve(grad.T)
        assert all(p >= 0 for p in pi)
        assert sp.expand(B - sum(neg[i] * g[i] for i in neg) - sum(pi[t] * g[A[t]] for t in range(n))) == 0
        K = math.ceil(B)
        if cap is not None and K + 1 > cap:
            return "big"
        r = sum(pi[t] * ys[A[t]] for t in range(n)) / B
        s = sum(neg[i] * ys[i] for i in neg) / B
        Th = aL * r**K + (K - B) * s * r**K + sum(sp.binomial(K + 1, j) * s**j * r**(K + 1 - j) for j in range(2, K + 2))
        data[L] = dict(B=B, beta=K + 1, Theta=sp.Poly(sp.expand(Th), *ys))
    for L, D in data.items():
        P = D["Theta"]
        assert all(c > 0 for c in P.coeffs())
        assert all(any(mon[i] > 0 for i in L) for mon in P.monoms())
        assert P.total_degree() <= D["beta"]
        assert sp.expand(P.as_expr().subs(dict(zip(ys, g)))) == 1
    betas = sorted((D["beta"] for D in data.values()), reverse=True)
    betas = [int(t) for t in betas]; old_bound = sum(betas)
    new_bound = sum(betas[:d])
    assert len(betas) >= d
    if cap is not None and new_bound > cap:
        return "big"
    # recursion
    memo = {}; maxdepth = [0]
    def Psi(C, depth=0):
        C = frozenset(C)
        maxdepth[0] = max(maxdepth[0], depth)
        if C in memo: return memo[C]
        if independent(C):
            res = {tuple([0] * m): sp.Integer(1)}
        else:
            inside = [L for L in circuits if L <= C]
            key = (lambda L: (data[L]["beta"], sorted(L)))
            L = min(inside, key=key) if rule == "min" else max(inside, key=key)
            res = {}
            for mon, c in data[L]["Theta"].terms():
                Cp = C - {i for i in range(m) if mon[i] > 0}
                nul = lambda S: len(S) - rank(S)
                assert nul(Cp) <= nul(C) - 1
                for mon2, c2 in Psi(Cp, depth + 1).items():
                    mm = tuple(a + b_ for a, b_ in zip(mon, mon2))
                    res[mm] = res.get(mm, 0) + c * c2
        memo[C] = res
        return res
    P = Psi(range(m))
    assert maxdepth[0] <= d
    assert all(c > 0 for c in P.values())
    for mon in P:
        assert independent([i for i in range(m) if mon[i] == 0])
    degPsi = int(max(sum(mon) for mon in P))
    assert degPsi <= new_bound <= old_bound
    Pexpr = sum(c * sp.prod([ys[i]**mon[i] for i in range(m)]) for mon, c in P.items())
    assert sp.expand(Pexpr.subs(dict(zip(ys, g)))) == 1
    # lift of a test field
    if field == "centre":
        cpt = sum((v for v, _ in verts), sp.zeros(n, 1)) / len(verts)
        F = cpt - X
        Wt = sp.Matrix([(b[i] + (G[i, :] * cpt)[0]) - ys[i] for i in range(m)])
    else:
        F, Wt = field(xs, ys)
    assert sp.simplify(Wt.subs(dict(zip(ys, g))) - G * F) == sp.zeros(m, 1)
    W = sp.zeros(m, 1)
    for mon, c in P.items():
        J = [i for i in range(m) if mon[i] == 0]
        for i in range(m):
            if len(J) == n: break
            if mon[i] > 0 and independent(J + [i]): J.append(i)
        J = sorted(J); assert len(J) == n
        GJinv = G.extract(J, list(range(n))).inv()
        W += c * sp.prod([ys[i]**mon[i] for i in range(m)]) * (G * GJinv * sp.Matrix([Wt[j] for j in J]))
    W = W.applyfunc(sp.expand)
    # (C)
    for ell in G.T.nullspace():
        assert sp.expand((ell.T * W)[0]) == 0
    # (K)
    degW = 0
    for i in range(m):
        Pi = sp.Poly(W[i], *ys)
        degW = int(max(degW, Pi.total_degree()))
        for mon, c in Pi.terms():
            assert c > 0 or mon[i] > 0, "not kinetic"
    # (E)
    assert (W.subs(dict(zip(ys, g))) - G * F).applyfunc(sp.expand) == sp.zeros(m, 1)
    degWt = int(max(sp.Poly(w, *ys).total_degree() for w in Wt))
    assert degW <= degWt + new_bound
    if verbose:
        print(f"{name:34s} m={m} n={n} d={d} circuits={len(circuits):3d} betas={betas} "
              f"old D_P={old_bound:3d} new D*_P={new_bound:3d} deg Psi={degPsi:3d} "
              f"deg lift={degW:3d} (<= {degWt}+{new_bound}) rule={rule}  OK")
    return dict(old=old_bound, new=new_bound, degPsi=degPsi, degW=degW)

def trapezoid(N):
    d_ = sp.Rational(1, N)
    G = [[1, 0], [-1, 0], [0, 1], [1, -1]]; b = [0, 1, 0, d_]
    def field(xs, ys):
        F = sp.Matrix([0, 1 - N * xs[1]])
        Wt = sp.Matrix([0, 0, 1 - N * ys[2], N * ys[0] - N * ys[3]])
        return F, Wt
    return G, b, field

def random_polygon(m, rng):
    """m tangent-like lines around the origin with small rational data; returns None if a line is redundant."""
    dirs = []
    base = [(3, 1), (1, 3), (-2, 3), (-3, 1), (-3, -2), (-1, -3), (2, -3), (3, -1), (1, 1), (-1, 2), (-2, -1), (1, -2)]
    idx = sorted(rng.sample(range(len(base)), m))
    G = [[-base[i][0], -base[i][1]] for i in idx]
    b = [sp.Integer(rng.randint(4, 9)) for _ in idx]
    return G, b

def is_proper(G, b):
    """each inequality defines an edge (two vertices on it) and polygon bounded: check through vertex enumeration."""
    G = sp.Matrix(G); b = sp.Matrix(b); m, n = G.shape
    verts = []
    for J in itertools.combinations(range(m), n):
        GJ = G.extract(list(J), list(range(n)))
        if GJ.det() == 0: continue
        v = GJ.solve(-b.extract(list(J), [0]))
        sl = [(b[i] + (G[i, :] * v)[0]) for i in range(m)]
        if all(s >= 0 for s in sl) and not any(v == w for w, _ in verts):
            verts.append((v, sl))
    for i in range(m):
        on = [v for v, sl in verts if sl[i] == 0]
        if len(on) < n: return False
        M = sp.Matrix.hstack(*[w - on[0] for w in on[1:]])
        if M.rank() < n - 1: return False
    for v, sl in verts:
        if sum(1 for s in sl if s == 0) != n: return False
    # boundedness: positive combination of rows equal to zero exists iff ... check via Gordan numerically simple: all examples surround 0
    return True

if __name__ == "__main__":
    print("== Trapezoids T_N (old bound N+3 for the partition, N+4 for the lift; new N+2 and N+3) ==")
    for N in range(2, 7):
        G, b, field = trapezoid(N)
        for rule in ("min", "max"):
            r = analyse(f"T_{N}", G, b, rule=rule, field=field)
            assert r["old"] == N + 3 and r["new"] == N + 2
    print("== Random polygons (small rational data; parallel pairs allowed) ==")
    rng = random.Random(20261218)
    done = 0; tried = 0
    while done < 8 and tried < 2000:
        tried += 1
        m = rng.choice([4, 5, 5, 6])
        G, b = random_polygon(m, rng)
        if not is_proper(G, b): continue
        try:
            r0 = analyse(f"polygon#{tried} m={m}", G, b, rule="min", verbose=False, cap=12)
        except AssertionError as e:
            if "vertex not simple" in str(e): continue
            raise
        if r0 is None or r0 == "big": continue  # not simple, or expansion too large for this check
        analyse(f"polygon#{tried}", G, b, rule="min")
        analyse(f"polygon#{tried}", G, b, rule="max")
        done += 1
    assert done >= 6, done
    print("== Three-dimensional examples ==")
    # tilted box: 6 facets, d = 3
    G = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [sp.Rational(1, 3), sp.Rational(1, 4), -1]]
    b = [0, 1, 0, 1, 0, 1]
    assert is_proper(G, b)
    analyse("tilted box", G, b, rule="min"); analyse("tilted box", G, b, rule="max")
    # simplex prism with tilted top: 5 facets, d = 2
    G = [[1, 0, 0], [0, 1, 0], [-1, -1, 0], [0, 0, 1], [sp.Rational(1, 2), 0, -1]]
    b = [0, 0, 1, 0, 1]
    assert is_proper(G, b)
    analyse("tilted prism", G, b, rule="min"); analyse("tilted prism", G, b, rule="max")
    print("ALL CHECKS PASSED")
