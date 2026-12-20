"""Shared code for the tests of paper I.

Contents
  * exact linear algebra over Fractions (PSD / PD tests, consistent solves)
  * the algorithm of Theorem A (root-system closure, Dynkin type, coordinates,
    weighted perfect matching for types A/D, dynamic programming for type E)
  * brute force references
  * gadget utilities (cost tables, rigidity, path Schur weights, certificates)
"""
from fractions import Fraction
from itertools import combinations, product
import numpy as np
import networkx as nx

# ---------------------------------------------------------------- exact algebra


def to_frac_matrix(M):
    return [[Fraction(x) for x in row] for row in M]


def is_psd_exact(M):
    """Symmetric PSD test by Gaussian elimination with diagonal pivots (exact)."""
    M = to_frac_matrix(M)
    n = len(M)
    active = list(range(n))
    while active:
        k = active[0]
        piv = M[k][k]
        if piv < 0:
            return False
        if piv == 0:
            if any(M[k][j] != 0 for j in active):
                return False
            active.pop(0)
            continue
        rest = active[1:]
        for i in rest:
            f = M[i][k] / piv
            if f:
                for j in rest:
                    M[i][j] -= f * M[k][j]
        active = rest
    return True


def is_pd_exact(M):
    """Positive definiteness by exact LDL^T (all pivots > 0)."""
    M = to_frac_matrix(M)
    n = len(M)
    for k in range(n):
        piv = M[k][k]
        if piv <= 0:
            return False, k, piv
        for i in range(k + 1, n):
            f = M[i][k] / piv
            if f:
                for j in range(k + 1, n):
                    M[i][j] -= f * M[k][j]
    return True, None, min(M[k][k] for k in range(n)) if n else None


def solve_consistent(G, y):
    """Some rational solution c of G c = y (G square, system assumed consistent)."""
    n = len(G)
    M = [[Fraction(G[i][j]) for j in range(n)] + [Fraction(y[i])] for i in range(n)]
    piv_cols = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv_cols.append(c)
        r += 1
    for i in range(r, n):
        assert M[i][n] == 0, "inconsistent system"
    sol = [Fraction(0)] * n
    for i, c in enumerate(piv_cols):
        sol[c] = M[i][n]
    return sol


def rank_exact(rows):
    M = to_frac_matrix(rows)
    if not M:
        return 0
    m = len(M[0])
    r = 0
    for c in range(m):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            f = M[i][c] / M[r][c]
            if f:
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


# ---------------------------------------------------------------- brute force


def energy(A, h, s):
    n = len(s)
    return sum(A[i][j] * s[i] * s[j] for i in range(n) for j in range(n)) + sum(Fraction(h[i]) * s[i] for i in range(n))


def brute_min(A, h):
    A = np.asarray(A, dtype=np.int64)
    n = A.shape[0]
    hh = [Fraction(x) for x in h]
    best = None
    S = np.array(list(product((1, -1), repeat=n)), dtype=np.int64)
    quad = np.einsum('ki,ij,kj->k', S, A, S)
    # exact field part with Fractions: common denominator
    den = 1
    for x in hh:
        den = den * x.denominator // np.gcd(den, x.denominator)
    hi = np.array([int(x * den) for x in hh], dtype=object)
    lin = S.astype(object).dot(hi)
    tot = quad.astype(object) * den + lin
    k = int(np.argmin(tot))
    return Fraction(int(tot[k]), den), tuple(int(x) for x in S[k])


# ---------------------------------------------------------------- Theorem A


def closure(G):
    """Orbit of the generators (rows of G) under reflections in the generators.
    Vectors are represented by their inner products with the generators."""
    n = len(G)
    Gr = [tuple(int(x) for x in row) for row in G]
    seen = set()
    todo = []
    for i in range(n):
        for sgn in (1, -1):
            v = tuple(sgn * x for x in Gr[i])
            if v not in seen:
                seen.add(v)
                todo.append(v)
    while todo:
        v = todo.pop()
        for j in range(n):
            if v[j]:
                w = tuple(a - v[j] * b for a, b in zip(v, Gr[j]))
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
    return seen


def lex_positive(v):
    for x in v:
        if x:
            return x > 0
    return False


def dynkin_type(G):
    """Return (type, rank, simple roots as y-vectors in Dynkin order, coefficients map)."""
    roots = closure(G)
    pos = [v for v in roots if lex_positive(v)]
    posset = set(pos)
    sums = set()
    for a, b in combinations(pos, 2):
        sums.add(tuple(x + y for x, y in zip(a, b)))
    simple = [v for v in pos if v not in sums]
    r = len(simple)
    # inner products between simple roots: <a,b> = c_a^T y_b with G c_a = y_a
    cs = [solve_consistent(G, a) for a in simple]
    ip = [[sum(c * y for c, y in zip(cs[i], simple[j])) for j in range(r)] for i in range(r)]
    for i in range(r):
        assert ip[i][i] == 2
    D = nx.Graph()
    D.add_nodes_from(range(r))
    for i, j in combinations(range(r), 2):
        assert ip[i][j] in (0, -1), ip[i][j]
        if ip[i][j] == -1:
            D.add_edge(i, j)
    assert nx.is_connected(D) and nx.is_tree(D)
    degs = dict(D.degree())
    branch = [v for v in D if degs[v] >= 3]
    nroots = len(roots)
    if not branch:
        ends = [v for v in D if degs[v] <= 1]
        order = list(nx.shortest_path(D, ends[0], ends[-1])) if r > 1 else [0]
        assert nroots == r * (r + 1)
        return 'A', r, [simple[v] for v in order], nroots
    assert len(branch) == 1 and degs[branch[0]] == 3
    b = branch[0]
    arms = []
    for nb in D.neighbors(b):
        arm = [nb]
        prev, cur = b, nb
        while True:
            nxt = [x for x in D.neighbors(cur) if x != prev]
            if not nxt:
                break
            prev, cur = cur, nxt[0]
            arm.append(cur)
        arms.append(arm)
    arms.sort(key=len)
    lens = tuple(len(a) for a in arms)
    if lens[0] == 1 and lens[1] == 1:
        # D_r : long arm (tip..), branch, two short arms
        long_arm = list(reversed(arms[2]))
        order = long_arm + [b, arms[0][0], arms[1][0]]
        assert nroots == 2 * r * (r - 1)
        return 'D', r, [simple[v] for v in order], nroots
    typ = {(1, 2, 2): 'E6', (1, 2, 3): 'E7', (1, 2, 4): 'E8'}[lens]
    assert nroots == {'E6': 72, 'E7': 126, 'E8': 240}[typ]
    return typ, r, None, nroots


def coordinates(G, typ, r, simple):
    """Columns r_i as integer vectors (a e_u + b e_w) in Z^{r+1} (A) or Z^r (D)."""
    n = len(G)
    m = r + 1 if typ == 'A' else r
    std = []
    for k in range(r):
        v = [0] * m
        if typ == 'A' or k < r - 1:
            v[k], v[k + 1] = 1, -1
        else:
            v[r - 2], v[r - 1] = 1, 1
        std.append(v)
    # solve y(r_i) = sum_k c_k y(alpha_k): simple roots are independent
    Y = [[Fraction(simple[k][j]) for k in range(r)] for j in range(n)]  # n x r
    vecs = []
    for i in range(n):
        target = [Fraction(G[i][j]) for j in range(n)]
        c = least_solve(Y, target)
        assert all(x.denominator == 1 for x in c)
        v = [sum(int(c[k]) * std[k][t] for k in range(r)) for t in range(m)]
        vecs.append(v)
    # check Gram
    for i in range(n):
        for j in range(n):
            assert sum(a * b for a, b in zip(vecs[i], vecs[j])) == G[i][j]
    return vecs, m


def least_solve(Y, t):
    """Unique solution c of Y c = t (Y has full column rank, system consistent)."""
    n, r = len(Y), len(Y[0])
    M = [row[:] + [t[i]] for i, row in enumerate(Y)]
    piv = []
    row = 0
    for c in range(r):
        p = next((i for i in range(row, n) if M[i][c] != 0), None)
        assert p is not None
        M[row], M[p] = M[p], M[row]
        pv = M[row][c]
        M[row] = [x / pv for x in M[row]]
        for i in range(n):
            if i != row and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[row])]
        piv.append(c)
        row += 1
    for i in range(row, n):
        assert M[i][r] == 0
    return [M[i][r] for i in range(r)]


def matching_solver(vecs, h):
    """min_s ||sum s_i v_i||^2 + h^T s for v_i = a e_u + b e_w (u != w), via min-cost perfect matching."""
    n = len(vecs)
    hh = [Fraction(x) for x in h]
    den = 1
    for x in hh:
        den = den * x.denominator // np.gcd(den, x.denominator)
    inc = []
    m = len(vecs[0])
    deg = [0] * m
    for v in vecs:
        sup = [(t, v[t]) for t in range(m) if v[t]]
        assert len(sup) == 2 and all(abs(x) == 1 for _, x in sup)
        inc.append(sup)
        for t, _ in sup:
            deg[t] += 1
    Gm = nx.Graph()
    costs = {}

    def f(t, k):
        return (2 * k - deg[t]) ** 2

    slots = {t: [('slot', t, j) for j in range(1, deg[t] + 1)] for t in range(m)}
    allslots = [x for t in range(m) for x in slots[t]]
    for a, b in combinations(allslots, 2):
        costs[(a, b)] = 0
    npriv = 0
    for i, sup in enumerate(inc):
        (u, a), (w, b) = sup
        tu, tw = ('term', i, 0), ('term', i, 1)
        for j in range(1, deg[u] + 1):
            costs[(tu, slots[u][j - 1])] = den * (f(u, j) - f(u, j - 1)) + int(2 * a * hh[i] * den)
        for j in range(1, deg[w] + 1):
            costs[(tw, slots[w][j - 1])] = den * (f(w, j) - f(w, j - 1))
        if a == b:
            costs[(tu, tw)] = 0
        else:
            p = ('priv', i)
            costs[(p, tu)] = 0
            costs[(p, tw)] = 0
            npriv += 1
    if npriv % 2:
        d = ('dummy',)
        for x in allslots:
            costs[(d, x)] = 0
    big = 1 + sum(abs(c) for c in costs.values())
    for (x, y), c in costs.items():
        Gm.add_edge(x, y, weight=big - c)
    M = nx.max_weight_matching(Gm, maxcardinality=True)
    assert 2 * len(M) == Gm.number_of_nodes(), "no perfect matching"
    mate = {}
    for x, y in M:
        mate[x] = y
        mate[y] = x
    s = []
    for i, sup in enumerate(inc):
        (u, a), (w, b) = sup
        selected_u = mate[('term', i, 0)][0] == 'slot'
        s.append(a if selected_u else -a)
    total = sum(costs[(x, y)] if (x, y) in costs else costs[(y, x)] for x, y in M)
    # value predicted by the matching: total/den + sum f(0) - sum a_i h_i
    pred = Fraction(total, den) + sum(f(t, 0) for t in range(m)) - sum(inc[i][0][1] * hh[i] for i in range(n))
    S = [sum(s[i] * vecs[i][t] for i in range(n)) for t in range(m)]
    val = sum(x * x for x in S) + sum(hh[i] * s[i] for i in range(n))
    assert val == pred, (val, pred)
    return val, tuple(s)


def e_dp(G, h):
    """Dynamic programming over inner products with an independent set J of generators."""
    n = len(G)
    hh = [Fraction(x) for x in h]
    J = []
    for i in range(n):
        if rank_exact([G[j] for j in J + [i]]) > len(J):
            J.append(i)
    GJ = [[Fraction(G[a][b]) for b in J] for a in J]
    states = {tuple(0 for _ in J): (Fraction(0), ())}
    for i in range(n):
        new = {}
        row = [G[i][j] for j in J]
        for key, (c, s) in states.items():
            for si in (1, -1):
                k2 = tuple(x + si * y for x, y in zip(key, row))
                c2 = c + hh[i] * si
                if k2 not in new or c2 < new[k2][0]:
                    new[k2] = (c2, s + (si,))
        states = new
    best = None
    for key, (c, s) in states.items():
        z = least_solve(GJ, [Fraction(x) for x in key])
        nrm = sum(zz * Fraction(x) for zz, x in zip(z, key))
        tot = nrm + c
        if best is None or tot < best[0]:
            best = (tot, s)
    return best


def ade_min(A, h):
    """Theorem A: exact min of s^T A s + h^T s when A integer symmetric, zero diagonal, A+2I PSD."""
    A = [[int(x) for x in row] for row in A]
    n = len(A)
    G = [[A[i][j] + (2 if i == j else 0) for j in range(n)] for i in range(n)]
    assert is_psd_exact(G)
    Gx = nx.Graph()
    Gx.add_nodes_from(range(n))
    for i, j in combinations(range(n), 2):
        if A[i][j]:
            Gx.add_edge(i, j)
    total = Fraction(0)
    s = [0] * n
    types = []
    for comp in nx.connected_components(Gx):
        comp = sorted(comp)
        Gc = [[G[i][j] for j in comp] for i in comp]
        hc = [h[i] for i in comp]
        typ, r, simple, nroots = dynkin_type(Gc)
        types.append(typ if typ.startswith('E') else typ + str(r))
        if typ in ('A', 'D'):
            vecs, m = coordinates(Gc, typ, r, simple)
            val, sc = matching_solver(vecs, hc)
        else:
            val, sc = e_dp(Gc, hc)
        total += val - 2 * len(comp)
        for i, x in zip(comp, sc):
            s[i] = x
    assert energy(A, h, s) == total
    return total, tuple(s), types


# ---------------------------------------------------------------- root systems for instance generation


def roots_A(r):
    out = []
    for u, w in combinations(range(r + 1), 2):
        v = [0] * (r + 1)
        v[u], v[w] = 1, -1
        out += [v, [-x for x in v]]
    return out


def roots_D(r):
    out = []
    for u, w in combinations(range(r), 2):
        for a, b in product((1, -1), repeat=2):
            v = [0] * r
            v[u], v[w] = a, b
            out.append(v)
    return out


def roots_E8_doubled():
    """E8 roots with coordinates doubled (integers); inner product = dot/4."""
    out = []
    for u, w in combinations(range(8), 2):
        for a, b in product((2, -2), repeat=2):
            v = [0] * 8
            v[u], v[w] = a, b
            out.append(v)
    for signs in product((1, -1), repeat=8):
        if sum(1 for x in signs if x < 0) % 2 == 0:
            out.append(list(signs))
    assert len(out) == 240
    return out


def gram_from(vecs, scale=1):
    n = len(vecs)
    return [[sum(a * b for a, b in zip(vecs[i], vecs[j])) // scale for j in range(n)] for i in range(n)]


def subsystem_E(k):
    """Roots of E_k (k=6,7,8) inside doubled E8 coordinates."""
    R = roots_E8_doubled()
    if k == 8:
        return R
    # E7: roots orthogonal to the root a=(2,2,0,...)/2*... ; E6: orthogonal to an A2
    a = [2, 2, 0, 0, 0, 0, 0, 0]
    R7 = [v for v in R if sum(x * y for x, y in zip(v, a)) == 0]
    if k == 7:
        assert len(R7) == 126
        return R7
    b = [0, -2, 2, 0, 0, 0, 0, 0]  # a.b = -4 -> inner product -1: a,b span A2
    R6 = [v for v in R7 if sum(x * y for x, y in zip(v, b)) == 0]
    assert len(R6) == 72
    return R6


# ---------------------------------------------------------------- gadgets


def cost_table(n, edges, ports, signs=None):
    """c(x) = min number of frustrated edges given port colours x (bits)."""
    idx = np.arange(1 << n, dtype=np.int64)
    cost = np.zeros(1 << n, dtype=np.int64)
    for k, (i, j) in enumerate(edges):
        diff = ((idx >> i) ^ (idx >> j)) & 1
        neg = signs is not None and signs[k] < 0
        cost += diff if neg else (1 - diff)
    key = np.zeros(1 << n, dtype=np.int64)
    for t, p in enumerate(ports):
        key |= ((idx >> p) & 1) << t
    tab = np.full(1 << len(ports), 10**9, dtype=np.int64)
    np.minimum.at(tab, key, cost)
    return tab


def is_rigid(tab):
    m = tab.min()
    arg = [i for i in range(len(tab)) if tab[i] == m]
    return len(arg) == 2 and arg[0] + arg[1] == len(tab) - 1


def adjacency(n, edges, signs=None):
    A = [[0] * n for _ in range(n)]
    for k, (i, j) in enumerate(edges):
        s = 1 if signs is None else signs[k]
        A[i][j] = A[j][i] = s
    return A


def path_minors(T, L):
    """d_0..d_{L-1} for the path determinants det(T I + A_{P_j})."""
    d = [Fraction(1), Fraction(T)]
    while len(d) < L:
        d.append(T * d[-1] - d[-2])
    return d


def b_L(T, L):
    d = path_minors(T, L)
    return (d[L - 2] + 1) / d[L - 1]


def block_certificate(A, ports, T, L):
    """Exact check that T I + A - b_L(T) D_P is positive definite; returns smallest LDL pivot."""
    T = Fraction(T)
    b = b_L(T, L)
    n = len(A)
    M = [[Fraction(A[i][j]) + (T if i == j else 0) - (b if (i == j and i in ports) else 0)
          for j in range(n)] for i in range(n)]
    ok, _, piv = is_pd_exact(M)
    d = path_minors(T, L)
    assert all(x > 0 for x in d)
    return ok, piv, b


def threshold_float(A, ports, lo=2.0, hi=3.0, it=80):
    A = np.asarray(A, dtype=float)
    n = A.shape[0]
    D = np.zeros((n, n))
    for p in ports:
        D[p, p] = 1

    def g(T):
        r = (T - np.sqrt(T * T - 4)) / 2
        return np.linalg.eigvalsh(A - r * D)[0] + T
    if g(lo + 1e-12) > 0:
        return lo
    for _ in range(it):
        mid = (lo + hi) / 2
        if g(mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi


def k5_satellite():
    """K5 on 0..4 plus satellite 5 joined to the ports 0,1,2."""
    edges = list(combinations(range(5), 2)) + [(0, 5), (1, 5), (2, 5)]
    return 6, edges, (0, 1, 2)


def k6_ladder_gadget(k):
    """K5+satellite core whose three ports feed k consecutive K6 relays.
    Returns n, edges, ports (the three outputs of the last relay)."""
    n, edges, wires = 6, list(combinations(range(5), 2)) + [(0, 5), (1, 5), (2, 5)], [0, 1, 2]
    for _ in range(k):
        blk = list(range(n, n + 6))
        n += 6
        edges += list(combinations(blk, 2))
        edges += [(wires[t], blk[t]) for t in range(3)]
        wires = blk[3:]
    return n, edges, tuple(wires)


def k4_ladder_gadget(k):
    """K5+satellite: port 0 kept, ports 1,2 bundled through k K4 relays."""
    n, edges = 6, list(combinations(range(5), 2)) + [(0, 5), (1, 5), (2, 5)]
    wires = [1, 2]
    for _ in range(k):
        blk = list(range(n, n + 4))
        n += 4
        edges += list(combinations(blk, 2))
        edges += [(wires[t], blk[t]) for t in range(2)]
        wires = blk[2:]
    return n, edges, (0, wires[0], wires[1])
