"""t9 -- Section 6 of main.tex (Counting zero-margin edge directions). Tests, not proofs.

(1) Lemma 6.1 (random copies): P[C in copy of H] = l c_l(H) / ((n)_{l/2})^2, by exhaustive enumeration of all pairs of
    injections for small H and n.
(2) Cycles of subdivisions: c_{(2t+1)j}(H^(t)) = c_j(H), all other lengths 0 (used in the proof of Theorem 1.6(b)).
(3) n = 4: exact minimum number of cycles hitting every graph G on a 3x3 or 4x4 block with a perfect matching, no forced
    edge and beta(G) > s (the conditions of Theorem 1.5(b)); expected 32, 3, 2, 1 for s = 2, 3, 4, 5 (Remark 6.2(i)),
    and the union bound of Theorem 1.6(a) for one isomorphism type must not exceed the exact minimum.
(4) Constants of Theorem 1.6(b) with d = 402, rho = 0.076: least n = 2^a where the construction applies, and the
    inequality chain of the proof on a grid of (n, s).
(5) Remark 6.2(ii): in the layered path graph, the union of two complementary paths contains exactly two paths, and the
    2^(m-1) difference vectors are pairwise non-parallel.
"""
import itertools
from fractions import Fraction
from math import perm, log, floor, comb

OK = True


def check(cond, msg):
    global OK
    OK &= bool(cond)
    print(("ok   " if cond else "FAIL ") + msg)


# ---------------------------------------------------------------- (1), (2)
def cycles(edges, N):
    """Ensemble des cycles (frozenset d'aretes (r, c)) d'un graphe biparti N x N."""
    adj = {}
    for r, c in edges:
        adj.setdefault(("r", r), set()).add(("c", c))
        adj.setdefault(("c", c), set()).add(("r", r))
    found = set()
    verts = sorted(adj)
    for s in verts:
        # chemins simples depuis s n'utilisant que des sommets > s (pour ne compter chaque cycle qu'une fois)
        stack = [(s, [s])]
        while stack:
            v, path = stack.pop()
            for w in adj[v]:
                if w == s and len(path) >= 4:
                    cyc = path + [s]
                    es = frozenset(
                        (a[1], b[1]) if a[0] == "r" else (b[1], a[1]) for a, b in zip(cyc, cyc[1:])
                    )
                    found.add(es)
                elif w not in path and w > s:
                    stack.append((w, path + [w]))
    return found


def check_identity(H_edges, N, n, label):
    cyc_H = cycles(H_edges, N)
    by_len = {}
    for c in cyc_H:
        by_len[len(c)] = by_len.get(len(c), 0) + 1
    ok = True
    for L, cL in sorted(by_len.items()):
        if L // 2 > n:
            continue
        # cycle fixe C de longueur L dans K_{n,n} : lignes 0..L/2-1, colonnes 0..L/2-1
        m = L // 2
        C = set()
        for i in range(m):
            C.add((i, i))
            C.add((i, (i + 1) % m) if m > 1 else (i, i))
        if len(C) != L:  # m = 2 : cycle de longueur 4 = bloc 2x2 complet
            C = {(0, 0), (0, 1), (1, 0), (1, 1)}
        hits = 0
        total = 0
        for phi in itertools.permutations(range(n), N):
            for psi in itertools.permutations(range(n), N):
                total += 1
                G = {(phi[r], psi[c]) for r, c in H_edges}
                if C <= G:
                    hits += 1
        emp = Fraction(hits, total)
        pred = Fraction(L * cL, perm(n, m) ** 2)
        ok &= emp == pred
        check(emp == pred, f"Lemma 6.1  {label:<16} n={n} l={L:2d} c_l(H)={cL:3d}  enumeration={emp}  formula={pred}")
    return ok


def subdivide(H_edges, k, t):
    """t-subdivision alternee (article E, section 5). Lignes 0..k-1 = U, colonnes 0..k-1 = V."""
    rows, cols = k, k
    E = []
    for (u, v) in H_edges:
        cs = list(range(cols, cols + t)); cols += t
        rs = list(range(rows, rows + t)); rows += t
        # u - c1 - r1 - c2 - r2 - ... - ct - rt - v
        E.append((u, cs[0]))
        for s in range(t):
            E.append((rs[s], cs[s]))
            if s + 1 < t:
                E.append((rs[s], cs[s + 1]))
        E.append((rs[-1], v))
    assert rows == cols
    return E, rows



K33 = [(i, j) for i in range(3) for j in range(3)]
C6 = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)]
K22 = [(0, 0), (0, 1), (1, 0), (1, 1)]
for nn in (3, 4, 5):
    check_identity(K33, 3, nn, "K33")
    check_identity(C6, 3, nn, "C6")
S_, N_ = subdivide(K22, 2, 1)
check_identity(S_, N_, 6, "K22^(1) = C12")
for name, H, k in (("K22", K22, 2), ("K33", K33, 3)):
    base = {}
    for c in cycles(H, k):
        base[len(c)] = base.get(len(c), 0) + 1
    for t in (1, 2):
        S_, N_ = subdivide(H, k, t)
        sub = {}
        for c in cycles(S_, N_):
            sub[len(c)] = sub.get(len(c), 0) + 1
        check(sub == {(2 * t + 1) * L: v for L, v in base.items()}, f"cycles of {name}^({t}) (N={N_}): {dict(sorted(sub.items()))}")

# ---------------------------------------------------------------- (3)
n = 4
CELLS = [(i, j) for i in range(n) for j in range(n)]


def bit(r, c):
    return 1 << (r * n + c)


def perm_masks(rows, cols):
    return [sum(bit(r, c) for r, c in zip(rows, p)) for p in itertools.permutations(cols)]


PM_CACHE = {}


def pms(rows, cols):
    key = (tuple(rows), tuple(cols))
    if key not in PM_CACHE:
        PM_CACHE[key] = perm_masks(rows, cols) if rows else [0]
    return PM_CACHE[key]


def pm_count(mask, rows, cols):
    return sum(1 for p in pms(rows, cols) if p & mask == p)


def beta(mask, rows, cols):
    N = len(rows)
    total = pm_count(mask, rows, cols)
    best = 0
    for k in range(1, N + 1):
        if not (N / 3 < k <= 2 * N / 3):
            continue
        for R in itertools.combinations(rows, k):
            Rb = tuple(r for r in rows if r not in R)
            for C in itertools.combinations(cols, k):
                Cb = tuple(c for c in cols if c not in C)
                a = pm_count(mask, R, C)
                if a:
                    best = max(best, a * pm_count(mask, Rb, Cb))
    return total / best if best else float("inf")


def all_cycles():
    cyc = set()
    for m in range(2, n + 1):
        for R in itertools.combinations(range(n), m):
            for C in itertools.combinations(range(n), m):
                for pr in itertools.permutations(R):
                    if pr[0] != R[0]:
                        continue
                    for pc in itertools.permutations(C):
                        es = set()
                        for i in range(m):
                            es.add((pr[i], pc[i]))
                            es.add((pr[(i + 1) % m], pc[i]))
                        if len(es) == 2 * m:
                            cyc.add(sum(bit(r, c) for r, c in es))
    return sorted(cyc, key=lambda c: (bin(c).count("1"), c))


def family():
    """(masque, lignes, colonnes) : tous les G sans arete forcee, avec couplage parfait, sur un bloc 3x3 ou 4x4."""
    fam = []
    for N in (3, 4):
        for rows in itertools.combinations(range(n), N):
            for cols in itertools.combinations(range(n), N):
                P = pms(rows, cols)
                block = [bit(r, c) for r in rows for c in cols]
                for sel in range(1, 1 << len(block)):
                    U = 0
                    for i, bb in enumerate(block):
                        if sel >> i & 1:
                            U |= bb
                    M = [p for p in P if p & U == p]
                    if len(M) < 2:
                        continue
                    union, inter = 0, M[0]
                    for p in M:
                        union |= p
                        inter &= p
                    if union == U and inter == 0:
                        fam.append((U, rows, cols))
    return fam


def min_hitting(Gs, cycles):
    hit = [[j for j, c in enumerate(cycles) if c & G == c] for G in Gs]
    best = [len(cycles) + 1, None]

    def rec(chosen, remaining):
        if len(chosen) >= best[0]:
            return
        if not remaining:
            best[0], best[1] = len(chosen), list(chosen)
            return
        # borne inferieure : G restants deux a deux sans cycle commun (glouton)
        used, lb = set(), 0
        for g in sorted(remaining, key=lambda g: len(hit[g])):
            if used.isdisjoint(hit[g]):
                used.update(hit[g])
                lb += 1
        if len(chosen) + lb >= best[0]:
            return
        i = min(remaining, key=lambda g: len(hit[g]))
        for j in sorted(hit[i], key=lambda j: -sum(j in hit[g] for g in remaining)):
            rec(chosen + [j], [g for g in remaining if j not in hit[g]])

    rec([], list(range(len(Gs))))
    return best



cyc = all_cycles()
fam = family()
betas = [(G, r, c, beta(G, r, c)) for G, r, c in fam]
check(len(cyc) == 204 and len(fam) == 7347, f"n=4: {len(cyc)} cycles of K44, {len(fam)} graphs G")
expected = {2: 32, 3: 3, 4: 2, 5: 1}
for s in (2, 3, 4, 5):
    Fs = sorted({G for G, _, _, b in betas if b > s}, key=lambda m: bin(m).count("1"))
    Fs_min = []
    for G in Fs:
        if not any(H & G == H for H in Fs_min):
            Fs_min.append(G)
    k, sol = min_hitting(Fs_min, cyc)
    check(k == expected[s], f"n=4, s={s}: |F_s|={len(Fs)}, minimal={len(Fs_min)}, exact minimum number of directions = {k}")
    # union bound of Theorem 1.6(a) for each isomorphism type in F_s (via each G itself as H)
    worst = 0
    for G in Fs_min:
        rows = sorted({i for i in range(n) for j in range(n) if G >> (i * n + j) & 1})
        cs = [c for c in cyc if c & G == c]
        lens = {}
        for c in cs:
            L = bin(c).count("1")
            lens[L] = lens.get(L, 0) + 1
        lb = min(Fraction(perm(n, L // 2) ** 2, L * cL) for L, cL in lens.items())
        worst = max(worst, lb)
    check(worst <= k, f"n=4, s={s}: best union bound of Thm 1.6(a) over the graphs of F_s = {float(worst):.2f} <= exact {k}")

# ---------------------------------------------------------------- (4)
d, rho = 402, 0.076
for a in (2, 10, 50):
    nn = 2
    while True:
        k = 16 * (a * log(nn) / rho + 1)
        if nn >= 4 * k * (1 + d):
            break
        nn *= 2
    print(f"     s = n^{a}: the proof of Theorem 1.6(b) applies from n = 2^{round(log(nn, 2))}")
good = True
for e in range(26, 60, 3):
    nn = 2.0 ** e
    for a in (1, 2, 10, 50):
        ln_s = a * log(nn)
        k = 16 * (ln_s / rho + 1)
        if nn < 4 * k * (1 + d):
            continue
        t = floor((nn / (2 * k) - 1) / d)
        N = k * (1 + d * t)
        good &= t >= nn / (4 * k * d) and N <= nn / 2 and d * (2 / nn) ** (2 * t + 1) <= 1 and 8 * t + 3 >= 2 * nn / (k * d)
        # term for l = (2t+1) j, j >= 4, against the stated bound, in logarithms
        for j in (4, 6, 10, 40):
            lhs = log((2 * t + 1) * k) + (j - 1) * log(d) + (2 * t + 1) * j * log(2 / nn)
            rhs = log(nn / 2) + 3 * log(d) + 4 * (2 * t + 1) * log(2 / nn)
            good &= lhs <= rhs + 1e-9
check(good, "inequality chain of the proof of Theorem 1.6(b) on the grid n = 2^26..2^59, s = n^1, n^2, n^10, n^50")

# ---------------------------------------------------------------- (5)
for m in (2, 3, 5, 8):
    def edges(x):
        p = [("a", 0)] + [(k + 1, x[k]) for k in range(m)] + [("z", 0)]
        return frozenset(zip(p, p[1:]))
    dirs = set()
    two = True
    for x in itertools.product((0, 1), repeat=m):
        if x[0] == 1:
            continue
        xb = tuple(1 - v for v in x)
        U = edges(x) | edges(xb)
        inside = [y for y in itertools.product((0, 1), repeat=m) if edges(y) <= U]
        two &= sorted(inside) == sorted([x, xb])
        dirs.add((frozenset(edges(x) - edges(xb)), frozenset(edges(xb) - edges(x))))
    check(two and len(dirs) == 2 ** (m - 1), f"path polytope m={m}: {len(dirs)} pairwise non-parallel edges between complementary paths")

print("ALL PASS" if OK else "SOME TEST FAILED")
raise SystemExit(0 if OK else 1)
