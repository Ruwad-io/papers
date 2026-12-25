"""Last-round checks for the 'nearly complete' part (general arity, Kruskal-Katona form).

A1  clique counts of random k-uniform hypergraphs (k = 2, 3, 4) against the
    Lovasz/Kruskal-Katona bound  N_y <= binom(x, y),  binom(x, k) = e,
    and the total  cl_k <= sum_{i<k} binom(n,i) + 2^ceil(x).
A2  Boolean k-CSP with missing k-sets (k = 3, 4): number of solutions <= cl_k(M)
    (brute force), and the prefix sets A_r.
A3  NAE-k-SAT (k = 3, 4): |A_r| <= cl_{k-1}(link of the pivot), solutions = 2 |A_{n-1} filtered|.
A4  sharpness: the padded instance with q = binom(m, k) missing k-sets has >= 2^m solutions.
A5  padding for NAE-k: equisatisfiable, count of missing k-sets.
Standard library only.
"""
import itertools, math, random, sys
from math import comb

random.seed(20261218)
OK = True
def check(name, cond, info=""):
    global OK
    print(("PASS " if cond else "FAIL ") + name + ((" : " + info) if info else ""))
    OK = OK and cond

def gbinom(x, k):
    r = 1.0
    for i in range(k):
        r *= (x - i) / (i + 1)
    return r

def solve_x(e, k):
    """real x >= k with binom(x,k) = e  (e >= 1)"""
    lo, hi = float(k), float(k) + 1
    while gbinom(hi, k) < e:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if gbinom(mid, k) < e:
            lo = mid
        else:
            hi = mid
    return hi

def cliques_by_size(n, k, edges):
    """number of sets Y (|Y| >= k) all of whose k-subsets are edges, by size"""
    E = set(edges)
    cur = [tuple(sorted(e)) for e in E]
    res = {}
    y = k
    while cur:
        res[y] = len(cur)
        nxt = set()
        for Y in cur:
            for v in range(Y[-1] + 1, n):
                Z = Y + (v,)
                if all(tuple(c) in E for c in itertools.combinations(Z, k) if v in c):
                    nxt.add(Z)
        cur = list(nxt)
        y += 1
    return res

def cl_total(n, k, edges):
    return sum(comb(n, i) for i in range(k)) + sum(cliques_by_size(n, k, edges).values())

# ---------------- A1
bad = 0; cases = 0; worst = 0.0
for k in (2, 3, 4):
    for trial in range(400):
        n = random.randint(k, 11 if k < 4 else 10)
        allk = list(itertools.combinations(range(n), k))
        mode = random.random()
        if mode < 0.3:
            # planted cliques
            edges = set()
            for _ in range(random.randint(1, 3)):
                S = random.sample(range(n), random.randint(k, n))
                edges |= set(itertools.combinations(sorted(S), k))
            edges |= set(random.sample(allk, random.randint(0, len(allk) // 4)))
        else:
            edges = set(random.sample(allk, random.randint(1, len(allk))))
        e = len(edges)
        x = solve_x(e, k)
        by = cliques_by_size(n, k, edges)
        for y, cnt in by.items():
            cases += 1
            if cnt > gbinom(x, y) * (1 + 1e-9) + 1e-9:
                bad += 1
        tot = sum(by.values())
        if tot > 2 ** math.ceil(x - 1e-12):
            bad += 1
        worst = max(worst, tot / 2 ** math.ceil(x - 1e-12))
        # x <= (k! e)^(1/k) + k - 1
        if x > (math.factorial(k) * e) ** (1.0 / k) + k - 1 + 1e-9:
            bad += 1
check("A1 Kruskal-Katona clique bounds (k=2,3,4; 1200 hypergraphs, %d size classes)" % cases, bad == 0,
      "largest ratio total/2^ceil(x) = %.3f" % worst)
# complete hypergraph: equality
for k in (2, 3, 4):
    for m in range(k, 9):
        by = cliques_by_size(m, k, itertools.combinations(range(m), k))
        assert all(by[y] == comb(m, y) for y in by)
check("A1b complete k-graphs K_m^(k): N_y = binom(m,y) exactly", True)

# ---------------- A2  Boolean k-CSP
def all_assign(n):
    return list(itertools.product((0, 1), repeat=n))

def csp_solutions(n, cons):
    """cons: dict k-set (sorted tuple) -> set of forbidden words (tuples)"""
    sols = []
    for a in all_assign(n):
        if all(tuple(a[i] for i in t) not in F for t, F in cons.items()):
            sols.append(a)
    return sols

bad = 0; tight = 0
for k in (3, 4):
    for trial in range(250):
        n = random.randint(k, 8)
        allk = list(itertools.combinations(range(n), k))
        miss = set(random.sample(allk, random.randint(0, len(allk))))
        if random.random() < 0.4:
            S = random.sample(range(n), random.randint(k, n))
            miss |= set(itertools.combinations(sorted(S), k))
        cons = {}
        words = list(itertools.product((0, 1), repeat=k))
        for t in allk:
            if t not in miss:
                r = random.random()
                if r < 0.5:
                    cons[t] = {random.choice(words)}
                else:
                    cons[t] = set(random.sample(words, random.randint(1, 3)))
        sols = csp_solutions(n, cons)
        c = cl_total(n, k, miss)
        if len(sols) > c:
            bad += 1
        if len(sols) == c:
            tight += 1
        # prefix sets
        for r in range(1, n + 1):
            sub = {t: F for t, F in cons.items() if max(t) < r}
            Ar = csp_solutions(r, sub)
            submiss = [t for t in miss if max(t) < r]
            if len(Ar) > cl_total(r, k, submiss):
                bad += 1
check("A2 Boolean k-CSP: #solutions and all prefix sets <= cl_k(M) (k=3,4; 500 instances)", bad == 0,
      "equality in %d instances" % tight)

# ---------------- A3  NAE-k-SAT pivot
def nae_solutions(n, cons):
    """cons: dict k-set -> word s (tuple); forbidden s and complement"""
    sols = []
    for a in all_assign(n):
        ok = True
        for t, s in cons.items():
            w = tuple(a[i] for i in t)
            if w == s or w == tuple(1 - b for b in s):
                ok = False; break
        if ok:
            sols.append(a)
    return sols

bad = 0
for k in (3, 4):
    for trial in range(250):
        n = random.randint(k + 1, 9)
        allk = list(itertools.combinations(range(n), k))
        miss = set(random.sample(allk, random.randint(0, len(allk))))
        if random.random() < 0.4:
            S = random.sample(range(n), random.randint(k, n))
            miss |= set(itertools.combinations(sorted(S), k))
        cons = {t: random.choice(list(itertools.product((0, 1), repeat=k))) for t in allk if t not in miss}
        sols = nae_solutions(n, cons)
        # pivot of minimum link size
        link = {v: [tuple(u for u in t if u != v) for t in miss if v in t] for v in range(n)}
        p = min(range(n), key=lambda v: len(link[v]))
        if len(link[p]) > k * len(miss) / n + 1e-9:
            bad += 1
        others = [v for v in range(n) if v != p]
        idx = {v: i for i, v in enumerate(others)}
        # (k-1)-CSP through the pivot
        f = {}
        for t, s in cons.items():
            if p in t:
                sp = s[t.index(p)]
                w = s if sp == 0 else tuple(1 - b for b in s)
                key = tuple(idx[u] for u in t if u != p)
                f[key] = tuple(w[i] for i, u in enumerate(t) if u != p)
        linkedges = [tuple(sorted(idx[u] for u in e)) for e in link[p]]
        c = cl_total(n - 1, k - 1, linkedges)
        for r in range(1, n):
            Ar = [a for a in all_assign(r)
                  if all(tuple(a[i] for i in key) != w for key, w in f.items() if max(key) < r)]
            sub = [e for e in linkedges if max(e) < r]
            if len(Ar) > cl_total(r, k - 1, sub) or len(Ar) > c:
                bad += 1
        # number of solutions <= 2 cl_{k-1}(M_p), and the algorithm's verdict
        if len(sols) > 2 * c:
            bad += 1
        found = False
        for a in Ar:  # r = n-1
            full = [0] * n
            for v in others:
                full[v] = a[idx[v]]
            if tuple(full) in set(sols):
                found = True; break
        if found != (len(sols) > 0):
            bad += 1
check("A3 NAE-k-SAT pivot: |A_r| <= cl_{k-1}(M_p), |E(M_p)| <= kq/n, verdict (k=3,4; 500 instances)", bad == 0)

# ---------------- A4 sharpness of the k-CSP count
bad = 0
for k in (3, 4):
    for m in range(k, 7):
        for N in range(m, 9):
            cons = {}
            for t in itertools.combinations(range(N), k):
                new = [v for v in t if v >= m]
                if new:
                    y = min(new)
                    # clause (not y or u_2 or ... or u_k): forbidden word y=1, others 0
                    cons[t] = {tuple(1 if v == y else 0 for v in t)}
            q = comb(N, k) - len(cons)
            sols = csp_solutions(N, cons)
            if q != comb(m, k) or len(sols) < 2 ** m:
                bad += 1
            if len(sols) > sum(comb(N, i) for i in range(k)) + sum(comb(m, y) for y in range(k, m + 1)):
                bad += 1
check("A4 padded k-CSP: q = binom(m,k), 2^m <= #solutions <= sum_{i<k} binom(N,i) + sum_{y>=k} binom(m,y)", bad == 0)

# ---------------- A5 padding for NAE-k
bad = 0
for k in (3, 4):
    for trial in range(60):
        m = random.randint(k, 6)
        N = random.randint(m, 9)
        allk = list(itertools.combinations(range(m), k))
        present = random.sample(allk, random.randint(0, len(allk)))
        J = {t: random.choice(list(itertools.product((0, 1), repeat=k))) for t in present}
        I = dict(J)
        for t in itertools.combinations(range(N), k):
            d = [v for v in t if v >= m]
            if len(d) >= 2:
                y, y2 = d[0], d[1]
                I[t] = tuple(1 if v == y2 else 0 for v in t)
        q = comb(N, k) - len(I)
        qJ = comb(m, k) - len(J)
        if q != qJ + (N - m) * comb(m, k - 1):
            bad += 1
        if q > N * m ** (k - 1) / math.factorial(k - 1) + 1e-9:
            bad += 1
        sJ = nae_solutions(m, J); sI = nae_solutions(N, I)
        if (len(sJ) > 0) != (len(sI) > 0):
            bad += 1
        if not set(a[:m] for a in sI) <= set(sJ):
            bad += 1
check("A5 NAE-k padding: equisatisfiable, q = q_J + (N-m) binom(m,k-1) <= N m^(k-1)/(k-1)!", bad == 0)

print("ALL PASS" if OK else "SOME FAILED")
