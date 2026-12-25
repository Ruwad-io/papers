"""Last-round checks: shattered sets of NAE-3-SAT solution sets (star lemma, exact VC dimension),
the ingredients of the sharp-constant counting theorem, and the reverse-greedy prefix algorithm.

S1  EXHAUSTIVE, n = 5: all 5^10 instances (each triple missing or one of the 4 signed NAE constraints).
    For every instance and every 4-set Y shattered by the solution set F and the outside point c:
    the present pairs {b,b'} of Y (triple {b,b',c} present) are pairwise intersecting, all triples inside Y
    are missing, and q >= g_5(4) = 7;  [n]=Y of size 5 shattered iff q = 10.
    Conversely the largest shattered set over all instances with q missing triples is computed for every q
    and compared with the formula.
S2  n = 6, 7, 8: random and planted instances; star lemma for every shattered set of size >= 2,
    inequality q >= binom(y,3) + (n-y) binom(y-1,2) for y >= 4.
S3  the extremal construction (m free variables, dummies copying b_0): B is shattered,
    q = binom(m,3) + (n-m) binom(m-1,2) exactly.
S4  heavy-pair inequality h((1-delta)n-2) <= q + binom(h,2), a-priori bound, near-clique count.
S5  reverse-greedy order: q_r <= q r(r-1)(r-2)/(n(n-1)(n-2)); prefix enumeration over induced
    sub-instances decides correctly (against brute force).
S6  numerical inequalities used in the proof.
numpy only for S1.
"""
import itertools, math, random
from math import comb
import numpy as np

random.seed(20261218)
OK = True
def check(name, cond, info=""):
    global OK
    print(("PASS " if cond else "FAIL ") + name + ((" : " + info) if info else ""))
    OK = OK and cond

def g(n, y):
    return comb(y, 3) + (n - y) * comb(y - 1, 2)

# ---------------------------------------------------------------- S1
n = 5
triples = list(itertools.combinations(range(n), 3))          # 10
assign = list(itertools.product((0, 1), repeat=n))           # 32, index = bits
def amask(pred):
    m = 0
    for i, a in enumerate(assign):
        if pred(a):
            m |= 1 << i
    return m
FULL = (1 << 32) - 1
# allowed masks: choice 0 = missing; choices 1..4 = word s with s[first]=0, other two bits
allowed = []
for t in triples:
    row = [FULL]
    for s2 in itertools.product((0, 1), repeat=2):
        s = (0,) + s2
        sc = tuple(1 - b for b in s)
        row.append(amask(lambda a: tuple(a[i] for i in t) not in (s, sc)))
    allowed.append(np.array(row, dtype=np.uint64))
total = 5 ** 10
idx = np.arange(total, dtype=np.int64)
F = np.full(total, FULL, dtype=np.uint64)
qarr = np.zeros(total, dtype=np.int16)
digits = []
tmp = idx.copy()
for j in range(10):
    d = tmp % 5
    tmp //= 5
    digits.append(d.astype(np.int8))
    F &= allowed[j][d]
    qarr += (d == 0)
def shattered(Y):
    res = np.ones(total, dtype=bool)
    for pat in itertools.product((0, 1), repeat=len(Y)):
        m = np.uint64(amask(lambda a: all(a[v] == b for v, b in zip(Y, pat))))
        res &= (F & m) != 0
    return res
tindex = {t: j for j, t in enumerate(triples)}
viol_star = 0; viol_inside = 0; viol_q = 0; n4 = 0
sh4_any = np.zeros(total, dtype=bool)
for Y in itertools.combinations(range(n), 4):
    sh = shattered(Y)
    sh4_any |= sh
    n4 += int(sh.sum())
    c = [v for v in range(n) if v not in Y][0]
    # all triples inside Y missing
    for t in itertools.combinations(Y, 3):
        viol_inside += int((sh & (digits[tindex[t]] != 0)).sum())
    # disjoint present pairs
    pairs = list(itertools.combinations(Y, 2))
    for e1, e2 in itertools.combinations(pairs, 2):
        if set(e1) & set(e2):
            continue
        t1 = tindex[tuple(sorted(e1 + (c,)))]; t2 = tindex[tuple(sorted(e2 + (c,)))]
        viol_star += int((sh & (digits[t1] != 0) & (digits[t2] != 0)).sum())
    viol_q += int((sh & (qarr < g(5, 4))).sum())
check("S1a n=5 exhaustive (9765625 instances): shattered 4-sets (%d incidences) have all inner triples missing" % n4, viol_inside == 0)
check("S1b n=5 exhaustive: no two disjoint present pairs towards the outside point", viol_star == 0)
check("S1c n=5 exhaustive: a shattered 4-set forces q >= 7 = g_5(4)", viol_q == 0)
sh5 = shattered(tuple(range(5)))
check("S1d n=5 exhaustive: [5] shattered iff q = 10", bool(np.array_equal(sh5, qarr == 10)))
# largest shattered set per q, against the formula (y >= 4 part): max{y: g(5,y) <= q}
okf = True; table = []
for q in range(0, 11):
    sel = qarr == q
    has5 = bool((sh5 & sel).any()); has4 = bool((sh4_any & sel).any())
    vc = 5 if has5 else (4 if has4 else 3)   # "3" stands for "<= 3"
    pred = max([y for y in (4, 5) if g(5, y) <= q], default=3)
    table.append((q, vc, pred))
    okf = okf and (vc == pred)
check("S1e n=5 exhaustive: VC dimension >= 4 exactly as predicted by g_5 for every q", okf, str(table))
# shattered 3-sets: present pairs towards an outside c may be anything intersecting (all pairs of a
# 3-set intersect): just record the largest q-deficit example: 3-set shattered with q = 1
sh3 = shattered((0, 1, 2))
check("S1f n=5: a 3-set can be shattered with q = 1 (only its own triple missing)",
      bool((sh3 & (qarr == 1)).any()))
del F, idx, tmp, digits, qarr

# ---------------------------------------------------------------- generic small tools
def nae_sols(n, cons):
    out = []
    for a in itertools.product((0, 1), repeat=n):
        ok = True
        for t, s in cons.items():
            w = (a[t[0]], a[t[1]], a[t[2]])
            if w == s or w == (1 - s[0], 1 - s[1], 1 - s[2]):
                ok = False; break
        if ok:
            out.append(a)
    return out

def shattered_sets(n, sols, maxsize=None):
    """all shattered sets, by increasing size (shattering is hereditary)"""
    res = [()]
    cur = [()]
    size = 0
    while cur:
        size += 1
        nxt = []
        for Y in cur:
            for v in range((Y[-1] + 1) if Y else 0, n):
                Z = Y + (v,)
                if len({tuple(a[i] for i in Z) for a in sols}) == 2 ** size:
                    nxt.append(Z)
        res += nxt
        cur = nxt
        if maxsize and size >= maxsize:
            break
    return res

def planted(n):
    """instance all of whose constraints hold on a planted family: x_B free, each other variable copies
    a variable of B or is the constant 0 ... gives large shattered sets"""
    m = random.randint(3, n)
    B = list(range(m))
    rule = {v: (random.choice(B) if random.random() < 0.7 else None) for v in range(m, n)}
    fam = []
    for xb in itertools.product((0, 1), repeat=m):
        a = list(xb) + [0] * (n - m)
        for v in range(m, n):
            a[v] = xb[rule[v]] if rule[v] is not None else 0
        fam.append(tuple(a)); fam.append(tuple(1 - z for z in a))
    cons = {}
    for t in itertools.combinations(range(n), 3):
        seen = {tuple(a[i] for i in t) for a in fam}
        cand = [s for s in itertools.product((0, 1), repeat=3)
                if s not in seen and tuple(1 - b for b in s) not in seen]
        if cand and random.random() < 0.9:
            cons[t] = random.choice(cand)
    return cons

# ---------------------------------------------------------------- S2
bad = 0; nsh = 0; big = 0
for trial in range(700):
    n = random.choice((6, 7, 8))
    if trial % 2 == 0:
        cons = planted(n)
    else:
        allt = list(itertools.combinations(range(n), 3))
        pres = random.sample(allt, random.randint(0, len(allt)))
        cons = {t: random.choice(list(itertools.product((0, 1), repeat=3))) for t in pres}
    q = comb(n, 3) - len(cons)
    sols = nae_sols(n, cons)
    if not sols:
        continue
    for Y in shattered_sets(n, sols):
        y = len(Y)
        if y < 2:
            continue
        nsh += 1
        if any(t in cons for t in itertools.combinations(Y, 3)):
            bad += 1
        for c in range(n):
            if c in Y:
                continue
            pres = [e for e in itertools.combinations(Y, 2) if tuple(sorted(e + (c,))) in cons]
            if any(not (set(e1) & set(e2)) for e1, e2 in itertools.combinations(pres, 2)):
                bad += 1
            if len(pres) > max(y - 1, 3):
                bad += 1
        if y >= 4:
            big += 1
            if q < g(n, y):
                bad += 1
check("S2 n=6,7,8: star lemma and q >= g_n(y) on %d shattered sets (%d of size >= 4)" % (nsh, big), bad == 0)

# ---------------------------------------------------------------- S3 extremal construction
bad = 0
for n in range(4, 11):
    for m in range(4, n + 1):
        cons = {}
        b0 = 0
        for t in itertools.combinations(range(n), 3):
            d = [v for v in t if v >= m]
            if len(d) >= 2:
                cons[t] = tuple(1 if v == d[1] else 0 for v in t)       # 0 on smallest dummy, 1 on the next
            elif len(d) == 1 and b0 in t:
                cons[t] = tuple(1 if v == b0 else 0 for v in t)        # (c:0, b0:1, b':0)
        q = comb(n, 3) - len(cons)
        if q != g(n, m):
            bad += 1
        # the 2^m assignments x_B arbitrary, dummies = x_{b0}
        for xb in itertools.product((0, 1), repeat=m):
            a = tuple(xb) + (xb[b0],) * (n - m)
            for t, s in cons.items():
                w = (a[t[0]], a[t[1]], a[t[2]])
                if w == s or w == tuple(1 - z for z in s):
                    bad += 1
check("S3 extremal instances (4 <= m <= n <= 10): q = g_n(m) and B (|B| = m) is shattered", bad == 0)

# ---------------------------------------------------------------- S4 heavy pairs / near-cliques
bad = 0; cnt = 0
for trial in range(300):
    n = random.randint(8, 14)
    allt = list(itertools.combinations(range(n), 3))
    miss = set()
    for _ in range(random.randint(0, 3)):
        S = random.sample(range(n), random.randint(2, 5))
        for t in allt:
            if len(set(t) & set(S)) >= 2 and random.random() < 0.95:
                miss.add(t)
    miss |= set(random.sample(allt, random.randint(0, len(allt) // 6)))
    q = len(miss)
    codeg = {}
    for t in miss:
        for e in itertools.combinations(t, 2):
            codeg[e] = codeg.get(e, 0) + 1
    for delta in (0.25, 0.15, 0.1):
        G = {e for e in itertools.combinations(range(n), 2) if (n - 2 - codeg.get(e, 0)) <= delta * n}
        h = len(G)
        lhs = sum(codeg.get(e, 0) for e in G)
        cnt += 1
        if lhs < h * ((1 - delta) * n - 2) - 1e-9:
            bad += 1
        if lhs > q + comb(h, 2) or lhs > 3 * q:
            bad += 1
check("S4a heavy-pair inequalities  h((1-d)n-2) <= sum codeg <= min(3q, q + binom(h,2))  (%d cases)" % cnt, bad == 0)

def degeneracy(nv, edges):
    adj = {v: set() for v in range(nv)}
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    rem = set(range(nv)); D = 0
    while rem:
        v = min(rem, key=lambda u: len(adj[u] & rem))
        D = max(D, len(adj[v] & rem))
        rem.remove(v)
    return D
bad = 0; cnt = 0
for trial in range(200):
    nv = random.randint(6, 11)
    alle = list(itertools.combinations(range(nv), 2))
    E = set(random.sample(alle, random.randint(0, len(alle))))
    D = degeneracy(nv, E)
    if D > math.sqrt(2 * len(E)) + 1e-9:
        bad += 1
    for y in range(4, nv + 1):
        for tt in (1, 2, 3.5, 6):
            num = 0
            for Y in itertools.combinations(range(nv), y):
                non = sum(1 for e in itertools.combinations(Y, 2) if e not in E)
                if non < tt:
                    num += 1
            cnt += 1
            if num > (nv + 1) ** (1 + 2 * math.sqrt(2 * tt)) * 2 ** D:
                bad += 1
check("S4b near-clique count <= (n+1)^(1+2 sqrt(2t)) 2^D and D <= sqrt(2h) (%d cases)" % cnt, bad == 0)

# ---------------------------------------------------------------- S5 reverse greedy prefix algorithm
def greedy_order(n, miss):
    R = set(range(n)); cur = set(miss); removed = []; qs = {n: len(cur)}
    while len(R) > 0:
        deg = {v: 0 for v in R}
        for t in cur:
            for v in t:
                deg[v] += 1
        v = max(R, key=lambda u: deg[u])
        R.remove(v); removed.append(v)
        cur = {t for t in cur if v not in t}
        qs[len(R)] = len(cur)
    return removed[::-1], qs     # order of insertion, q_r for each prefix size r

def prefix_solve(n, cons):
    miss = [t for t in itertools.combinations(range(n), 3) if t not in cons]
    order, qs = greedy_order(n, miss)
    pos = {v: i for i, v in enumerate(order)}
    byr = {r: [] for r in range(n)}
    for t, s in cons.items():
        byr[max(pos[v] for v in t)].append((t, s))
    A = [()]
    sizes = []
    for r in range(n):
        new = []
        for a in A:
            for bit in (0, 1):
                w = a + (bit,)
                ok = True
                for t, s in byr[r]:
                    z = tuple(w[pos[v]] for v in t)
                    if z == s or z == tuple(1 - u for u in s):
                        ok = False; break
                if ok:
                    new.append(w)
        A = new
        sizes.append(len(A))
    return A, sizes, qs, order

bad = 0; cnt = 0
for trial in range(300):
    n = random.randint(4, 10)
    if trial % 3 == 0:
        cons = planted(n)
    else:
        allt = list(itertools.combinations(range(n), 3))
        pres = random.sample(allt, random.randint(0, len(allt)))
        cons = {t: random.choice(list(itertools.product((0, 1), repeat=3))) for t in pres}
    A, sizes, qs, order = prefix_solve(n, cons)
    q = comb(n, 3) - len(cons)
    for r in range(3, n + 1):
        if qs[r] * n * (n - 1) * (n - 2) > q * r * (r - 1) * (r - 2):
            bad += 1
    sols = nae_sols(n, cons)
    if len(A) != len(sols):
        bad += 1
    cnt += 1
check("S5 reverse-greedy order: q_r <= q r(r-1)(r-2)/(n(n-1)(n-2)); prefix enumeration = brute force (%d instances)" % cnt, bad == 0)

# ---------------------------------------------------------------- S6 numerical inequalities
bad = 0
for i in range(1, 2501):
    d = i / 10000.0          # 0 < delta <= 1/4
    if 1 / math.sqrt(1 - 2 * d) > 1 + 2 * d + 1e-12:
        bad += 1
    nmin = max(20, math.ceil(5 / d))
    for n in (nmin, nmin + 1, 2 * nmin, 10 * nmin):
        if (1 - d) * n - 2 < 0.65 * n - 1e-9:
            bad += 1
        if 2 > 0.4 * d * n + 1e-9:
            bad += 1
if 3 / (4 * 0.65) / 2 > 0.577 + 1e-3:
    bad += 1
for n in range(20, 400):
    if 1 + n + comb(n, 2) + comb(n, 3) > n ** 3:
        bad += 1
    V = math.ceil(n / 2)
    if comb(V, 3) <= n * n / 16:
        bad += 1
check("S6 numerical inequalities of the counting theorem", bad == 0)
# lower bound instance: m = floor(sqrt(2q/n)) gives g_n(m) <= q
bad = 0
for n in range(20, 200, 7):
    for q in range(n, n * n // 16, max(1, n * n // 400)):
        m = int(math.isqrt(2 * q // n))
        while m * m * n > 2 * q:
            m -= 1
        if m >= 4 and g(n, m) > q:
            bad += 1
check("S6b g_n(floor(sqrt(2q/n))) <= q", bad == 0)

print("ALL PASS" if OK else "SOME FAILED")
