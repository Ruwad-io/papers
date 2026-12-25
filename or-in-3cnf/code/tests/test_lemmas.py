"""Checks of Lemma 2.1(ii), Lemma 4.1 (set pairs), Corollary 4.2 numerics,
Theorem 1 (width under projection) on random small 3-CNFs, Theorem 5(b) numerics."""
import itertools, random, math
from math import comb, log2
random.seed(2026)
W3 = {0: 3, 1: 4, 2: 5, 3: 6, 4: 8, 5: 10}      # exact values (wmax_cpsat.py)

def falsifies(C, u):            # clause = tuple of (var, sign); sign 1 = positive literal
    return all(((u >> v) & 1) != s for v, s in C)

def satisfiable(M, h):
    return any(all(not falsifies(C, u) for C in M) for u in range(1 << h))

def random_mu(h, maxlen=3, extra=40):
    while True:
        M = set()
        for _ in range(extra):
            b = random.randint(1, min(maxlen, h))
            vs = random.sample(range(h), b)
            M.add(tuple(sorted((v, random.randint(0, 1)) for v in vs)))
        M = list(M)
        if satisfiable(M, h): continue
        random.shuffle(M)
        i = 0
        while i < len(M):                       # deletion-based shrinking to an MU core
            T = M[:i] + M[i+1:]
            if not satisfiable(T, h): M = T
            else: i += 1
        return M

def c(h, b):
    return sum(comb(h, j) for j in range(b, h + 1)) / 2**h / comb(h, b)

def private_ok(M, h):
    return all(any(falsifies(C, u) and sum(falsifies(D, u) for D in M) == 1 for u in range(1 << h)) for C in M)

# Lemma 2.1(ii) and Lemma 4.1 on random MU formulas
cnt = 0
for h in range(1, 8):
    for _ in range(150):
        M = random_mu(h, 3, extra=random.randint(5, 60))
        assert private_ok(M, h)
        assert sum(2 - len(C) for C in M) <= 2
        assert sum(c(h, len(C)) for C in M) <= 1 + 1e-12
        if h in W3: assert sum(3 - len(C) for C in M) <= W3[h]
        cnt += 1
print(f"Lemma 2.1(ii), Lemma 4.1 and W_3 table: {cnt} random MU formulas OK")
# Lemma 4.1 on random irredundant (non-covering) families
cnt = 0
for h in range(2, 9):
    for _ in range(100):
        fam = []
        for _ in range(random.randint(3, 80)):
            b = random.randint(0, min(h, 4))
            C = tuple(sorted((v, random.randint(0, 1)) for v in random.sample(range(h), b)))
            if C not in fam and private_ok(fam + [C], h): fam.append(C)
        assert sum(c(h, len(C)) for C in fam) <= 1 + 1e-12
        cnt += 1
print(f"Lemma 4.1 on {cnt} random families with private points OK")
# Corollary 4.2 numerics
for h in range(0, 60):
    terms = [3] + ([2 * h / (1 - 2**-h)] if h >= 1 else []) + ([comb(h, 2) / (1 - (h + 1) * 2**-h)] if h >= 2 else [])
    bound = math.floor(max(terms))
    if h >= 9: assert bound <= comb(h, 2), h
    if h <= 8: assert bound <= 29, h
    if h <= 8: print(f"  h={h}: bound of Cor. 4.2 = {bound}")
for h in range(9, 400): assert (comb(h, 2) + 1) * (h + 1) < 2**h
for h in range(6, 400): assert 2 * h / (1 - 2**-h) < comb(h, 2)
print("Corollary 4.2 numerics OK (h <= 400)")
# Theorem 1 on random 3-CNFs F(x,y): CNF width of the projection <= W_3(h)
def cnf_width(f, n):
    # f: set of models (ints).  width = max over nonmodels t of the shortest implicate falsified by t
    best = 0
    for t in range(1 << n):
        if t in f: continue
        for k in range(0, n + 1):
            found = False
            for S in itertools.combinations(range(n), k):   # clause with literals on S falsified by t
                if all(any(((x >> v) & 1) != ((t >> v) & 1) for v in S) for x in f):
                    found = True; break
            if found: break
        best = max(best, k)
    return best
cnt = 0; maxratio = 0
for _ in range(400):
    n = random.randint(3, 6); h = random.randint(0, 3)
    V = n + h
    F = []
    for _ in range(random.randint(3, 25)):
        b = random.randint(1, 3)
        F.append(tuple((v, random.randint(0, 1)) for v in random.sample(range(V), b)))
    f = set(x for x in range(1 << n) if any(all(not falsifies(C, x | (y << n)) for C in F) for y in range(1 << h)))
    if len(f) == 1 << n: continue
    w = cnf_width(f, n)
    assert w <= W3[h], (n, h, w)
    maxratio = max(maxratio, w / W3[h]); cnt += 1
print(f"Theorem 1 on {cnt} random projections OK (max width/W ratio {maxratio:.2f})")
# Theorem 5(b) numerics
H = lambda a: -a * log2(a) - (1 - a) * log2(1 - a)
def root(lo, hi, d):
    for _ in range(200):
        mid = (lo + hi) / 2
        if (H(mid) + mid / d - 1 > 0) == (H(hi) + hi / d - 1 > 0): hi = mid
        else: lo = mid
    return (lo + hi) / 2
print(f"roots of H(a)+a/3=1: {root(0.1, 0.5, 3):.5f}, {root(0.5, 0.99, 3):.5f}")
# Prop L example n=4
ex = [((0,1),(1,1),(4,1)), ((2,1),(3,1),(4,0)), ((0,0),(4,0)), ((1,0),(4,0))]
for x in range(16):
    ext = sum(all(not falsifies(C, x | (y << 4)) for C in ex) for y in range(2))
    assert ext == (1 if x else 0)
print("Prop L example (n=4, 4 clauses, unique extensions) OK")
