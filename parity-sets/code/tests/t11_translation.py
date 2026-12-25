# t11_translation.py
# (T) translation identity: for sigma in {X,Y,Z}^V with W = {v : sigma_v = Z},
#     c_sigma(G) = N_l(G),  l_v = |N(v) cap W| + [v not in W and sigma_v = X]  (mod 2)
#     checked on ALL labelled graphs n <= 5 (isolated vertices allowed), all sigma.
# (LC) N_l(G*i) = N_{l + l_i 1_{N(i)}}(G): all labelled graphs n <= 5, all l, all i;
#     random graphs n = 6..9.
# (J) for 2 < x < 3:  3^n (Q(G;4)/3^n)^{log2(x-2)} <= Q(G;x) <= 3^n   (random graphs n <= 6),
#     Q from the definition sum_{R subset T} (x-2)^{nullity((A+I_R)[T])}.
import itertools, random, math

def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for m in range(1 << len(pairs)):
        adj = [0] * n
        for b, (u, v) in enumerate(pairs):
            if m >> b & 1:
                adj[u] |= 1 << v; adj[v] |= 1 << u
        yield adj

def par(x): return bin(x).count("1") & 1

def patterns(adj, n):
    # pat[S][v] = (x_v, (Ax)_v)
    return [[(S >> v & 1, par(adj[v] & S)) for v in range(n)] for S in range(1 << n)]

def Ncounts(adj, n, pat=None):
    pat = pat or patterns(adj, n)
    cnt = [0] * (1 << n)
    for l in range(1 << n):
        c = 0
        for S in range(1 << n):
            if all(not (pat[S][v][0] == 1 and pat[S][v][1] != (l >> v & 1)) for v in range(n)):
                c += 1
        cnt[l] = c
    return cnt

X, Y, Z = (1, 0), (1, 1), (0, 1)
def lc(adj, n, i):
    b = list(adj)
    for u in range(n):
        if adj[i] >> u & 1:
            b[u] ^= adj[i] & ~(1 << u)
    return b

out = []
# (T)
for n in range(1, 6):
    bad = 0; tested = 0
    for adj in all_graphs(n):
        pat = patterns(adj, n)
        cnt = Ncounts(adj, n, pat)
        for sig in itertools.product((X, Y, Z), repeat=n):
            c = sum(1 for S in range(1 << n) if all(pat[S][v] != sig[v] for v in range(n)))
            W = sum(1 << v for v in range(n) if sig[v] == Z)
            l = 0
            for v in range(n):
                bit = par(adj[v] & W)
                if sig[v] == X: bit ^= 1
                l |= bit << v
            tested += 1
            if c != cnt[l]: bad += 1
    out.append(f"(T) n={n}: (G,sigma) tested={tested} mismatches={bad}")
    print(out[-1], flush=True)
# (LC)
for n in range(1, 6):
    bad = 0; tested = 0
    for adj in all_graphs(n):
        cnt = Ncounts(adj, n)
        for i in range(n):
            cnt2 = Ncounts(lc(adj, n, i), n)
            for l in range(1 << n):
                l2 = l ^ (adj[i] if l >> i & 1 else 0)
                tested += 1
                if cnt2[l] != cnt[l2]: bad += 1
    out.append(f"(LC) n={n}: (G,i,l) tested={tested} mismatches={bad}")
    print(out[-1], flush=True)
random.seed(20261218)
for n in range(6, 10):
    bad = 0; tested = 0
    for _ in range(12 if n < 9 else 4):
        p = random.choice([0.2, 0.35, 0.5, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if random.random() < p:
                    adj[u] |= 1 << v; adj[v] |= 1 << u
        cnt = Ncounts(adj, n)
        for i in random.sample(range(n), 2):
            cnt2 = Ncounts(lc(adj, n, i), n)
            for l in range(1 << n):
                l2 = l ^ (adj[i] if l >> i & 1 else 0)
                tested += 1
                if cnt2[l] != cnt[l2]: bad += 1
    out.append(f"(LC) n={n} random: (G,i,l) tested={tested} mismatches={bad}")
    print(out[-1], flush=True)

# (J)
def nullity(rows, k):
    rows = list(rows); r = 0
    for c in range(k):
        piv = next((t for t in range(r, len(rows)) if rows[t] >> c & 1), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for t in range(len(rows)):
            if t != r and rows[t] >> c & 1: rows[t] ^= rows[r]
        r += 1
    return k - r

def nullity_hist(adj, n):
    hist = {}
    for T in range(1 << n):
        vs = [v for v in range(n) if T >> v & 1]
        k = len(vs)
        for Rm in range(1 << k):
            rows = []
            for a, v in enumerate(vs):
                row = 0
                for b, u in enumerate(vs):
                    if adj[v] >> u & 1: row |= 1 << b
                if Rm >> a & 1: row |= 1 << a
                rows.append(row)
            d = nullity(rows, k)
            hist[d] = hist.get(d, 0) + 1
    return hist

bad = 0; tested = 0; worst = 1e9
for n in range(2, 7):
    for _ in range(6):
        p = random.choice([0.2, 0.5, 0.8])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if random.random() < p:
                    adj[u] |= 1 << v; adj[v] |= 1 << u
        h = nullity_hist(adj, n)
        Q = lambda x: sum(c * (x - 2) ** d for d, c in h.items())
        Q4 = Q(4)
        assert Q4 == (1 << n) * Ncounts(adj, n)[0]
        assert abs(Q(3) - 3 ** n) < 1e-9
        for x in (2.05, 2.25, 2.5, 2.75, 2.95):
            lo = 3 ** n * (Q4 / 3 ** n) ** math.log2(x - 2)
            tested += 1
            if not (lo <= Q(x) * (1 + 1e-12) and Q(x) <= 3 ** n * (1 + 1e-12)): bad += 1
            worst = min(worst, Q(x) / lo)
        for x in (3.25, 3.5, 3.75):   # reversed inequality on [3,4]
            hi = 3 ** n * (Q4 / 3 ** n) ** math.log2(x - 2)
            tested += 1
            if not (Q(x) <= hi * (1 + 1e-12) and Q(x) >= 3 ** n * (1 - 1e-12)): bad += 1
out.append(f"(J) (G,x) tested={tested} violations={bad}; min Q(G;x)/lower bound for 2<x<3 = {worst:.4f}")
print(out[-1])
open("/tmp/dt-H/tests/t11_translation.out", "w").write("\n".join(out) + "\n")
