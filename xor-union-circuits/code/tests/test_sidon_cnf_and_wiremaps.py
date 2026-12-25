"""T5. The explicit families of Section 10.5 (Corollary 10.15 and Corollary 1.9).

(a) Phi_{3^j}(x) = x^{2*3^{j-1}} + x^{3^{j-1}} + 1 is irreducible over F_2 (Ben-Or test, j=1..5).
(b) The concatenated code RS(q, K) o Hadamard(r): length q^2, distance >= (q-K+1) q/2
    (exhaustive for q=4, all K; and for q=8, K=2).
(c) The 3-CNF F_m (Tseitin encoding of x -> E(x, x^3)) for m = 2, 3, 4 with a random code E:
    each gate's clauses define the gate; all variables are polynomials of degree <= 2 in x; the
    projection of Mod(F_m) on the output variables is T = E(S_m), a Sidon set of distance d;
    variable count n against the bound n < 55 m^2 of Corollary 1.9.
(d) The wire-map circuit of [Observation 9.4(a)] with m+1 nodes produces exactly Mod(F_m)
    (over F_2^n, no auxiliary coordinate), and the conjugated circuit produces T over F_2^N.
"""
import random, sys
from lib_sidon import *


# ------------------------------------------------------------- (a) polynomial arithmetic F_2[x]
def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
    return r


def pmod(a, b):
    db = b.bit_length() - 1
    while a and a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def ben_or(f):
    n = f.bit_length() - 1
    xp = 2  # the polynomial x
    for i in range(1, n // 2 + 1):
        xp = pmod(pmul(xp, xp), f)          # x^(2^i) mod f
        if pgcd(f, xp ^ 2) != 1:
            return False
    return True


ok = True
for j in range(1, 6):
    e = 3 ** (j - 1)
    f = (1 << (2 * e)) | (1 << e) | 1
    irr = ben_or(f)
    print(f"(a) Phi_3^{j}: degree {2 * e}, irreducible over F_2: {irr}")
    ok &= irr
# sanity of the test: a reducible polynomial
assert not ben_or(pmul(0b111, 0b1011))


# ------------------------------------------------------------- (b) RS o Hadamard
def rs_hadamard_generator(r, K):
    q = 1 << r
    poly = irreducible(r)
    # message: K symbols of F_q (r bits each) = coefficients; codeword symbol at point beta:
    # sum_j a_j beta^j ; inner Hadamard: symbol s -> (<s,h>)_{h in F_2^r}
    def encode_msg(msg):
        word = 0
        pos = 0
        for beta in range(q):
            s = 0
            pw = 1
            for jj in range(K):
                a = (msg >> (r * jj)) & (q - 1)
                s ^= gf_mul(a, pw, r, poly)
                pw = gf_mul(pw, beta, r, poly)
            for h in range(q):
                if popcount(s & h) & 1:
                    word |= 1 << pos
                pos += 1
        return word
    G = [encode_msg(1 << i) for i in range(r * K)]
    return G, q * q


for r, Ks in [(2, [1, 2, 3, 4]), (3, [1, 2])]:
    q = 1 << r
    for K in Ks:
        G, N = rs_hadamard_generator(r, K)
        d = code_distance(G)
        bound = (q - K + 1) * q // 2
        print(f"(b) RS(q={q},K={K}) o Hadamard: N={N}, dim={r * K}, distance {d} >= {bound}: {d >= bound}")
        ok &= d >= bound


# ------------------------------------------------------------- (c) the 3-CNF
def build_cnf(m, G, N):
    """Return (n, clauses, var_index_of_outputs, evaluator). Variables 0..m-1 are x."""
    poly = irreducible(m)
    gates = []          # (kind, out, a, b) kind in 'and','xor','copy','zero'
    nvar = [m]

    def new():
        nvar[0] += 1
        return nvar[0] - 1

    def xor_chain(vs):
        if not vs:
            g = new(); gates.append(('zero', g, None, None)); return g
        cur = vs[0]
        if len(vs) == 1:
            g = new(); gates.append(('copy', g, cur, None)); return g
        for v in vs[1:]:
            g = new(); gates.append(('xor', g, cur, v)); cur = g
        return cur
    # y = x^2 (linear): column i of the squaring matrix is the square of alpha^i
    sq = [gf_mul(1 << i, 1 << i, m, poly) for i in range(m)]
    y = [xor_chain([i for i in range(m) if sq[i] >> jbit & 1]) for jbit in range(m)]
    prod = {}
    for i in range(m):
        for jj in range(m):
            g = new(); gates.append(('and', g, i, y[jj])); prod[(i, jj)] = g
    c = [xor_chain([prod[(i, k - i)] for i in range(m) if 0 <= k - i < m]) for k in range(2 * m - 1)]
    # alpha^k = sum_l R[k][l] alpha^l
    red = [pow_alpha for pow_alpha in [None] * (2 * m - 1)]
    for k in range(2 * m - 1):
        p = 1
        for _ in range(k):
            p = gf_mul(p, 2, m, poly)
        red[k] = p
    z = [xor_chain([c[k] for k in range(2 * m - 1) if red[k] >> l & 1]) for l in range(m)]
    src = list(range(m)) + z     # the 2m bits (x, x^3): message bit i -> variable src[i]
    t = []
    for o in range(N):
        vs = [src[i] for i in range(2 * m) if G[i] >> o & 1]
        t.append(xor_chain(vs))
    n = nvar[0]
    clauses = []
    for kind, g, a, b in gates:
        if kind == 'and':
            clauses += [[-(g + 1), a + 1], [-(g + 1), b + 1], [g + 1, -(a + 1), -(b + 1)]]
        elif kind == 'xor':
            clauses += [[-(g + 1), a + 1, b + 1], [-(g + 1), -(a + 1), -(b + 1)],
                        [g + 1, -(a + 1), b + 1], [g + 1, a + 1, -(b + 1)]]
        elif kind == 'copy':
            clauses += [[-(g + 1), a + 1], [g + 1, -(a + 1)]]
        else:
            clauses += [[-(g + 1)]]

    def evaluate_gates(x):
        val = [(x >> i) & 1 for i in range(m)] + [0] * (n - m)
        for kind, g, a, b in gates:
            if kind == 'and':
                val[g] = val[a] & val[b]
            elif kind == 'xor':
                val[g] = val[a] ^ val[b]
            elif kind == 'copy':
                val[g] = val[a]
            else:
                val[g] = 0
        return val
    return n, clauses, t, evaluate_gates, gates, poly


def gate_clauses_define_gate():
    # each gate type: the clauses' models over (g,a,b) are exactly g = f(a,b)
    types = {
        'and': ([[-1, 2], [-1, 3], [1, -2, -3]], lambda a, b: a & b),
        'xor': ([[-1, 2, 3], [-1, -2, -3], [1, -2, 3], [1, 2, -3]], lambda a, b: a ^ b),
    }
    for name, (cl, f) in types.items():
        for g in (0, 1):
            for a in (0, 1):
                for b in (0, 1):
                    val = {1: g, 2: a, 3: b}
                    sat = all(any((val[abs(l)] == 1) == (l > 0) for l in c) for c in cl)
                    if sat != (g == f(a, b)):
                        return False
    return True


ok &= gate_clauses_define_gate()
print("(c) gate clauses define the gates:", gate_clauses_define_gate())


def anf_degree(vals, m):
    """vals: list of 2^m bits (truth table); return degree of the algebraic normal form."""
    a = list(vals)
    for i in range(m):
        for x in range(1 << m):
            if x >> i & 1:
                a[x] ^= a[x ^ (1 << i)]
    return max((popcount(x) for x in range(1 << m) if a[x]), default=0)


rng = random.Random(5)
for m, N, dmin in [(2, 8, 3), (3, 12, 4), (4, 20, 6)]:
    G = random_code(2 * m, N, dmin, rng)
    S, _ = apn_graph(m)
    T = frozenset(encode(G, s) for s in S)
    d = sidon_distance(T)
    n, clauses, tvars, ev, gates, poly = build_cnf(m, G, N)
    models = []
    for x in range(1 << m):
        val = ev(x)
        assert all(any((val[abs(l) - 1] == 1) == (l > 0) for l in c) for c in clauses)
        models.append(val)
    # projection on outputs
    proj_T = frozenset(sum(val[v] << o for o, v in enumerate(tvars)) for val in models)
    maxdeg = max(anf_degree([models[x][v] for x in range(1 << m)], m) for v in range(n))
    nb = len(clauses)
    print(f"(c) m={m}: N={N}, code distance >= {dmin}, Sidon distance of T: {d}; 3-CNF with "
          f"n={n} variables, {nb} clauses, max width {max(map(len, clauses))}; projection of "
          f"models = E(S_m): {proj_T == T}; max ANF degree of a variable in x: {maxdeg}")
    ok &= proj_T == T and maxdeg <= 2 and max(map(len, clauses)) <= 3
    # (d) wire-map circuit for the graph of the quadratic map x -> (all variables)
    # coordinates: variable v -> bit v. p(x) = val vector; write p as quadratic.
    words = [sum(models[x][v] << v for v in range(n)) for x in range(1 << m)]
    Mod = frozenset(words)
    p0 = words[0]
    b = [words[1 << u] ^ p0 for u in range(m)]
    A = {(v, u): words[(1 << u) | (1 << v)] ^ words[1 << u] ^ words[1 << v] ^ p0
         for u in range(m) for v in range(u)}
    W = frozenset([p0])        # x-part of p0 is 0
    for u in range(m):
        def mu(w, u=u):
            # w = (x, p(x)) with x_v for v<u possibly set; x bits are coordinates 0..m-1
            out = w ^ (b[u] ^ 0)
            for v in range(u):
                if w >> v & 1:
                    out ^= A[(v, u)]
            return out
        W = W | frozenset(mu(w) for w in W)
    print(f"(d) m={m}: wire-map circuit with {m + 1} nodes over F_2^{n} produces Mod(F_m): {W == Mod}")
    ok &= W == Mod


# ------------------------------------------------------------- (e) the explicit family F_m
def explicit_cnf_count(m, check_words=64, rng=random.Random(3)):
    """m = 2*3^l, field via Phi_{3^{l+1}}; code RS(q,K) o Hadamard with r minimal such that
    r*2^(r-1) >= 2m, K = ceil(2m/r). Two-stage encoder. Returns (n, N, d_bound, ok)."""
    e = m // 2
    polym = (1 << m) | (1 << e) | 1
    assert ben_or(polym)
    r = 1
    while r * (1 << (r - 1)) < 2 * m:
        r += 1
    q = 1 << r
    K = -(-2 * m // r)
    assert K <= q // 2
    polyr = irreducible(r)
    N = q * q
    d_bound = (q - K + 1) * q // 2
    # variable counting exactly as in the proof of Corollary 1.9
    gates = []
    nv = [m]

    def new():
        nv[0] += 1
        return nv[0] - 1

    def chain(vs):
        if len(vs) == 0:
            g = new(); gates.append(('zero', g, None, None)); return g
        if len(vs) == 1:
            return vs[0]                      # no gate needed: reuse the variable
        cur = vs[0]
        for v in vs[1:]:
            g = new(); gates.append(('xor', g, cur, v)); cur = g
        return cur

    def mulm(a, b):
        return gf_mul(a, b, m, polym)
    sq = [mulm(1 << i, 1 << i) for i in range(m)]
    y = [chain([i for i in range(m) if sq[i] >> j & 1]) for j in range(m)]
    prod = {}
    for i in range(m):
        for j in range(m):
            g = new(); gates.append(('and', g, i, y[j])); prod[(i, j)] = g
    c = [chain([prod[(i, k - i)] for i in range(m) if 0 <= k - i < m]) for k in range(2 * m - 1)]
    red = []
    p = 1
    for k in range(2 * m - 1):
        red.append(p)
        p = mulm(p, 2)
    z = [chain([c[k] for k in range(2 * m - 1) if red[k] >> l & 1]) for l in range(m)]
    msg = list(range(m)) + z              # 2m message bits; padded with zeros to r*K
    # RS stage: symbol at beta = sum_j a_j beta^j, a_j = bits msg[r*j .. r*j+r-1]
    sym_bits = []
    for beta in range(q):
        pw = [1]
        for j in range(1, K):
            pw.append(gf_mul(pw[-1], beta, r, polyr))
        # bit b of the symbol is linear in the message: collect contributing message bits
        for b in range(r):
            vs = []
            for j in range(K):
                for t in range(r):
                    idx = r * j + t
                    if idx < 2 * m and gf_mul(1 << t, pw[j], r, polyr) >> b & 1:
                        vs.append(msg[idx])
            sym_bits.append(chain(vs))
    outs = []
    for beta in range(q):
        for h in range(q):
            v = chain([sym_bits[beta * r + b] for b in range(r) if h >> b & 1])
            t = new(); gates.append(('copy', t, v, None))   # fresh output variable t = v
            outs.append(t)
    n = nv[0]
    # evaluate on sample x and compare with direct encoding of (x, x^3)
    def ev(x):
        val = [(x >> i) & 1 for i in range(m)] + [0] * (n - m)
        for kind, g, a, b in gates:
            if kind == 'and':
                val[g] = val[a] & val[b]
            elif kind == 'xor':
                val[g] = val[a] ^ val[b]
            elif kind == 'copy':
                val[g] = val[a]
            else:
                val[g] = 0
        return val
    def direct(x):
        x3 = mulm(x, mulm(x, x))
        msgw = x | (x3 << m)
        word = 0
        pos = 0
        for beta in range(q):
            s = 0
            pwb = 1
            for j in range(K):
                a = (msgw >> (r * j)) & (q - 1)
                s ^= gf_mul(a, pwb, r, polyr)
                pwb = gf_mul(pwb, beta, r, polyr)
            for h in range(q):
                if popcount(s & h) & 1:
                    word |= 1 << pos
                pos += 1
        return word
    good = True
    xs = range(1 << m) if m <= 6 else [rng.randrange(1 << m) for _ in range(check_words)]
    Tw = set()
    for x in xs:
        val = ev(x)
        w = sum(val[v] << o for o, v in enumerate(outs))
        good &= w == direct(x)
        Tw.add(w)
    good &= len(set(outs)) == N
    if m <= 6:
        dT = sidon_distance(frozenset(Tw))
        print(f"(e) m={m}: |T|={len(Tw)}, Sidon distance of T = {dT} >= {d_bound}: {dT >= d_bound}")
        good &= dT >= d_bound
    return n, N, d_bound, r, q, K, good


for m in (6, 18, 54):
    n, N, db, r, q, K, good = explicit_cnf_count(m)
    print(f"(e) m={m}: r={r}, q={q}, K={K}, N=q^2={N}, distance >= {db} > N/4: {db > N / 4}; "
          f"variables n={n}, 55 m^2 = {55 * m * m}, n < 55 m^2: {n < 55 * m * m}; encoder agrees "
          f"with direct encoding of (x,x^3) on the words checked: {good}")
    ok &= good and db > N / 4 and (m < 7 or n < 55 * m * m)
print("ALL PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
