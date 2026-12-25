"""Circuits with affine maps on wires: what they produce and what can be read off them
(addendum, Sections 4 and 5).

(1) Orbits: for a permutation group Gamma on the coordinates with a subgroup chain
    Gamma = G_0 >= ... >= G_r = 1 and left transversals T_i of G_i in G_{i-1},
    W_{r+1} = A, W_i = union_{t in T_i} t(W_{i+1}) gives W_1 = Gamma.A with
    sum_i (|T_i|-1) union nodes.  Random groups on <= 7 points (point-stabiliser chain).
(2) Ranges of quadratic maps p : F_2^m -> F_2^n : m+1 nodes over F_2^(m+n).
(3) Affine hull of the produced set, computed bottom-up in polynomial time, against brute force.
(4) Reductions: (a) 3-SAT -> "is 0 in the range of a quadratic map";
    (b) 3-SAT -> membership in a plain depth-2 circuit with subcube leaves;
    (c) F -> F' with a known model, F' has another model iff F is satisfiable.
(5) Unbounded ambient dimension is free: the N unit vectors of F_2^N with 1+ceil(log2 N) nodes
    (cyclic shifts on wires), hence every set of N words as a linear image.
(6) Reading a plain circuit: projections on k coordinates computed bottom-up.
(7) Resets confined to fewer than d coordinates do not help for subsets of a code of distance d.
(8) Reading k bits off a circuit with wire maps through the span of the monomial vectors of
    degree <= k (time polynomial in the size and N^k).
"""
import sys, random
from itertools import combinations, permutations, product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lib import *

ck = Check("wiremaps")
random.seed(11)

# ---------------- (1) orbits ----------------
def compose(p, q):            # (p o q)(i) = p[q[i]]
    return tuple(p[q[i]] for i in range(len(p)))

def closure(gens, N):
    ident = tuple(range(N))
    G = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = compose(s, g)
                if h not in G:
                    G.add(h)
                    new.append(h)
        frontier = new
    return G

def act(p, x, N):             # coordinate i goes to coordinate p[i]
    y = 0
    for i in range(N):
        if x >> i & 1:
            y |= 1 << p[i]
    return y

bad = 0; cnt = 0; maxunions = 0
for trial in range(250):
    N = random.randint(3, 7)
    gens = [tuple(random.sample(range(N), N)) for _ in range(random.randint(1, 2))]
    if random.random() < 0.4:                      # smaller groups: cyclic / dihedral pieces
        c = list(range(1, N)) + [0]
        gens = [tuple(c)] + ([tuple(reversed(range(N)))] if random.random() < 0.5 else [])
    G = closure(gens, N)
    # point-stabiliser chain and transversals
    chain = [G]
    for i in range(N):
        chain.append({g for g in chain[-1] if g[i] == i})
    transversals = []
    for i in range(N):
        reps = {}
        for g in chain[i]:
            reps.setdefault(g[i], g)
        transversals.append(list(reps.values()))
    A = frozenset(random.getrandbits(N) for _ in range(random.randint(1, 3)))
    circ = [('leaf', A)]
    cur = 0
    unions = 0
    for i in range(N - 1, -1, -1):
        acc = None
        for t in transversals[i]:
            circ.append(('map', cur, perm_coords_map(N, list(t))))
            mnode = len(circ) - 1
            if acc is None:
                acc = mnode
            else:
                circ.append(('union', acc, mnode))
                acc = len(circ) - 1
                unions += 1
        cur = acc
    S = evaluate(circ)[-1]
    truth = frozenset(act(g, a, N) for g in G for a in A)
    cnt += 1
    maxunions = max(maxunions, unions)
    if S != truth or unions != sum(len(T) - 1 for T in transversals) or unions > N * (N - 1) // 2:
        bad += 1
ck.ok(bad == 0, "orbit circuits for %d random permutation groups on <= 7 points (unions <= N(N-1)/2)" % cnt)

# ---------------- (2) quadratic ranges ----------------
def rand_quadratic(m, n):
    """p(y)_k = c_k + sum_u b[u]_k y_u + sum_{v<u} a[u][v]_k y_u y_v ; vectors are ints in F_2^n."""
    c = random.getrandbits(n)
    b = [random.getrandbits(n) for _ in range(m)]
    a = [[random.getrandbits(n) if random.random() < 0.5 else 0 for v in range(u)] for u in range(m)]
    return c, b, a

def eval_quadratic(q, y, m):
    c, b, a = q
    z = c
    for u in range(m):
        if y >> u & 1:
            z ^= b[u]
            for v in range(u):
                if y >> v & 1:
                    z ^= a[u][v]
    return z

def quadratic_circuit(q, m, n):
    """Coordinates 0..m-1 hold y, coordinates m..m+n-1 hold z.  m+1 non-map nodes, plus the
    final projection on z (a map on the output wire)."""
    c, b, a = q
    N = m + n
    circ = [('leaf', frozenset([c << m]))]
    cur = 0
    for u in range(m):
        cols = identity_cols(N)
        for v in range(u):
            cols[v] ^= a[u][v] << m           # z += y_v a_{uv}
        const = (1 << u) | (b[u] << m)        # y_u := 1, z += b_u
        circ.append(('map', cur, (cols, const)))
        circ.append(('union', cur, len(circ) - 1))
        cur = len(circ) - 1
    proj = [0] * m + [1 << k for k in range(n)]
    circ.append(('map', cur, (proj, 0)))
    return circ

bad = 0
for trial in range(400):
    m = random.randint(1, 8); n = random.randint(1, 7)
    q = rand_quadratic(m, n)
    circ = quadratic_circuit(q, m, n)
    S = evaluate(circ)[-1]
    truth = frozenset(eval_quadratic(q, y, m) for y in range(1 << m))
    if S != truth or count_nodes(circ) != m + 1:
        bad += 1
ck.ok(bad == 0, "ranges of 400 random quadratic maps F_2^m -> F_2^n produced with m+1 nodes")

# ---------------- (3) affine hull, bottom-up ----------------
def reduce_vec(v, basis):
    for b in basis:
        v = min(v, v ^ b)
    return v

def add_vec(basis, v):
    v = reduce_vec(v, basis)
    if v:
        basis.append(v)
        basis.sort(reverse=True)

def hull_circuit(circ, leaf_hulls):
    """Affine hulls of all nodes as (base, basis) or None for the empty set.  Leaves are given by
    their hulls (for an affine leaf: the leaf itself), so no set is ever enumerated."""
    H = []
    for i, nd in enumerate(circ):
        if nd[0] == 'leaf':
            H.append(leaf_hulls[i])
        elif nd[0] == 'union':
            a, b = H[nd[1]], H[nd[2]]
            if a is None:
                H.append(b)
            elif b is None:
                H.append(a)
            else:
                basis = list(a[1])
                for v in b[1]:
                    add_vec(basis, v)
                add_vec(basis, a[0] ^ b[0])
                H.append((a[0], basis))
        elif nd[0] == 'sum':
            a, b = H[nd[1]], H[nd[2]]
            if a is None or b is None:
                H.append(None)
            else:
                basis = list(a[1])
                for v in b[1]:
                    add_vec(basis, v)
                H.append((a[0] ^ b[0], basis))
        else:
            a = H[nd[1]]
            if a is None:
                H.append(None)
            else:
                f = nd[2]
                lin = (f[0], 0)
                basis = []
                for v in a[1]:
                    add_vec(basis, apply_affine(lin, v))
                H.append((apply_affine(f, a[0]), basis))
    return H

bad = 0; cnt = 0; singletons = 0
for trial in range(2500):
    N = random.randint(2, 6)
    k = random.randint(2, 9)
    circ = []; leaf_h = {}
    for i in range(k):
        if i < 1 or random.random() < 0.25:
            if random.random() < 0.1:
                circ.append(('leaf', frozenset())); leaf_h[i] = None
            else:
                base = random.getrandbits(N); bs = [random.getrandbits(N) for _ in range(random.randint(0, 2))]
                L = span_elements(base, bs)
                circ.append(('leaf', L)); leaf_h[i] = affine_span(L)
        else:
            r = random.random()
            if r < 0.4:
                cols = [random.getrandbits(N) if random.random() < 0.8 else 0 for _ in range(N)]
                circ.append(('map', random.randrange(i), (cols, random.getrandbits(N))))
            else:
                circ.append((random.choice(['union', 'sum']), random.randrange(i), random.randrange(i)))
    S = evaluate(circ)
    H = hull_circuit(circ, leaf_h)
    for i in range(k):
        cnt += 1
        if not S[i]:
            if H[i] is not None:
                bad += 1
            continue
        if H[i] is None:
            bad += 1
            continue
        if span_elements(*H[i]) != span_elements(*affine_span(S[i])):
            bad += 1
        if (len(H[i][1]) == 0) != (len(S[i]) == 1):
            bad += 1
        if len(S[i]) == 1:
            singletons += 1
ck.ok(bad == 0, "affine hull computed bottom-up = true affine hull, %d nodes of random circuits with wire maps (%d singletons detected)" % (cnt, singletons))

# ---------------- (4) reductions ----------------
def rand_3cnf(n, m):
    """Random 3-CNF; half of the time an (almost) unsatisfiable core on variables 0,1,2 is added:
    seven or all eight of the clauses on these three variables."""
    F = [tuple((v, random.randint(0, 1)) for v in random.sample(range(n), 3)) for _ in range(m)]
    if random.random() < 0.5:
        core = [((0, a), (1, b), (2, c)) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
        random.shuffle(core)
        F = F[:max(0, m - 8)] + core[:random.choice([7, 8])]
        random.shuffle(F)
    return F

def sat_lit(x, l):
    return (x >> l[0] & 1) == l[1]

def models(n, clauses):
    return [x for x in range(1 << n) if all(any(sat_lit(x, l) for l in c) for c in clauses)]

# (a) quadratic system: variables x_0..x_{n-1}, w_0..w_{m-1};
#     equations  w_c + (1+l1)(1+l2) = 0  and  w_c (1+l3) = 0   (as polynomials in x, w)
def eval_system(n, F, y):
    """Values of the 2m quadratic polynomials at the point y = (x, w)."""
    out = []
    for j, (l1, l2, l3) in enumerate(F):
        f1 = 0 if sat_lit(y, l1) else 1       # 1 + l1
        f2 = 0 if sat_lit(y, l2) else 1
        f3 = 0 if sat_lit(y, l3) else 1
        w = y >> (n + j) & 1
        out.append(w ^ (f1 & f2))
        out.append(w & f3)
    return out

bad = 0; nsat = 0
for trial in range(300):
    n = random.randint(3, 5); m = random.randint(1, 9)
    F = rand_3cnf(n, m); m = len(F)
    sat = bool(models(n, F))
    zero_in_range = any(not any(eval_system(n, F, y)) for y in range(1 << (n + m)))
    nsat += sat
    if sat != zero_in_range:
        bad += 1
ck.ok(bad == 0 and 0 < nsat < 300, "3-SAT <-> 0 in the range of the quadratic map (300 3-CNFs, %d satisfiable)" % nsat)

# the same through an actual circuit, for small sizes: build the quadratic map explicitly
def system_as_quadratic(n, F):
    m = len(F); M = n + m; K = 2 * m
    # recover coefficients by evaluation (p(0), p(e_u), p(e_u+e_v))
    def p(y):
        vals = eval_system(n, F, y)
        return sum(b << k for k, b in enumerate(vals))
    c = p(0)
    b = [p(1 << u) ^ c for u in range(M)]
    a = [[p((1 << u) | (1 << v)) ^ c ^ b[u] ^ b[v] for v in range(u)] for u in range(M)]
    return (c, b, a), M, K, p

bad = 0
nsat = 0
for trial in range(40):
    n = random.randint(3, 4); m = random.randint(1, 8)
    F = rand_3cnf(n, m); m = len(F)
    nsat += bool(models(n, F))
    q, M, K, p = system_as_quadratic(n, F)
    # the polynomials have degree <= 2, so the coefficient extraction is exact
    if any(eval_quadratic(q, y, M) != p(y) for y in random.sample(range(1 << M), min(1 << M, 200))):
        bad += 1
        continue
    circ = quadratic_circuit(q, M, K)
    S = evaluate(circ)[-1]
    if (0 in S) != bool(models(n, F)) or count_nodes(circ) != M + 1:
        bad += 1
ck.ok(bad == 0 and 0 < nsat < 40, "the circuit with n+m+1 nodes produces a set containing 0 iff F is satisfiable (40 instances, %d satisfiable)" % nsat)

# (b) plain depth-2 circuit: S = sum_i (L_i^0 u L_i^1), L_i^e = <e_j : clause j contains (x_i = e)>
bad = 0; nsat = 0
for trial in range(300):
    n = random.randint(3, 7); m = random.randint(1, 10)
    F = rand_3cnf(n, m); m = len(F)
    nsat += bool(models(n, F))
    circ = []
    cur = None
    for i in range(n):
        ls = []
        for e in (0, 1):
            gens = [1 << j for j, c in enumerate(F) if (i, e) in c]
            circ.append(('leaf', span_elements(0, gens)))
            ls.append(len(circ) - 1)
        circ.append(('union', ls[0], ls[1]))
        u = len(circ) - 1
        if cur is None:
            cur = u
        else:
            circ.append(('sum', cur, u))
            cur = len(circ) - 1
    S = evaluate(circ)[-1]
    if (((1 << m) - 1) in S) != bool(models(n, F)) or len(circ) != 4 * n - 1:
        bad += 1
ck.ok(bad == 0 and 0 < nsat < 300, "3-SAT <-> membership of 1^m in a plain circuit with 4n-1 nodes (300 instances, %d satisfiable)" % nsat)

# (c) another-solution construction
bad = 0; nsat = 0
for trial in range(300):
    n = random.randint(3, 4); m = random.randint(1, 9)
    F = rand_3cnf(n, m); m = len(F)
    nsat += bool(models(n, F))
    # variables: x_0..x_{n-1}, w_0..w_{m-1}, z
    Z = n + m
    Fp = []
    for j, (l1, l2, l3) in enumerate(F):
        Fp.append((l1, l2, (n + j, 1)))
        Fp.append(((n + j, 0), l3, (Z, 1)))
        Fp.append(((Z, 0), (n + j, 1)))
    for i in range(n):
        Fp.append(((Z, 0), (i, 1)))
    Mp = models(n + m + 1, Fp)
    ones = (1 << (n + m + 1)) - 1
    with_z = [x for x in Mp if x >> Z & 1]
    without = [x for x in Mp if not x >> Z & 1]
    if with_z != [ones] or bool(without) != bool(models(n, F)):
        bad += 1
    if {x & ((1 << n) - 1) for x in without} != set(models(n, F)):
        bad += 1
ck.ok(bad == 0 and 0 < nsat < 300, "F' has the model 1...1, and another model iff F is satisfiable (300 instances, %d satisfiable)" % nsat)

# ---------------- (5) unbounded ambient dimension ----------------
bad = 0
for N in (2, 3, 5, 8, 13, 16, 20):
    words = random.sample(range(1 << 12), N)          # an arbitrary set of N words of F_2^12
    circ = [('leaf', frozenset([1]))]
    cur = 0
    have = 1
    while have < N:
        sh = [(1 << ((i + have) % N)) for i in range(N)]     # cyclic shift by `have`
        circ.append(('map', cur, (sh, 0)))
        circ.append(('union', cur, len(circ) - 1))
        cur = len(circ) - 1
        have *= 2
    units = evaluate(circ)[-1]
    if units != frozenset(1 << i for i in range(N)):
        bad += 1
    circ.append(('map', cur, (words, 0)))                    # e_t -> t-th word
    if evaluate(circ)[-1] != frozenset(words):
        bad += 1
    k = count_nodes(circ)
    if k != 1 + (N - 1).bit_length():
        bad += 1
ck.ok(bad == 0, "any N words are produced with 1+ceil(log2 N) nodes over F_2^N (ambient dimension must be charged)")

# ---------------- (6) reading a plain circuit ----------------
def project(x, I):
    y = 0
    for k, i in enumerate(I):
        if x >> i & 1:
            y |= 1 << k
    return y

bad = 0; cnt = 0
for trial in range(1500):
    N = random.randint(3, 8)
    k = random.randint(3, 10)
    circ = []
    for i in range(k):
        if i < 2 or random.random() < 0.3:
            base = random.getrandbits(N); bs = [random.getrandbits(N) for _ in range(random.randint(0, 2))]
            circ.append(('leaf', span_elements(base, bs)))
        else:
            circ.append((random.choice(['union', 'sum']), random.randrange(i), random.randrange(i)))
    I = random.sample(range(N), random.randint(1, min(3, N)))
    # bottom-up on projections only
    Pj = []
    for nd in circ:
        if nd[0] == 'leaf':
            Pj.append(frozenset(project(x, I) for x in nd[1]))
        elif nd[0] == 'union':
            Pj.append(Pj[nd[1]] | Pj[nd[2]])
        else:
            Pj.append(xor_sum(Pj[nd[1]], Pj[nd[2]]))
    S = evaluate(circ)[-1]
    cnt += 1
    if Pj[-1] != frozenset(project(x, I) for x in S):
        bad += 1
ck.ok(bad == 0, "projection on k coordinates computed node by node (plain circuits, %d instances)" % cnt)

# with a wire map the projection of the input does not determine the projection of the output:
# two inputs with the same projection on coordinate 0, the same map (exchange of the two
# coordinates), different projections of the images
swap = ([0b10, 0b01], 0)
A1 = frozenset([0b00, 0b01]); A2 = frozenset([0b00, 0b11])
p_in = (frozenset(project(x, [0]) for x in A1), frozenset(project(x, [0]) for x in A2))
p_out = (frozenset(project(x, [0]) for x in image(swap, A1)), frozenset(project(x, [0]) for x in image(swap, A2)))
ck.ok(p_in[0] == p_in[1] and p_out[0] != p_out[1],
      "with wire maps the projection of an input does not determine the projection of its image")

# ---------------- (7) resets on fewer than d coordinates, subsets of a code ----------------
def rand_code(n, k):
    while True:
        gens = [random.getrandbits(n) for _ in range(k)]
        C = span_elements(0, gens)
        if len(C) == 1 << k:
            d = min(bin(c).count('1') for c in C if c)
            return gens, C, d

bad = 0; cnt = 0
for trial in range(400):
    n = random.randint(6, 10); k = random.randint(2, 4)
    gens, C, d = rand_code(n, k)
    if d < 2:
        continue
    I0 = random.sample(range(n), random.randint(1, d - 1))
    F0 = [i for i in range(n) if i not in I0]
    # a random reset circuit: plain circuit whose leaves are subsets of cosets ... we only test
    # the mechanism: resets on I0 change values on I0 only, and a word that agrees with a
    # codeword outside I0 is decoded by one linear map D.
    # linear decoder: on the punctured code (injective since |I0| < d), extended by 0
    punct = {}
    for c in C:
        punct[project(c, F0)] = c
    if len(punct) != len(C):
        bad += 1
        continue
    # build D on a basis of F_2^{F0}: extend a basis of the punctured code
    pb = [project(g, F0) for g in gens]
    basis = []; imgs = []
    for v, c in zip(pb, gens):
        basis.append(v); imgs.append(c)
    for i in range(len(F0)):
        e = 1 << i
        # is e in span(basis)?
        sp = span_elements(0, basis)
        if e not in sp:
            basis.append(e); imgs.append(0)
    # D(x) for x in F_2^n : express project(x,F0) in the basis (brute force) and map
    table = {}
    for mask in range(1 << len(basis)):
        v = 0; w = 0
        for b in range(len(basis)):
            if mask >> b & 1:
                v ^= basis[b]; w ^= imgs[b]
        table[v] = w
    ok = True
    for c in C:
        for _ in range(4):
            noise = 0
            for i in I0:
                if random.random() < 0.5:
                    noise |= 1 << i
            if table[project(c ^ noise, F0)] != c:
                ok = False
    # linearity of D
    keys = list(table)
    for _ in range(20):
        a, b = random.choice(keys), random.choice(keys)
        if table[a] ^ table[b] != table[a ^ b]:
            ok = False
    cnt += 1
    if not ok:
        bad += 1
ck.ok(bad == 0, "one linear map decodes every word that agrees with a codeword outside < d coordinates (%d codes)" % cnt)

# derivation-wise: a circuit with resets on I0 and the same circuit without them produce sets
# with the same projection outside I0
bad = 0; cnt = 0
for trial in range(1500):
    N = random.randint(3, 7)
    I0 = random.sample(range(N), random.randint(1, 2))
    F0 = [i for i in range(N) if i not in I0]
    k = random.randint(3, 10)
    circ = []; plain = []
    for i in range(k):
        if i < 2 or random.random() < 0.25:
            base = random.getrandbits(N); bs = [random.getrandbits(N) for _ in range(random.randint(0, 2))]
            nd = ('leaf', span_elements(base, bs))
            circ.append(nd); plain.append(nd)
        else:
            r = random.random()
            if r < 0.35:
                src = random.randrange(i)
                circ.append(('map', src, set_coords_map(N, {random.choice(I0): 0})))
                plain.append(('map', src, (identity_cols(N), 0)))
            else:
                nd = (random.choice(['union', 'sum']), random.randrange(i), random.randrange(i))
                circ.append(nd); plain.append(nd)
    S = evaluate(circ)[-1]; S0 = evaluate(plain)[-1]
    cnt += 1
    if frozenset(project(x, F0) for x in S) != frozenset(project(x, F0) for x in S0):
        bad += 1
ck.ok(bad == 0, "deleting reset nodes changes the produced words on the reset coordinates only (%d circuits)" % cnt)

# ---------------- (8) reading k bits off a circuit with wire maps ----------------
# v_k(x) = (prod_{i in I} x_i)_{|I| <= k}; the span of {v_k(x) : x in S} is computed bottom-up:
#   union: sum of spans;  affine map: a fixed linear map on monomial vectors;
#   XOR-sum: the bilinear map B(u,w)_I = sum over disjoint J u J' = I of u_J w_J'.
# A prescription x_i = b_i (i in I0, |I0| <= k) is satisfiable in S iff the linear functional
# "coefficient vector of prod (x_i + b_i + 1)" does not vanish on the span.

def monomials(N, k):
    out = []
    for r in range(k + 1):
        for I in combinations(range(N), r):
            m = 0
            for i in I:
                m |= 1 << i
            out.append(m)
    return out

def veronese(x, mons):
    v = 0
    for idx, m in enumerate(mons):
        if x & m == m:
            v |= 1 << idx
    return v

def span_basis(vectors):
    basis = []
    for v in vectors:
        add_vec(basis, v)
    return basis

def poly_mul(p, q):
    """Multilinear product of two polynomials given as sets of monomials (bitmasks), mod x^2=x."""
    r = set()
    for a in p:
        for b in q:
            r ^= {a | b}
    return r

def map_matrix(f, N, k, mons, index):
    """Rows: for each target monomial I, the set of source monomials J in mu(x)^I."""
    cols, const = f
    forms = []
    for i in range(N):                      # coordinate i of mu(x) = const_i + sum_j [bit i of cols[j]] x_j
        p = set()
        if const >> i & 1:
            p ^= {0}
        for j in range(N):
            if cols[j] >> i & 1:
                p ^= {1 << j}
        forms.append(p)
    rows = []
    for m in mons:
        p = {0}
        for i in range(N):
            if m >> i & 1:
                p = poly_mul(p, forms[i])
        rows.append([index[J] for J in p])
    return rows

def apply_matrix(rows, u):
    out = 0
    for idx, src in enumerate(rows):
        bit = 0
        for j in src:
            bit ^= u >> j & 1
        if bit:
            out |= 1 << idx
    return out

def bilinear(u, w, mons, index, k):
    out = 0
    us = [mons[i] for i in range(len(mons)) if u >> i & 1]
    ws = [mons[i] for i in range(len(mons)) if w >> i & 1]
    for a in us:
        for b in ws:
            if a & b == 0 and bin(a | b).count('1') <= k:
                out ^= 1 << index[a | b]
    return out

def veronese_spans(circ, N, k, leaf_desc):
    mons = monomials(N, k)
    index = {m: i for i, m in enumerate(mons)}
    V = []
    for i, nd in enumerate(circ):
        if nd[0] == 'leaf':
            d = leaf_desc[i]
            if d is None:
                V.append(None)
            else:
                base, gens = d
                B = [veronese(base, mons)]
                for g in gens:
                    pair = span_basis([veronese(0, mons), veronese(g, mons)])
                    B = span_basis([bilinear(u, w, mons, index, k) for u in B for w in pair])
                V.append(B)
        elif nd[0] == 'union':
            a, b = V[nd[1]], V[nd[2]]
            V.append(b if a is None else a if b is None else span_basis(a + b))
        elif nd[0] == 'sum':
            a, b = V[nd[1]], V[nd[2]]
            V.append(None if a is None or b is None else
                     span_basis([bilinear(u, w, mons, index, k) for u in a for w in b]))
        else:
            a = V[nd[1]]
            if a is None:
                V.append(None)
            else:
                rows = map_matrix(nd[2], N, k, mons, index)
                V.append(span_basis([apply_matrix(rows, u) for u in a]))
    return V, mons, index

bad = 0; cnt = 0; yes = 0
for trial in range(700):
    N = random.randint(2, 5)
    k = random.randint(1, min(3, N))
    size = random.randint(2, 8)
    circ = []; desc = {}
    for i in range(size):
        if i < 1 or random.random() < 0.25:
            if random.random() < 0.08:
                circ.append(('leaf', frozenset())); desc[i] = None
            else:
                base = random.getrandbits(N); gens = [random.getrandbits(N) for _ in range(random.randint(0, 2))]
                circ.append(('leaf', span_elements(base, gens))); desc[i] = (base, gens)
        else:
            r = random.random()
            if r < 0.4:
                cols = [random.getrandbits(N) if random.random() < 0.8 else 0 for _ in range(N)]
                circ.append(('map', random.randrange(i), (cols, random.getrandbits(N))))
            else:
                circ.append((random.choice(['union', 'sum']), random.randrange(i), random.randrange(i)))
    S = evaluate(circ)
    V, mons, index = veronese_spans(circ, N, k, desc)
    for g in range(size):
        cnt += 1
        if not S[g]:
            if V[g] is not None:
                bad += 1
            continue
        true_span = span_basis([veronese(x, mons) for x in S[g]])
        if V[g] is None or len(span_basis(V[g])) != len(true_span) or any(reduce_vec(u, true_span) for u in V[g]):
            bad += 1
            continue
        # a random prescription on k coordinates
        I0 = random.sample(range(N), k)
        vals = [random.randint(0, 1) for _ in I0]
        truth = any(all((x >> i & 1) == b for i, b in zip(I0, vals)) for x in S[g])
        p = {0}
        for i, b in zip(I0, vals):
            form = {1 << i} ^ ({0} if b == 0 else set())      # x_i + b + 1
            p = poly_mul(p, form)
        functional = 0
        for J in p:
            functional |= 1 << index[J]
        answer = any(bin(u & functional).count('1') & 1 for u in V[g])
        yes += truth
        if answer != truth:
            bad += 1
ck.ok(bad == 0, "span of the degree-k monomial vectors computed bottom-up, and k-bit prescriptions read from it: %d nodes of random circuits with wire maps (%d satisfiable prescriptions)" % (cnt, yes))

sys.exit(0 if ck.summary() else 1)
