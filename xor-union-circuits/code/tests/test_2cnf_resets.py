"""Reset circuits for 2-CNFs of arbitrary signs and for the class (*) (addendum, Section 3).

A literal is a pair (variable, sign), sign 1 for x, 0 for not x.  A clause is a tuple of literals.
Implication graph of a 2-CNF G: clause (u or v) gives arcs not-u -> v and not-v -> u
(a unit clause (u) gives not-u -> u).  R_G(l) = literals reachable from l (l included).
sigma_l = the map setting every literal of R_G(l) to true (defined when R_G(l) is consistent).

Construction: W_0 = F_2^n;  W_j = union over the literals l of clause c_j with R_{j-1}(l)
consistent of sigma_l(W_{j-1}), R_{j-1} computed in the 2-CNF part already processed.

(1) Retraction lemma: sigma_l(Mod(G)) = Mod(G) n {l}, exhaustive over all 2-CNFs on 3 variables.
(2) The construction produces Mod(F) for every satisfiable 2-CNF: exhaustive on 3 variables
    (2^18 formulas), random on up to 9 variables; node counts.
(3) Class (*): F = G and H, H clauses of any width, no literal of H reaching in G the negation
    of a literal of H: random instances.
(4) Expansion into (union, XOR-sum, Z_i) nodes: at most 1 + sum_c |c| (n+2) + (|c|-1) nodes.
(5) Where the method stops: W = Mod(x1 and x2 -> x3), l = not x3: no affine map of F_2^3 sends
    W onto W n {l} (all 4096 affine maps); statistics over all subsets W of F_2^3.
"""
import sys, random
from itertools import combinations, product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lib import *

ck = Check("2cnf_resets")
random.seed(7)


def neg(l):
    return (l[0], 1 - l[1])


def sat_lit(x, l):
    return (x >> l[0] & 1) == l[1]


def models(n, clauses):
    return frozenset(x for x in range(1 << n) if all(any(sat_lit(x, l) for l in c) for c in clauses))


def reach(n, G, l):
    """Literals reachable from l in the implication graph of the 2-CNF G (clauses of width <= 2)."""
    adj = {}
    for c in G:
        if len(c) == 1:
            u = v = c[0]
        else:
            u, v = c
        adj.setdefault(neg(u), set()).add(v)
        adj.setdefault(neg(v), set()).add(u)
    seen = {l}
    stack = [l]
    while stack:
        a = stack.pop()
        for b in adj.get(a, ()):
            if b not in seen:
                seen.add(b)
                stack.append(b)
    return seen


def consistent(R):
    return not any(neg(l) in R for l in R)


def sigma(n, R):
    return set_coords_map(n, {v: s for (v, s) in R})


def build(n, G, H=()):
    """Sum-free circuit with 'set' maps on wires for Mod(G and H) (G: 2-CNF, H: clauses under (*)).
    Returns (circuit, number of single-coordinate set operations used)."""
    circ = [('leaf', frozenset(range(1 << n)))]
    cur = 0
    sets_used = 0
    done = []
    for c in list(G) + list(H):
        Gpart = done if c in G and len(done) < len(G) else list(G)
        acc = None
        for l in dict.fromkeys(c):
            R = reach(n, Gpart, l)
            if not consistent(R):
                continue
            circ.append(('map', cur, sigma(n, R)))
            sets_used += len(R)
            mnode = len(circ) - 1
            if acc is None:
                acc = mnode
            else:
                circ.append(('union', acc, mnode))
                acc = len(circ) - 1
        if acc is None:
            return None, None          # formula unsatisfiable
        cur = acc
        if len(done) < len(G):
            done.append(c)
    return circ, sets_used


# all clauses of width <= 2 over 3 variables, without tautologies
n = 3
lits = [(v, s) for v in range(n) for s in (0, 1)]
all_clauses = [(l,) for l in lits] + [(a, b) for a, b in combinations(lits, 2) if a[0] != b[0]]
assert len(all_clauses) == 18

# ---------------- (1) retraction lemma, exhaustive n = 3 ----------------
bad = 0; cnt = 0
for mask in range(1 << 18):
    G = [all_clauses[i] for i in range(18) if mask >> i & 1]
    M = models(n, G)
    if not M:
        continue
    for l in lits:
        R = reach(n, G, l)
        Ml = frozenset(x for x in M if sat_lit(x, l))
        if consistent(R):
            cnt += 1
            if image(sigma(n, R), M) != Ml:
                bad += 1
        else:
            if Ml:
                bad += 1
ck.ok(bad == 0, "retraction lemma sigma_l(Mod G) = Mod(G) n {l}: all satisfiable 2-CNFs on 3 variables (%d pairs)" % cnt)

# ---------------- (2) construction, exhaustive n = 3 ----------------
bad = 0; sat = 0; unsat_ok = 0; maxnodes = 0
for mask in range(1 << 18):
    G = [all_clauses[i] for i in range(18) if mask >> i & 1]
    M = models(n, G)
    circ, _ = build(n, G)
    if not M:
        if circ is None:
            unsat_ok += 1
        else:
            # the construction may only fail to detect unsatisfiability by producing something;
            # it must never happen: an empty intersection shows up as "no consistent literal"
            bad += 1
        continue
    sat += 1
    if circ is None or evaluate(circ)[-1] != M or count_nodes(circ) > len(G) + 1:
        bad += 1
ck.ok(bad == 0, "construction = Mod(F), <= m+1 nodes: all 2^18 2-CNFs on 3 variables (%d satisfiable, %d unsatisfiable detected)" % (sat, unsat_ok))

# random 2-CNFs, n up to 9, random clause order, including unit clauses and repeated clauses
bad = 0; cnt = 0
for trial in range(3000):
    n = random.randint(2, 9)
    m = random.randint(1, 3 * n)
    G = []
    for _ in range(m):
        if random.random() < 0.1:
            G.append(((random.randrange(n), random.randint(0, 1)),))
        else:
            a, b = random.sample(range(n), 2)
            G.append(((a, random.randint(0, 1)), (b, random.randint(0, 1))))
    M = models(n, G)
    circ, _ = build(n, G)
    if not M:
        if circ is not None:
            bad += 1
        continue
    cnt += 1
    if circ is None or evaluate(circ)[-1] != M or count_nodes(circ) > len(G) + 1:
        bad += 1
ck.ok(bad == 0, "construction on random 2-CNFs with 2..9 variables (%d satisfiable instances)" % cnt)

# ---------------- (3) class (*) ----------------
def star_ok(n, G, H):
    Lam = {l for c in H for l in c}
    for l in Lam:
        R = reach(n, G, l)
        if any(neg(lp) in R for lp in Lam):
            return False
    return True

bad = 0; cnt = 0; cnt_mixed = 0
for trial in range(20000):
    n = random.randint(3, 8)
    G = []
    for _ in range(random.randint(0, 2 * n)):
        a, b = random.sample(range(n), 2)
        G.append(((a, random.randint(0, 1)), (b, random.randint(0, 1))))
    H = []
    pol = [random.randint(0, 1) for _ in range(n)]       # H uses variable v with sign pol[v] only
    for _ in range(random.randint(1, n)):
        w = random.randint(2, min(4, n))
        vs = random.sample(range(n), w)
        H.append(tuple((v, pol[v]) for v in vs))
    if not star_ok(n, G, H):
        continue
    M = models(n, G + H)
    if not M:
        continue
    cnt += 1
    if any(len({s for (_, s) in c}) > 1 for c in G + H):
        cnt_mixed += 1
    circ, _ = build(n, G, H)
    if circ is None or evaluate(circ)[-1] != M:
        bad += 1
    elif count_nodes(circ) > 1 + sum(len(c) - 1 for c in G + H):
        bad += 1
ck.ok(bad == 0 and cnt > 300, "class (*): %d random satisfiable instances (%d with clauses of mixed signs)" % (cnt, cnt_mixed))

# negative CNFs (G empty) are in (*): Observation 6.1 of the paper is the special case
bad = 0
for trial in range(300):
    n = random.randint(3, 8)
    H = [tuple((v, 0) for v in random.sample(range(n), random.randint(1, min(4, n)))) for _ in range(random.randint(1, 2 * n))]
    assert star_ok(n, [], H)
    circ, _ = build(n, [], H)
    if evaluate(circ)[-1] != models(n, H):
        bad += 1
ck.ok(bad == 0, "negative CNFs: the construction specialises to the reset circuit of Observation 6.1")

# without (*) the same recipe is wrong in general (so the hypothesis is used)
wrong = 0; tried = 0
for trial in range(3000):
    n = random.randint(3, 6)
    H = [tuple((v, random.randint(0, 1)) for v in random.sample(range(n), 3)) for _ in range(random.randint(2, 2 * n))]
    M = models(n, H)
    if not M:
        continue
    tried += 1
    circ, _ = build(n, [], H)
    if circ is None or evaluate(circ)[-1] != M:
        wrong += 1
ck.ok(wrong > 0, "mixed 3-CNFs: the recipe fails on %d of %d random satisfiable instances (as expected)" % (wrong, tried))

# ---------------- (4) expansion into (union, sum, Z_i) nodes ----------------
def expand(n, circ):
    """Replace each 'set' map by reset nodes Z_i (one per coordinate set) followed, if some
    coordinate is set to 1, by a singleton leaf and a sum node.  Returns the new circuit."""
    out = []
    idx = {}
    for i, nd in enumerate(circ):
        if nd[0] == 'map':
            cols, const = nd[2]
            cur = idx[nd[1]]
            for b in range(n):
                if cols[b] == 0:
                    out.append(('map', cur, set_coords_map(n, {b: 0})))   # the reset node Z_b
                    cur = len(out) - 1
            if const:
                out.append(('leaf', frozenset([const])))
                out.append(('sum', cur, len(out) - 1))
                cur = len(out) - 1
            idx[i] = cur
        elif nd[0] == 'leaf':
            out.append(nd)
            idx[i] = len(out) - 1
        else:
            out.append((nd[0], idx[nd[1]], idx[nd[2]]))
            idx[i] = len(out) - 1
    return out

bad = 0; cnt = 0
for trial in range(1500):
    n = random.randint(2, 8)
    G = []
    for _ in range(random.randint(1, 3 * n)):
        a, b = random.sample(range(n), 2)
        G.append(((a, random.randint(0, 1)), (b, random.randint(0, 1))))
    M = models(n, G)
    if not M:
        continue
    circ, _ = build(n, G)
    ex = expand(n, circ)
    cnt += 1
    total = count_nodes(ex, count_maps=True)      # resets are counted as nodes here
    if evaluate(ex)[-1] != M or total > 1 + len(G) * (2 * n + 5):
        bad += 1
ck.ok(bad == 0, "expansion into (union, sum, Z_i)-circuits: correct, at most 1+m(2n+5) nodes (%d instances)" % cnt)

# ---------------- (5) where the method stops ----------------
n = 3
W = models(3, [((0, 0), (1, 0), (2, 1))])          # x1 and x2 -> x3 : all words except 110
target = frozenset(x for x in W if not (x >> 2 & 1))
found = False
for const in range(8):
    for c0 in range(8):
        for c1 in range(8):
            for c2 in range(8):
                if image(([c0, c1, c2], const), W) == target:
                    found = True
ck.ok(len(W) == 7 and not found,
      "W = Mod(x1&x2 -> x3): W n {x3=0} is the image of W under none of the 4096 affine maps of F_2^3")
ck.ok(image(set_coords_map(3, {0: 0, 2: 0}), W) | image(set_coords_map(3, {1: 0, 2: 0}), W) == target,
      "... but it is the union of two reset images Z_1Z_3(W) u Z_2Z_3(W)")

# statistics over all nonempty W in F_2^3 and all literals l with W n {l} nonempty
maps = [([c0, c1, c2], const) for const in range(8) for c0 in range(8) for c1 in range(8) for c2 in range(8)]
imgs_cache = {}
tot = 0; nomap = 0; noset = 0
for wmask in range(1, 256):
    W = frozenset(x for x in range(8) if wmask >> x & 1)
    imgs = {image(f, W) for f in maps}
    setimgs = set()
    for assign in product((None, 0, 1), repeat=3):
        setimgs.add(image(set_coords_map(3, {i: b for i, b in enumerate(assign) if b is not None}), W))
    for l in lits:
        T = frozenset(x for x in W if sat_lit(x, l))
        if not T or T == W:
            continue
        tot += 1
        if T not in imgs:
            nomap += 1
        if T not in setimgs:
            noset += 1
print("INFO  pairs (W, l) on 3 variables with W n {l} a nonempty proper subset: %d;"
      " not the image of W under one 'set' map: %d; under no affine map at all: %d" % (tot, noset, nomap))
ck.ok(nomap > 0 and noset >= nomap, "single-map filtering fails for %d of %d pairs (W,l) on 3 variables" % (nomap, tot))

sys.exit(0 if ck.summary() else 1)
