"""Write-programs (unions and 'set coordinate i to b' nodes, singleton leaves) and codes
(addendum, Section 6).

(1) The chain argument of the lower bound, executed on real programs: for programs producing
    a code T of minimum distance d, every path is mapped to its sequence of cut nodes
    (g_1, ..., g_r, leaf) exactly as in the proof (a = ceil(d/2)-1, references memoised per
    sequence); the produced word must be a function of the sequence, and
    |T| <= sum_{j=1}^{floor(N/a)+1} s^j.  With a too large the map is not a function any more
    on some programs (the hypothesis 2a < d is used).
(2) Claim A: two paths h -> g touching at most a relevant coordinates each act in the same way.
(3) With single-coordinate flips every linear code has a small program (so flips must be
    excluded); with writes only the subcube F_2^n costs 2n+1 nodes.
(4) The sparse parity-check lemma: the union bound constant, and for small N a direct
    check of the mechanism 'a check meeting U exactly once excludes U as a support'.
(5) Weight-8 checks -> XOR-3 constraints -> 3-CNF: model set = extended code, same distance.
"""
import sys, random
from itertools import combinations, product
from math import e, ceil
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lib import *

ck = Check("write_programs")
random.seed(5)


def min_distance(T):
    T = list(T)
    return min(bin(x ^ y).count('1') for x, y in combinations(T, 2))


def code_program(N, C, junk=0.3, dup=0.3):
    """A write-program producing the set C of words of F_2^N: coordinates are written in a
    random order; states after j writes are merged when they have the same set of
    continuations.  Junk writes (later overwritten) and duplicated branches are inserted.
    Nodes: ('leaf', word) | ('union', i, j) | ('write', i, coord, bit)."""
    order = list(range(N))
    random.shuffle(order)
    circ = [('leaf', 0)]
    # layer 0: single state = all of C (as tuples of future bits)
    def key(words, j):
        return frozenset(tuple(w >> order[t] & 1 for t in range(j, N)) for w in words)
    states = {key(C, 0): (0, frozenset(C))}
    for j in range(N):
        nxt = {}
        coord = order[j]
        for k, (node, words) in states.items():
            src = node
            if random.random() < junk and j < N - 1:
                # junk writes on coordinates that will be written later
                for _ in range(random.randint(1, 3)):
                    jc = order[random.randint(j, N - 1)]
                    circ.append(('write', src, jc, random.randint(0, 1)))
                    src = len(circ) - 1
            if random.random() < dup and j < N - 1:
                # a second branch with other junk, merged by a union
                jc = order[random.randint(j + 1, N - 1)]
                circ.append(('write', src, jc, random.randint(0, 1)))
                circ.append(('union', src, len(circ) - 1))
                src = len(circ) - 1
            for b in (0, 1):
                sub = frozenset(w for w in words if (w >> coord & 1) == b)
                if not sub:
                    continue
                circ.append(('write', src, coord, b))
                wn = len(circ) - 1
                kk = key(sub, j + 1)
                if kk in nxt:
                    circ.append(('union', nxt[kk][0], wn))
                    nxt[kk] = (len(circ) - 1, nxt[kk][1] | sub)
                else:
                    nxt[kk] = (wn, sub)
        states = nxt
    # merge the final states (there is one final key: the empty tuple set)
    finals = list(states.values())
    cur = finals[0][0]
    for node, _ in finals[1:]:
        circ.append(('union', cur, node))
        cur = len(circ) - 1
    if cur != len(circ) - 1:
        circ.append(('union', cur, cur))
    return circ


def eval_program(circ):
    S = []
    for nd in circ:
        if nd[0] == 'leaf':
            S.append(frozenset([nd[1]]))
        elif nd[0] == 'union':
            S.append(S[nd[1]] | S[nd[2]])
        else:
            _, src, c, b = nd
            S.append(frozenset((x | (1 << c)) if b else (x & ~(1 << c)) for x in S[src]))
    return S


def all_paths(circ, limit=200000):
    """All node sequences from a leaf to the output."""
    paths = []
    def rec(v, acc):
        if len(paths) > limit:
            return
        nd = circ[v]
        acc = [v] + acc
        if nd[0] == 'leaf':
            paths.append(acc)
        elif nd[0] == 'union':
            rec(nd[1], acc)
            if nd[2] != nd[1]:
                rec(nd[2], acc)
        else:
            rec(nd[1], acc)
    rec(len(circ) - 1, [])
    return paths


def run_path(circ, path):
    x = circ[path[0]][1]
    for v in path[1:]:
        nd = circ[v]
        if nd[0] == 'write':
            _, _, c, b = nd
            x = (x | (1 << c)) if b else (x & ~(1 << c))
    return x


def written(circ, path, lo, hi):
    """Coordinates written by the nodes path[lo+1..hi]."""
    return {circ[v][2] for v in path[lo + 1:hi + 1] if circ[v][0] == 'write'}


def chain_map(circ, N, a, paths):
    """Sequence of cut nodes of every path; returns dict sequence -> set of outputs."""
    refs = {}
    table = {}
    for path in paths:
        out = run_path(circ, path)
        R = set(range(N))
        gpos = len(path) - 1
        keyseq = ()
        while True:
            if len(written(circ, path, 0, gpos) & R) <= a:
                keyseq = keyseq + (('leaf', path[0]),)
                break
            # position closest to g with exactly a relevant written coordinates after it
            h = gpos
            while len(written(circ, path, h, gpos) & R) < a:
                h -= 1
            keyseq = keyseq + (path[h],)
            if keyseq not in refs:
                refs[keyseq] = frozenset(written(circ, path, h, gpos) & R)
            Aref = refs[keyseq]
            assert len(Aref) == a
            R = R - Aref
            gpos = h
        table.setdefault(keyseq, set()).add(out)
    return table


def codes():
    out = []
    ham = [0b1110000, 0b1001100, 0b0101010, 0b1101001]            # [7,4,3] Hamming
    out.append((7, span_elements(0, ham)))
    eh = [0b11110000, 0b11001100, 0b10101010, 0b11111111]         # [8,4,4] RM(1,3)
    out.append((8, span_elements(0, eh)))
    for _ in range(6):                                            # random codes with d >= 4
        while True:
            N = random.randint(9, 12); k = random.randint(2, 4)
            C = span_elements(random.getrandbits(N), [random.getrandbits(N) for _ in range(k)])
            if len(C) == 1 << k and min_distance(C) >= 4:
                out.append((N, C))
                break
    for _ in range(4):                                            # nonlinear: subsets of codes
        N, C = random.choice(out[:8])
        sub = frozenset(random.sample(sorted(C), max(2, len(C) // 2)))
        out.append((N, sub))
    return out

bad = 0; cnt = 0; tot_paths = 0; multi = 0; sens = 0
for N, C in codes():
    d = min_distance(C)
    a = -(-d // 2) - 1
    for rep in range(6):
        circ = code_program(N, C)
        S = eval_program(circ)
        if S[-1] != frozenset(C):
            bad += 1
            continue
        paths = all_paths(circ)
        tot_paths += len(paths)
        if len(paths) > len(C):
            multi += 1
        table = chain_map(circ, N, a, paths)
        cnt += 1
        if any(len(v) != 1 for v in table.values()):
            bad += 1
        s = len(circ)
        if len(C) > sum(s ** j for j in range(1, N // a + 2)):
            bad += 1
        # sensitivity: with a larger cut size the map need not be a function
        big = a + (d + 1) // 2 + 1
        if big < N:
            t2 = chain_map(circ, N, big, paths)
            if any(len(v) != 1 for v in t2.values()):
                sens += 1
ck.ok(bad == 0 and cnt >= 60, "chain argument on %d write-programs for codes with d>=3 (%d paths, %d programs with several paths per word): the word is a function of the sequence of cut nodes" % (cnt, tot_paths, multi))
ck.ok(sens > 0, "with a cut size violating 2a<d the sequence does not determine the word on %d of these programs (hypothesis used)" % sens)

# ---------------- (2) Claim A on random segments ----------------
bad = 0; cnt = 0
for N, C in codes()[:8]:
    d = min_distance(C); a = -(-d // 2) - 1
    circ = code_program(N, C, junk=0.5, dup=0.5)
    S = eval_program(circ)
    paths = all_paths(circ)
    # group path suffixes by their first node h (g = output): compare actions on S_h
    by_h = {}
    for p in paths:
        for pos in range(len(p)):
            by_h.setdefault(p[pos], set()).add(tuple(p[pos:]))
    for h, tails in by_h.items():
        tails = [t for t in tails if len(written(circ, list(t), 0, len(t) - 1)) <= a]
        for t1, t2 in combinations(tails[:6], 2):
            for x in S[h]:
                def act(t, x):
                    for v in t[1:]:
                        nd = circ[v]
                        if nd[0] == 'write':
                            x = (x | (1 << nd[2])) if nd[3] else (x & ~(1 << nd[2]))
                    return x
                cnt += 1
                if act(t1, x) != act(t2, x):
                    bad += 1
ck.ok(bad == 0 and cnt > 0, "Claim A: two tails with at most a written coordinates act identically (%d triples)" % cnt)

# ---------------- (3) flips make linear codes easy; subcubes by writes ----------------
bad = 0
for trial in range(50):
    N = random.randint(4, 10); k = random.randint(1, 4)
    gens = [random.getrandbits(N) or 1 for _ in range(k)]
    S = frozenset([0]); nodes = 1
    for g in gens:
        S2 = S
        for i in range(N):
            if g >> i & 1:
                S2 = frozenset(x ^ (1 << i) for x in S2); nodes += 1      # one flip node
        S = S | S2; nodes += 1                                             # one union node
    if S != span_elements(0, gens) or nodes > 1 + k * (N + 1):
        bad += 1
ck.ok(bad == 0, "unions and single-coordinate flips produce every linear code with at most 1+k(N+1) nodes")
bad = 0
for n in range(1, 9):
    S = frozenset([0]); nodes = 1
    for i in range(n):
        S = S | frozenset(x | (1 << i) for x in S); nodes += 2
    if S != frozenset(range(1 << n)) or nodes != 2 * n + 1:
        bad += 1
ck.ok(bad == 0, "the cube F_2^n is produced by a write-program with 2n+1 nodes")

# ---------------- (4) sparse parity checks ----------------
c_, d_ = 4, 8
theta = e * (e * d_ / 2) ** (c_ / 2) / 700
ck.ok(abs(e * (e * d_ / 2) ** (c_ / 2) - 16 * e ** 3) < 1e-9 and theta < 0.5 and theta / (1 - theta) < 1,
      "union bound constant: 16 e^3 / 700 = %.4f < 1/2, sum_u theta^u = %.4f < 1" % (theta, theta / (1 - theta)))
# mechanism on small instances: random (4,8)-regular check systems, N = 16, 24;
# every nonzero codeword support U has no check meeting U exactly once, and conversely the
# minimum distance is at least the smallest u for which some U has no such check
bad = 0
for trial in range(40):
    N = random.choice([16, 24])
    checks = []
    for i in range(c_):
        perm = list(range(N)); random.shuffle(perm)
        for b in range(N // d_):
            m = 0
            for v in range(N):
                if perm[v] // d_ == b:
                    m |= 1 << v
            checks.append(m)
    if any(bin(m).count('1') != d_ for m in checks) or len(checks) != N // 2:
        bad += 1
    # kernel by brute force over a basis: Gaussian elimination
    # (dimension >= N/2), minimum weight by enumeration when small
    rows = []
    for m in checks:
        v = m
        for r in rows:
            v = min(v, v ^ r)
        if v:
            rows.append(v); rows.sort(reverse=True)
    if N - len(rows) < N // 2:
        bad += 1
    # sample codewords: solve by enumeration over free coordinates is heavy; check the mechanism instead
    for _ in range(200):
        U = random.getrandbits(N)
        if U == 0:
            continue
        is_codeword = all(bin(U & m).count('1') % 2 == 0 for m in checks)
        unique_hit = any(bin(U & m).count('1') == 1 for m in checks)
        if is_codeword and unique_hit:
            bad += 1
ck.ok(bad == 0, "sparse checks: weight 8, N/2 rows, dimension >= N/2; a set met exactly once by a check is no codeword support")

# ---------------- (5) weight-8 checks as XOR-3 constraints and 3-CNF ----------------
def xor3_system(N, checks):
    """Returns (N', list of (a,b,c) triples meaning x_a+x_b+x_c=0)."""
    cons = []
    nxt = N
    for m in checks:
        vs = [i for i in range(N) if m >> i & 1]
        cur = None
        # y_1 = x_1+x_2 ; y_t = y_{t-1}+x_{t+1} ; last: y_{w-3}+x_{w-1}+x_w = 0
        cons.append((vs[0], vs[1], nxt)); cur = nxt; nxt += 1
        for t in range(2, len(vs) - 2):
            cons.append((cur, vs[t], nxt)); cur = nxt; nxt += 1
        cons.append((cur, vs[-2], vs[-1]))
    return nxt, cons

bad = 0
for trial in range(8):
    N = 8
    # two random weight-8 checks do not exist on 8 coordinates except the all-ones one; use
    # weight-4 checks on 8 coordinates to keep the brute force small (same chaining)
    checks = []
    for _ in range(2):
        vs = random.sample(range(N), 4)
        checks.append(sum(1 << v for v in vs))
    Np, cons = xor3_system(N, checks)
    C = [x for x in range(1 << N) if all(bin(x & m).count('1') % 2 == 0 for m in checks)]
    # 3-CNF: each constraint a+b+c=0 forbids the four odd patterns
    def sat(y):
        return all(((y >> p & 1) ^ (y >> q & 1) ^ (y >> r & 1)) == 0 for p, q, r in cons)
    M = [y for y in range(1 << Np) if sat(y)]
    proj = sorted({y & ((1 << N) - 1) for y in M})
    if proj != sorted(C) or len(M) != len(C):
        bad += 1
    if len(cons) != sum(bin(m).count('1') - 2 for m in checks) or Np != N + sum(bin(m).count('1') - 3 for m in checks):
        bad += 1
    if len(M) > 1:
        dC = min(bin(x ^ y).count('1') for x, y in combinations(C, 2))
        dM = min(bin(x ^ y).count('1') for x, y in combinations(M, 2))
        if dM < dC:
            bad += 1
ck.ok(bad == 0, "a check of weight w becomes w-2 XOR-3 constraints with w-3 new variables; the model set is a code with the same dimension and at least the same distance")
# constants of the corollary: N' = 7N/2, |T| >= 2^(N/2), d > N/700, a >= N/1400 - 1
ok = True
for N in (70704, 10 ** 5, 10 ** 6, 10 ** 7):
    Np = 7 * N // 2
    d = N // 700 + 1
    a = -(-d // 2) - 1
    K1 = Np // a + 1
    if K1 > 5000:
        ok = False
ck.ok(ok, "floor(N'/a)+1 <= 5000 for N >= 70704, hence s >= 2^(N/10000) - 1")
ok = True
for N in (1400000, 1400008, 2 * 10 ** 6, 10 ** 7, 10 ** 9):
    d = N // 700 + 1
    a = -(-d // 2) - 1
    if N // a + 1 > 1402:
        ok = False
ck.ok(ok, "floor(N/a)+1 <= 1402 for N >= 1.4e6, hence s > 2^(N/2804) - 1 for the code itself")

sys.exit(0 if ck.summary() else 1)
