"""Theorem 11.5 (normal form): a union-only circuit with affine wire maps, s nodes, over F_2^{n'},
with linear output map lam, produces the same set as a linear choice chain
    Z_0 = {v0},  Z_j = A_j Z_{j-1} U B_j Z_{j-1},  T = lam'(Z_D)
of width w = s'(n'+1) <= 3s(n'+1) and length D <= (L-1) + sum dim(leaves) + (s'-1),
where s' <= 3s is the number of nodes after splitting fan-out. The construction below is the
one of the proof, executed literally; we compare lam(S_out) with lam'(Z_D) on random circuits,
and check that every final state is a pure state at the output block. Conversely a chain is a
union-only circuit with D+1 nodes (checked too). Also: Corollary 11.6 pipeline on Sidon targets
(sum elimination of Theorem 10.9 followed by the chain), on random circuits with sums whose
output is a Sidon set.
"""
import random, sys
from lib_wm import *


def to_chain(circ, n, lam):
    """circ: union-only WM circuit (leaf/union/un). lam: linear map (cols, 0) F^n -> F^N.
    Returns (v0, steps, out_map, w, stats) or None if the output is empty."""
    S = evaluate_wm(circ)
    s = len(circ)
    if not S[-1]:
        return None
    # wires (tail, head, map), dropping empty tails and empty nodes
    wires = []
    leaves = []
    for v, nd in enumerate(circ):
        if not S[v]:
            continue
        if nd[0] == 'leaf':
            leaves.append(v)
        elif nd[0] == 'un':
            i, f = nd[1]
            wires.append((i, v, f))
        else:
            for (i, f) in (nd[1], nd[2]):
                if S[i]:
                    wires.append((i, v, f))
    out = s - 1
    # nodes reaching out
    reach = {out}
    changed = True
    while changed:
        changed = False
        for (u, v, f) in wires:
            if v in reach and u not in reach:
                reach.add(u); changed = True
    wires = [(u, v, f) for (u, v, f) in wires if u in reach and v in reach]
    leaves = [l for l in leaves if l in reach]
    nodes = sorted(reach)
    # out-wires per node, then split fan-out > 2 with copy nodes (identity wires)
    outw = {v: [] for v in nodes}
    for (u, v, f) in wires:
        outw[u].append((v, f))
    idn = identity(n)
    next_id = max(nodes) + 1
    allnodes = list(nodes)
    for v in list(nodes):
        lst = outw[v]
        if len(lst) <= 2:
            continue
        # v keeps lst[0] and a wire to c1; c1 keeps lst[1] and a wire to c2; ...
        cur = v
        rest = lst
        outw[cur] = []
        while len(rest) > 2:
            c = next_id; next_id += 1
            allnodes.append(c)
            outw[cur] = [rest[0], (c, idn)]
            outw[c] = []
            cur = c
            rest = rest[1:]
        outw[cur] = list(rest)
    sp = len(allnodes)
    block = {v: k for k, v in enumerate(allnodes)}
    B_ = n + 1                     # block size; bit n of a block = homogeneous coordinate
    w = sp * B_

    def bit(v, i):
        return 1 << (block[v] * B_ + i)

    def lift_into(v, x, t):       # word with block v = (x, t)
        y = 0
        for i in range(n):
            if x >> i & 1:
                y |= bit(v, i)
        if t:
            y |= bit(v, n)
        return y

    def ident_cols():
        return [1 << k for k in range(w)]

    steps = []
    # prefix 1: choose the leaf
    pts = {l: circ[l][1] for l in leaves}
    v0 = lift_into(leaves[0], pts[leaves[0]][0], 1)
    for a in range(len(leaves) - 1):
        la, lb = leaves[a], leaves[a + 1]
        Bc = ident_cols()
        for i in range(n):
            Bc[block[la] * B_ + i] = 0
        Bc[block[la] * B_ + n] = lift_into(lb, pts[lb][0], 1)
        steps.append(((ident_cols(), 0), (Bc, 0)))
    # prefix 2: add basis vectors of the chosen leaf
    for l in leaves:
        for b in pts[l][1]:
            Bc = ident_cols()
            Bc[block[l] * B_ + n] = bit(l, n) | lift_into(l, b, 0)
            steps.append(((ident_cols(), 0), (Bc, 0)))
    # rounds
    def move_cols(choice):
        cols = [0] * w
        for v in allnodes:
            if v == out:
                for i in range(B_):
                    cols[block[v] * B_ + i] = bit(v, i)
                continue
            lst = outw[v]
            h, f = lst[min(choice, len(lst) - 1)]
            M, b = f
            for i in range(n):
                cols[block[v] * B_ + i] = lift_into(h, M[i], 0)
            cols[block[v] * B_ + n] = lift_into(h, b, 1)
        return cols
    for _ in range(sp - 1):
        steps.append(((move_cols(0), 0), (move_cols(1), 0)))
    # output map
    ocols = [0] * w
    for i in range(n):
        ocols[block[out] * B_ + i] = lam[0][i]
    stats = dict(s=s, sp=sp, w=w, D=len(steps), L=len(leaves),
                 dims=sum(len(pts[l][1]) for l in leaves))
    return v0, steps, (ocols, 0), w, stats, block[out] * B_


def chain_to_circuit(v0, steps):
    circ = [('leaf', (v0, []))]
    for (A, B) in steps:
        k = len(circ) - 1
        circ.append(('union', (k, A), (k, B)))
    return circ


def sum_eliminate(circ):
    """Theorem 10.9: replace every sum node g1 (+) g2 by (g1 + w2) U (g2 + w1), w_i in S_{g_i}.
    Wire maps are kept: the new node is a union of the two translated images."""
    S = evaluate_wm(circ)
    new = []
    for v, nd in enumerate(circ):
        if nd[0] != 'sum':
            new.append(nd); continue
        (i, f), (j, g) = nd[1], nd[2]
        A = sorted(apply_aff(f, x) for x in S[i]); B = sorted(apply_aff(g, x) for x in S[j])
        if not A or not B:
            new.append(('leaf', None)); continue
        w1, w2 = A[0], B[0]                       # images of fixed elements
        f2 = (f[0], f[1] ^ w2)                    # x -> f(x) + w2
        g2 = (g[0], g[1] ^ w1)
        new.append(('union', (i, f2), (j, g2)))
    return new


rng = random.Random(2026)
ok = True
worst = {}
count = 0
for trial in range(1500):
    n = rng.randrange(1, 5)
    s = rng.randrange(1, 12)
    N = rng.randrange(1, 5)
    circ = random_wm(n, s, rng, ops=('union', 'union', 'un'), leaf_dim_max=2)
    lam = ([rng.getrandbits(N) for _ in range(n)], 0)
    S = evaluate_wm(circ)
    T = frozenset(apply_aff(lam, x) for x in S[-1])
    res = to_chain(circ, n, lam)
    if res is None:
        ok &= (T == frozenset()); continue
    v0, steps, omap, w, st, outoff = res
    Z = run_chain(v0, steps)
    # pure states at the output block
    mask_out = ((1 << (n + 1)) - 1) << outoff
    pure = all((z & ~mask_out) == 0 and (z >> (outoff + n)) & 1 for z in Z)
    T2 = frozenset(apply_aff(omap, z) for z in Z)
    good = (T2 == T) and pure
    good &= st['sp'] <= 3 * s and w <= 3 * s * (n + 1)
    good &= st['D'] <= (st['L'] - 1) + st['dims'] + (st['sp'] - 1)
    # converse: the chain as a union-only circuit with D+1 nodes
    cc = chain_to_circuit(v0, steps)
    good &= evaluate_wm(cc)[-1] == Z and len(cc) == len(steps) + 1
    if not good:
        print("FAIL", trial, circ, st)
        ok = False
        break
    count += 1
print(f"chain normal form: {count} random union-only circuits (n'<=4, s<=11, fan-out, empty "
      f"leaves, affine wire maps): lam(S_out) = output of the chain, pure final states, "
      f"s'<=3s, w<=3s(n'+1), D within bound, chain = circuit with D+1 nodes: {ok}")

# Corollary 11.6 pipeline: circuits with sums whose lam-image is Sidon with >= 4 words
cnt = 0; tried = 0
while cnt < 300 and tried < 200000:
    tried += 1
    n = rng.randrange(2, 5)
    s = rng.randrange(3, 9)
    circ = random_wm(n, s, rng, ops=('union', 'sum', 'un'), leaf_dim_max=1)
    N = rng.randrange(3, 6)
    lam = ([rng.getrandbits(N) for _ in range(n)], 0)
    S = evaluate_wm(circ)
    T = frozenset(apply_aff(lam, x) for x in S[-1])
    if len(T) < 4 or not is_sidon(T):
        continue
    if not any(nd[0] == 'sum' for nd in circ):
        continue
    e = sum_eliminate(circ)
    Se = evaluate_wm(e)
    Te = frozenset(apply_aff(lam, x) for x in Se[-1])
    if Te != T or not Se[-1] <= S[-1]:
        print("FAIL elimination", circ); ok = False; break
    v0, steps, omap, w, st, outoff = to_chain(e, n, lam)
    T2 = frozenset(apply_aff(omap, z) for z in run_chain(v0, steps))
    if T2 != T:
        print("FAIL chain after elimination", circ); ok = False; break
    cnt += 1
print(f"Corollary 11.6 pipeline: {cnt} random circuits with sum nodes and Sidon output (>=4 words): "
      f"elimination keeps lam(S), chain reproduces it: {ok}")
print("PASS" if ok else "FAIL")
import sys as _sys
_sys.exit(0 if ok else 1)
