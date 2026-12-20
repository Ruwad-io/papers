#!/usr/bin/env python3
"""Checks for Section 6 of the paper (reset gates, wire maps, parity filters).

  (1) Reset circuits: for random negative CNFs (all literals negated), the circuit
        W_0 = F_2^n,   W_j = union over i in C_j of E_i(W_{j-1})
      (E_i = set coordinate i to 0) produces exactly the model set; node count
      1 + sum_j (2|C_j| - 1).  Also for independent sets of random graphs.
  (2) The same with coordinate transpositions into a zero reservoir and one final
      projection.
  (3) The construction is wrong for mixed signs: explicit counterexample, and the
      'set to 1' analogue fails on (not x1 or not x2) and (x1 or x2).
  (4) Composed diagonal masks of the reset circuit = model set (number of composed
      linear maps is |M|).
  (5) Unfolding of wire maps (the wire-map observation of Section 6): a circuit whose wires carry linear maps
      is unfolded into copies (g, L); the unfolded (union, sum)-circuit produces the same
      set and has at most 5K nodes, K = number of pairs (g, L).
  (6) Parity filters (the filter observation of Section 6): fibre decomposition S^u = S n H^{-1}(u) commutes
      with union and sum as claimed.
  (7) Dual-rail remark: for an arbitrary CNF F on n variables, the set D of partial
      assignments (two rails per variable, not both set) that falsify no clause is the
      model set of a negative CNF on 2n coordinates, hence has a reset circuit; the
      words of D of weight n are exactly the models of F.
  (8) Parity branching identity used in the remark on linear branching programs.

Standard library only.
"""
import itertools
import random
import sys

FAILS = 0


def report(name, ok, detail=""):
    global FAILS
    print(("PASS" if ok else "FAIL"), name, detail)
    if not ok:
        FAILS += 1


def xsum(A, B):
    return {a ^ b for a in A for b in B}


def reset(W, i):
    return {w & ~(1 << i) for w in W}


def models_negative(n, clauses):
    return {x for x in range(1 << n) if all(any(not (x >> i) & 1 for i in c) for c in clauses)}


def reset_circuit(n, clauses):
    W = set(range(1 << n))
    nodes = 1
    for c in clauses:
        W = set().union(*(reset(W, i) for i in c))
        nodes += 2 * len(c) - 1
    return W, nodes


def swap_circuit(n, clauses):
    m = len(clauses)
    W = set(range(1 << n))          # reservoir coordinates n..n+m-1 are 0
    for j, c in enumerate(clauses):
        fresh = n + j
        new = set()
        for i in c:
            for w in W:
                assert not (w >> fresh) & 1
                bi = (w >> i) & 1
                new.add((w & ~(1 << i)) | (bi << fresh))     # transposition (i fresh)
        W = new
    return {w & ((1 << n) - 1) for w in W}


def test_reset(rng):
    bad = cnt = 0
    for _ in range(400):
        n = rng.randrange(1, 9)
        clauses = [tuple(rng.sample(range(n), rng.randrange(1, min(n, 4) + 1)))
                   for _ in range(rng.randrange(0, 8))]
        M = models_negative(n, clauses)
        W, nodes = reset_circuit(n, clauses)
        cnt += 1
        bad += (W != M) or nodes != 1 + sum(2 * len(c) - 1 for c in clauses)
        bad += swap_circuit(n, clauses) != M
    report("reset circuit and swap-with-reservoir circuit = model set (negative CNFs)",
           bad == 0, f"({cnt} random formulas)")
    bad = 0
    for _ in range(200):
        n = rng.randrange(2, 9)
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.35]
        ind = {x for x in range(1 << n) if all(not ((x >> i) & (x >> j) & 1) for i, j in edges)}
        W, nodes = reset_circuit(n, edges)
        bad += W != ind or nodes != 1 + 3 * len(edges)
    report("reset circuit = independent sets, 1 + 3|E| nodes", bad == 0, "(200 random graphs)")


def test_mixed_signs():
    # clause 1: (not x1 or not x2); clause 2: (x1 or x2).  'Filtering by set/reset':
    n = 2
    W = set(range(4))
    W = reset(W, 0) | reset(W, 1)                       # models of clause 1: {00,01,10}
    set1 = lambda W, i: {w | (1 << i) for w in W}
    W2 = set1(W, 0) | set1(W, 1)                        # naive analogue for (x1 or x2)
    true_models = {0b01, 0b10}
    report("mixed signs: set-to-1 analogue re-creates the forbidden word 11",
           W2 != true_models and 0b11 in W2)
    # the identity E_i(W) = W n {x_i = 0} needs W to be a down-set:
    W = {0b111}
    report("E_i(W) = W n {x_i=0} fails for W = {111}",
           (reset(W, 0) | reset(W, 1) | reset(W, 2)) != set())


def test_masks():
    # composed maps of the reset circuit for the six-site block: one diagonal mask per model
    n = 6
    C, D = 0b000111, 0b111000
    clauses = [t for t in itertools.combinations(range(n), 3)
               if sum(1 << i for i in t) not in (C, D)]
    M = models_negative(n, clauses)
    masks = {(1 << n) - 1}
    for c in clauses:
        masks = set().union(*(reset(masks, i) for i in c))
    report("composed diagonal masks of the reset circuit of R6 = its 24 models",
           masks == M and len(M) == 24)
    # In general the composed masks are the models w whose zero set Z can be injectively
    # assigned to clauses containing them (the source note claimed 'masks = models' only
    # for the six-site family; it is false e.g. for trees, where 0 is not a mask).
    rng = random.Random(5)
    bad = strict = 0
    for _ in range(150):
        n = rng.randrange(2, 8)
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.35]
        ind = models_negative(n, edges)
        masks = {(1 << n) - 1}
        for c in edges:
            masks = set().union(*(reset(masks, i) for i in c))

        def has_injection(Z):
            # Hall's condition by brute force over subsets of Z
            for k in range(1, len(Z) + 1):
                for T in itertools.combinations(Z, k):
                    if len([e for e in edges if set(e) & set(T)]) < k:
                        return False
            return True

        pred = {w for w in ind if has_injection([i for i in range(n) if not (w >> i) & 1])}
        bad += masks != pred or not masks <= ind
        strict += masks != ind
    report("composed masks = models whose zero set injects into the clauses (subset of M)",
           bad == 0, f"(150 random graphs; strict subset of M in {strict} of them)")


# ----------------------------------------------------------------- (5) wire maps
def apply_lin(L, x, n):
    """L = tuple of n column images (ints): L(x) = xor of L[i] for bits i of x."""
    y = 0
    for i in range(n):
        if (x >> i) & 1:
            y ^= L[i]
    return y


def compose(L1, L2, n):
    """(L1 o L2)(x) = L1(L2(x))"""
    return tuple(apply_lin(L1, L2[i], n) for i in range(n))


def eval_wire_circuit(circ, n):
    """nodes: ("leaf", S) | (op, (i, Mi, bi), (j, Mj, bj)) with op in {"union","sum"};
    a wire (i, M, b) carries the affine map x -> M x + b."""
    val = []
    for node in circ:
        if node[0] == "leaf":
            val.append(set(node[1]))
        else:
            ins = [{apply_lin(M, x, n) ^ b for x in val[i]} for (i, M, b) in node[1:]]
            val.append(ins[0] | ins[1] if node[0] == "union" else xsum(ins[0], ins[1]))
    return val


def unfold(circ, n):
    """Unfold into copies (g, L) computing L(S_g); returns (set produced, K, #nodes)."""
    ident = tuple(1 << i for i in range(n))
    memo = {}
    count = [0]

    def rec(g, L):
        key = (g, L)
        if key in memo:
            return memo[key]
        node = circ[g]
        if node[0] == "leaf":
            out = {apply_lin(L, x, n) for x in node[1]}      # affine leaf, 1 node
            count[0] += 1
        else:
            parts = []
            for (i, M, b) in node[1:]:
                child = rec(i, compose(L, M, n))
                parts.append({x ^ apply_lin(L, b, n) for x in child})  # + singleton: 2 nodes
                count[0] += 2
            out = parts[0] | parts[1] if node[0] == "union" else xsum(parts[0], parts[1])
            count[0] += 1
        memo[key] = out
        return out

    out = rec(len(circ) - 1, ident)
    return out, len(memo), count[0]


def test_unfold(rng):
    n = 4
    bad = cnt = 0
    for _ in range(600):
        circ = []
        for _ in range(rng.randrange(1, 4)):
            a = rng.randrange(1 << n)
            L = {a}
            for _ in range(rng.randrange(0, 3)):
                w = rng.randrange(1 << n)
                L |= {x ^ w for x in L}
            circ.append(("leaf", L))
        for _ in range(rng.randrange(1, 6)):
            wires = []
            for _ in range(2):
                i = rng.randrange(len(circ))
                kind = rng.random()
                if kind < 0.4:
                    M = tuple(1 << t for t in range(n))                 # identity
                elif kind < 0.8:
                    z = rng.randrange(n)                                 # reset of one bit
                    M = tuple(0 if t == z else 1 << t for t in range(n))
                else:
                    M = tuple(rng.randrange(1 << n) for _ in range(n))   # arbitrary linear map
                b = rng.randrange(1 << n) if rng.random() < 0.3 else 0
                wires.append((i, M, b))
            circ.append((rng.choice(["union", "sum"]), wires[0], wires[1]))
        direct = eval_wire_circuit(circ, n)[-1]
        unf, K, nodes = unfold(circ, n)
        cnt += 1
        bad += (direct != unf) or nodes > 5 * K
    report("unfolding of wire maps: same set, at most 5K nodes", bad == 0, f"({cnt} circuits)")


# ----------------------------------------------------------------- (6) parity filters
def test_fibres(rng):
    n, R = 4, 2
    bad = cnt = 0
    for _ in range(300):
        rows = [rng.randrange(1, 1 << n) for _ in range(R)]
        syn = lambda x: tuple(bin(x & r).count("1") & 1 for r in rows)
        keys = list(itertools.product((0, 1), repeat=R))
        split = lambda S: {u: {x for x in S if syn(x) == u} for u in keys}
        A = {x for x in range(1 << n) if rng.random() < 0.3}
        B = {x for x in range(1 << n) if rng.random() < 0.3}
        a, b = split(A), split(B)
        s = split(xsum(A, B))
        for u in keys:
            acc = set()
            for v in keys:
                w = tuple(p ^ q for p, q in zip(u, v))
                acc |= xsum(a[v], b[w])
            bad += acc != s[u]
            bad += (a[u] | b[u]) != split(A | B)[u]
            cnt += 1
    report("fibres of a sum = unions of sums of fibres; fibres of a union", bad == 0,
           f"({cnt} fibre checks)")
    # with unrestricted hyperplane filters every CNF has a linear-size circuit
    bad = 0
    for _ in range(200):
        n = rng.randrange(1, 7)
        clauses = [[(rng.randrange(n), rng.random() < 0.5) for _ in range(rng.randrange(1, 4))]
                   for _ in range(rng.randrange(0, 7))]
        W = set(range(1 << n))
        for c in clauses:
            W = set().union(*({w for w in W if bool((w >> i) & 1) == pos} for i, pos in c))
        M = {x for x in range(1 << n)
             if all(any(bool((x >> i) & 1) == pos for i, pos in c) for c in clauses)}
        bad += W != M
    report("hyperplane filters: W_j = union of (W_{j-1} n H_literal) gives all CNFs", bad == 0)


def test_dual_rail(rng):
    bad = cnt = 0
    for _ in range(300):
        n = rng.randrange(1, 6)
        clauses = [[(rng.randrange(n), rng.random() < 0.5) for _ in range(rng.randrange(1, 4))]
                   for _ in range(rng.randrange(0, 8))]
        M = {x for x in range(1 << n)
             if all(any(bool((x >> i) & 1) == pos for i, pos in c) for c in clauses)}
        # rails: coordinate 2i says "x_i = 1", coordinate 2i+1 says "x_i = 0"
        neg = [(2 * i, 2 * i + 1) for i in range(n)]
        for c in clauses:
            neg.append(tuple(sorted({2 * i + 1 if pos else 2 * i for i, pos in c})))
        D, _ = reset_circuit(2 * n, neg)
        assert D == models_negative(2 * n, neg)
        top = {w for w in D if bin(w).count("1") == n}
        dec = {sum(((w >> (2 * i)) & 1) << i for i in range(n)) for w in top}
        cnt += 1
        bad += dec != M or len(top) != len(M) or any(bin(w).count("1") > n for w in D)
    report("dual rail: weight-n slice of the reset-circuit set = models of an arbitrary CNF",
           bad == 0, f"({cnt} random CNFs with mixed signs)")


def test_parity_branching(rng):
    """Identity behind the remark on strongly read-once linear branching programs:
    if A is invariant under translation by a subspace W, q is a linear form not vanishing
    on W, Y is a complement of W inside ker q and lam is the projection onto Y along W,
    then  A n {q = b} = lam(A) + (W n {q = b})  for b = 0, 1."""
    n = 5
    par = lambda m, x: bin(m & x).count("1") & 1
    bad = cnt = 0
    for _ in range(400):
        # random subspace W (nonzero), random form q not vanishing on W
        W = {0}
        for _ in range(rng.randrange(1, 4)):
            w = rng.randrange(1, 1 << n)
            W |= {x ^ w for x in W}
        qs = [m for m in range(1, 1 << n) if any(par(m, w) for w in W)]
        q = rng.choice(qs)
        kerq = [x for x in range(1 << n) if not par(q, x)]
        # complement Y of W inside ker q: greedily add vectors of ker q keeping Y n W = {0}
        Y = {0}
        for x in rng.sample(kerq, len(kerq)):
            Y2 = Y | {y ^ x for y in Y}
            if len(Y2) > len(Y) and all((y not in W) or y == 0 for y in Y2):
                Y = Y2
        assert len(Y) * len(W) == 1 << n
        lam = {}
        for y in Y:
            for w in W:
                lam[y ^ w] = y
        # random W-invariant set A
        A = set()
        for y in Y:
            if rng.random() < 0.5:
                A |= {y ^ w for w in W}
        for b in (0, 1):
            lhs = {x for x in A if par(q, x) == b}
            rhs = xsum({lam[x] for x in A}, {w for w in W if par(q, w) == b})
            cnt += 1
            bad += lhs != rhs
    report("parity branching: A n {q=b} = lam(A) + (W n {q=b})", bad == 0, f"({cnt} checks)")


if __name__ == "__main__":
    rng = random.Random(2026)
    test_reset(rng)
    test_mixed_signs()
    test_masks()
    test_unfold(rng)
    test_fibres(rng)
    test_dual_rail(rng)
    test_parity_branching(rng)
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)
