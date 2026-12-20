"""Lemma 5.1 (five occurrences).

(1) The seven-anchor gadget: clauses  ~a_i | a_{i+1} | a_{i+2}  (i mod 7) and the negative
    clauses on 024, 135, 146, 235 have the all-zero word as unique solution (128 words).
(2) Occurrence counts inside a block, with one external use of a0 (implication block) or with
    one external use of a0 and a6 (padding block): at most 5.
(3) Two copies u, v tied by u=>v and v=>u, each implication written ~x|y|a0 with its own block:
    exactly the 2 solutions u=v (brute force over 2^16 words).
(4) Every integer >= 42 is a sum of 7s and 8s (padding).
(5) The full transformation on the Reed-Solomon template of test_rs_template (d=3, h=2):
    every variable occurs at most 5 times, all clauses strict, and the models (by propagation
    of the copies) correspond to those of the original template on random deletion patterns.
"""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(__file__))

CYC = [(i, (i + 1) % 7, (i + 2) % 7) for i in range(7)]
NEG = [(0, 2, 4), (1, 3, 5), (1, 4, 6), (2, 3, 5)]

def gadget_ok(w):
    for i, j, k in CYC:
        if w[i] == 1 and w[j] == 0 and w[k] == 0:
            return False
    for t in NEG:
        if all(w[x] == 1 for x in t):
            return False
    return True

def main():
    sols = [w for w in itertools.product([0, 1], repeat=7) if gadget_ok(w)]
    assert sols == [(0,) * 7], sols
    print("(1) seven-anchor gadget: unique solution 0000000: OK")
    occ = [0] * 7
    for c in CYC + NEG:
        for x in c:
            occ[x] += 1
    impl = list(occ); impl[0] += 1
    pad = list(occ); pad[0] += 1; pad[6] += 1
    assert max(impl) <= 5 and max(pad) <= 5
    print("(2) occurrences inside block:", occ, "implication block:", impl, "padding block:", pad, ": OK")
    # (3) u,v + two blocks
    cnt = []
    for w in itertools.product([0, 1], repeat=16):
        u, v = w[0], w[1]
        A, B = w[2:9], w[9:16]
        if not (gadget_ok(A) and gadget_ok(B)):
            continue
        if u == 1 and v == 0 and A[0] == 0:
            continue
        if v == 1 and u == 0 and B[0] == 0:
            continue
        cnt.append((u, v))
    assert sorted(cnt) == [(0, 0), (1, 1)], cnt
    print("(3) u<=>v with two blocks: solutions", sorted(cnt), ": OK")
    rep = {0}
    for n in range(1, 200):
        if (n - 7 in rep) or (n - 8 in rep):
            rep.add(n)
    assert all(n in rep for n in range(42, 200)) and 41 not in rep
    print("(4) every n >= 42 is a sum of 7s and 8s, 41 is not: OK")
    # (5) transformation on a real template
    from test_rs_template import build_template, horner
    from lib import count_models
    random.seed(3)
    d, h = 3, 2
    T, _ = build_template(d, h)
    allcl = [("f", c) for c in set(T.fixed)] + [("o", k) for k in T.optional]
    clause_of = lambda tag: tag[1] if tag[0] == "f" else T.optional[tag[1]]
    # copy every occurrence
    newcl = []
    copies = {v: [] for v in range(T.nv)}
    nid = [0]
    def fresh():
        nid[0] += 1
        return nid[0] - 1
    origin = {}
    for idx, tag in enumerate(allcl):
        lits = []
        for v, s in clause_of(tag):
            c = fresh(); copies[v].append(c); origin[c] = v
            lits.append((c, s))
        newcl.append((tag, tuple(lits)))
    blocks = []
    impl = []
    for v, cs in copies.items():
        if len(cs) >= 2:
            for i in range(len(cs)):
                a = [fresh() for _ in range(7)]
                blocks.append(a)
                x, y = cs[i], cs[(i + 1) % len(cs)]
                impl.append(((x, False), (y, True), (a[0], True)))
    fixedcl = [c for (tag, c) in newcl if tag[0] == "f"] + impl
    for a in blocks:
        for i, j, k in CYC:
            fixedcl.append(((a[i], False), (a[j], True), (a[k], True)))
        for t in NEG:
            fixedcl.append(tuple((a[x], False) for x in t))
    optcl = {tag[1]: c for (tag, c) in newcl if tag[0] == "o"}
    N = nid[0]
    occ = [0] * N
    for c in fixedcl + list(optcl.values()):
        assert len({v for v, _ in c}) == 3
        for v, _ in c:
            occ[v] += 1
    assert max(occ) <= 5
    # models: every model has all copies equal (cycles) and anchors 0, hence it is the image of
    # an original assignment; we check the forward direction on random patterns.
    keys = list(T.optional)
    for _ in range(10):
        X = {k for k in keys if random.random() < 0.85}
        mods = count_models(T, X)
        for fv in mods:
            val = T.propagate(fv)
            nval = [0] * N
            for c, v in origin.items():
                nval[c] = val[v]
            ok = all(any((nval[v] == 1) == s for v, s in c) for c in fixedcl) and \
                 all(any((nval[v] == 1) == s for v, s in c) for k, c in optcl.items() if k not in X)
            assert ok
    print("(5) transformed RS template (d=3,h=2): %d variables, max occurrence %d, %d clauses, models map to models: OK"
          % (N, max(occ), len(fixedcl) + len(optcl)))
    print("ALL OK")

if __name__ == "__main__":
    main()
