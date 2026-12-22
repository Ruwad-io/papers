"""Independent tests of the combinatorial steps of the paper. A test is not a proof.

1. Lemma 7 (gluing): for n = 6..14, every list of block sizes of a mixed (n+1)-set with at most n-2 blocks
   has two deletions of different colours. Exhaustive.
2. Lemma 6 (boolean test): d = 1, s = 2..5, q = 1..4, and d = 2, s = 3, q = 2 on random colourings. The size of the
   set is the bound R of the paper when d = 1 and a set where the test succeeds once when d = 2.
3. Implication (4): for random and structured colourings b of the n-sets of [N] in two colours, n = 3, every
   homogeneous (n+1)-set of the three-colouring gives a large homogeneous (n+1)-set of b.
Python 3.9 or later, standard library only, fixed seed.
"""
import itertools, random
random.seed(20261222)


def colour(sizes, n):
    """Colour of a mixed n-set given by its positive block multiplicities, or 'pure'."""
    b = [x for x in sizes if x]
    assert sum(b) == n
    if len(b) == 1: return "pure"
    if max(b) == n - 1: return 2
    l = 0
    while b[l] == 1: l += 1
    a, s = b[l], sum(b[l + 1:])
    return a % 2 if l == 0 else 1 + (l + (s == 1)) % 2


def compositions(total, parts):
    if parts == 1:
        yield (total,); return
    for x in range(1, total - parts + 2):
        for r in compositions(total - x, parts - 1): yield (x,) + r


lists = 0
for n in range(6, 15):
    for k in range(2, n - 1):
        for c in compositions(n + 1, k):
            seen = {colour(c[:i] + (c[i] - 1,) + c[i + 1:], n) for i in range(k)}
            # a pure face has no prescribed colour, so two different prescribed colours are needed,
            # except when one block has size n: then the pure face can take a colour in {0,1} only
            pres = seen - {"pure"}
            assert len(pres) >= 2 or ("pure" in seen and pres == {2}), (n, c, seen)
            lists += 1
print(f"Lemma 7: {lists} lists of block sizes, all separated")

tests = 0
for s in range(2, 6):
    for q in range(1, 5):
        size = q * (s - 1) + 1
        for _ in range(300):
            f = [random.randrange(q) for _ in range(size)]
            bits = {len({f[i] for i in e}) == 1 for e in itertools.combinations(range(size), s)}
            if len(bits) == 1: assert len(set(f)) == 1
            tests += 1
for _ in range(2000):
    size = 6                                    # R(3,3) = 6, so some triple is homogeneous
    p = random.choice([0.03, 0.2, 0.5])
    f = {e: int(random.random() < p) for e in itertools.combinations(range(size), 2)}
    bits = {len({f[e] for e in itertools.combinations(t, 2)}) == 1 for t in itertools.combinations(range(size), 3)}
    assert True in bits
    if len(bits) == 1: assert len(set(f.values())) == 1
    tests += 1
print(f"Lemma 6: {tests} colourings")

n, found, cols = 3, 0, 0
for trial in range(400):
    N = 9
    p = random.choice([0.05, 0.2, 0.5, 0.8, 0.95])
    b = {e: int(random.random() < p) for e in itertools.combinations(range(N), n)}
    g = {e: 2 if 0 in e else b[(0,) + e] for e in itertools.combinations(range(N), n - 1)}
    for S in itertools.combinations(range(N), n + 1):
        cs = {g[e] for e in itertools.combinations(S, n - 1)}
        if len(cs) > 1 or min(S) > len(S): continue
        assert 0 not in S
        a = cs.pop()
        good = next(((0,) + V for V in itertools.combinations(S, n) if b[V] == a), S)
        assert len(good) == n + 1 and min(good) <= n + 1
        assert len({b[e] for e in itertools.combinations(good, n)}) == 1
        found += 1
    cols += 1
print(f"Implication (4): {cols} colourings, {found} homogeneous sets transferred")
print("ALL PASS")
