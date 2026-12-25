"""Test of Lemma 1 (removal lemma) and Theorem 2 (difference-rank bound) on random chains."""
import random
from lib_rank import *
rng = random.Random(1)
n_ok = n_sidon = 0
for trial in range(3000):
    w = rng.randint(2, 7); N = rng.randint(2, 7); D = rng.randint(1, 7)
    steps = []
    for j in range(D):
        A = rand_mat(w, rng)
        r = rng.randint(0, 3)
        B = add(A, rank_r_mat(w, r, rng))
        if rng.random() < 0.5: A, B = B, A
        steps.append((A, B))
    v0 = rng.getrandbits(w); lam = [rng.getrandbits(N) for _ in range(w)]
    ok, T, used = removal_graph_check(v0, steps, lam)
    assert ok, "lemma violated"
    # connectivity of removal graph
    adj = {t: set() for t in T}
    for a, b in used: adj[a].add(b); adj[b].add(a)
    start = next(iter(T)); seen = {start}; st = [start]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    assert seen == T
    n_ok += 1
    if len(T) > 1 and is_sidon(T):
        n_sidon += 1
        assert diff_rank_bound(steps) >= len(T) - 1, "Theorem 2 violated"
print(f"lemma + connectivity OK on {n_ok} random chains; Sidon outputs checked against Thm 2: {n_sidon}")
