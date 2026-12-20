"""Random/greedy search: chains whose choice differences have rank <= 1 (any width, any free maps).
Theorem 2 predicts that a Sidon output has at most D+1 words. We record the largest Sidon output found
for each D, and also for rank <= 2 (bound 3D+1)."""
import random
from lib_rank import *
rng = random.Random(7)
for r in (1, 2):
    best = {}
    for trial in range(20000):
        w = rng.randint(3, 8); N = rng.randint(4, 8); D = rng.randint(1, 6)
        steps = []
        for j in range(D):
            A = rand_mat(w, rng) if rng.random() < 0.7 else [1 << i for i in range(w)]
            B = add(A, rank_r_mat(w, r, rng))
            steps.append((A, B))
        v0 = rng.getrandbits(w); lam = [rng.getrandbits(N) for _ in range(w)]
        T = set(run_chain(v0, steps, lam).values())
        if is_sidon(T):
            assert len(T) - 1 <= diff_rank_bound(steps) <= D * (2 ** r - 1)
            best[D] = max(best.get(D, 0), len(T))
    print(f"rank<={r}: largest Sidon |T| found per D:", dict(sorted(best.items())),
          f" bound D*(2^r-1)+1 =", {D: D * (2 ** r - 1) + 1 for D in sorted(best)})
