"""Search that found the witness (72, 7, 0) of the one system test_onehead.py could not confirm
(seed 3: rows [r_1, r_2, r_3, r_0] below, scores [0, 2, 2, 2]); box 0..199 per letter."""
import itertools, math
R = [[3, -4, -1, -1], [4, 0, -3, 2], [-1, 2, -2, -4]]; s = [0, 2, 2, 2]; w = [math.exp(x) for x in s]
for n in sorted(itertools.product(range(200), repeat=3), key=sum):
    if all(sum(r[i] * w[i] * n[i] for i in range(3)) + r[3] * w[3] > 1e-9 for r in R):
        print("smallest-sum witness", n); break
