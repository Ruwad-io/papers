# sensitivity controls for test_wm_chain_normal_form (Theorem 11.5(b)): (1) drop the last round; (2) forget copy nodes
import random
from lib_wm import *
import test_wm_chain_normal_form as T  # runs the main test once (prints)
rng = random.Random(7)
fail_drop = 0; fan3 = 0; tot = 0
for trial in range(1500):
    n = rng.randrange(1, 5); s = rng.randrange(2, 12); N = rng.randrange(1, 5)
    circ = random_wm(n, s, rng, ops=('union', 'union', 'un'), leaf_dim_max=2)
    lam = ([rng.getrandbits(N) for _ in range(n)], 0)
    S = evaluate_wm(circ); Tt = frozenset(apply_aff(lam, x) for x in S[-1])
    res = T.to_chain(circ, n, lam)
    if res is None: continue
    v0, steps, omap, w, st, off = res
    tot += 1
    if st['sp'] > len([1 for v in range(s) if S[v]]): fan3 += 1
    if len(steps) > 0:
        Z = run_chain(v0, steps[:-1])
        if frozenset(apply_aff(omap, z) for z in Z) != Tt: fail_drop += 1
print(f"controls: {tot} circuits, {fan3} needed copy nodes (fan-out>2); dropping the last step "
      f"changes the output in {fail_drop} cases (harness is sensitive)")
import sys as _sys
print('PASS' if fail_drop > 0 else 'FAIL (harness not sensitive)')
_sys.exit(0 if fail_drop > 0 else 1)
