"""Minimum number of auxiliary variables aux_3(f) for small n (exact, by SAT).
Prints one line per (f, n)."""
import sys, time
from synth_projection import synth, FUNCS
jobs = [("par", n) for n in range(4, 8)] + [("th2", n) for n in range(4, 8)] + [("th3", n) for n in range(5, 8)]
if len(sys.argv) > 2: jobs = [(sys.argv[1], int(sys.argv[2]))]
for name, n in jobs:
    h = 0; t0 = time.time()
    while True:
        ok, res = synth(FUNCS[name], n, h)
        if ok: break
        h += 1
    print(f"aux_3({name}_{n}) = {h}   (found with {len(res)} clauses; {time.time()-t0:.0f}s)", flush=True)
