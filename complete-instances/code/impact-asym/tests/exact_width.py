"""Exact resolution width w(F) of unsatisfiable LINE-3-SAT instances at small sizes (numerical/exact
computation; exact = width-bounded saturation, tests/widthsat.c).  Usage: python3 exact_width.py p k trials seed [wmax]"""
import sys, subprocess, random, time
from pysat.solvers import Solver
from lines import points_and_lines, random_signs, to_widthsat_input

def is_sat(cls):
    with Solver(name='cadical153', bootstrap_with=cls) as s:
        return s.solve()

def exact_width(cls, n, wmax=10, timeout=600):
    for w in range(3, wmax+1):
        t = time.time()
        r = subprocess.run(['./widthsat'], input=to_widthsat_input(cls, n, w), capture_output=True, text=True, timeout=timeout)
        out = r.stdout.split()
        if out[0] == 'REFUTABLE': return w, int(out[1]), time.time()-t
    return None, None, None

if __name__ == '__main__':
    p, k, trials, seed = map(int, sys.argv[1:5])
    wmax = int(sys.argv[5]) if len(sys.argv) > 5 else 10
    rng = random.Random(seed)
    n, L = points_and_lines(p, k)
    print(f"p={p} k={k} points={n} lines={len(L)}", flush=True)
    found = 0; tries = 0; ws = []
    while found < trials and tries < 1000*trials:
        tries += 1
        cls = random_signs(L, rng)
        if is_sat(cls): continue
        found += 1
        w, kept, dt = exact_width(cls, n, wmax)
        ws.append(w)
        print(f"  unsat instance #{found} (after {tries} signings): w(F) = {w}  [clauses kept {kept}, {dt:.1f}s]", flush=True)
    print(f"summary p={p} k={k}: unsat fraction {found}/{tries}; widths {ws}")
