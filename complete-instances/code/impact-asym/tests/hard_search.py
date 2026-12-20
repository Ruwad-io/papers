"""NUMERICAL EXPERIMENT.  Hill climbing over sign patterns of LINE-3-SAT_p on F_p^k to find
UNSATISFIABLE instances that are hard for CDCL (objective: conflicts of Glucose4 + MiniSat22).
Move: replace the sign pattern of one random line.  Accept if UNSAT and objective >= current.
Usage: python3 hard_search.py p k evals seed OUT.json"""
import sys, json, random, time
from pysat.solvers import Solver
from lines import points_and_lines, random_signs

def score(cls):
    tot = 0; res = None
    for name in ('glucose4', 'minisat22'):
        with Solver(name=name, bootstrap_with=cls) as s:
            res = s.solve(); tot += s.accum_stats()['conflicts']
    return res, tot

def main():
    p, k, evals, seed = map(int, sys.argv[1:5]); out = sys.argv[5]
    rng = random.Random(seed)
    n, L = points_and_lines(p, k)
    # start: an unsat random signing (if random signings are mostly SAT, bias towards a few all-positive/negative)
    t0 = time.time()
    while True:
        cls = random_signs(L, rng)
        r, sc = score(cls)
        if r is False: break
        # push towards unsat by greedy: flip a clause falsified by... simple restart
    best = sc; hist = [(0, sc)]
    for e in range(1, evals+1):
        i = rng.randrange(len(L))
        old = cls[i]
        cls[i] = [v if rng.random() < 0.5 else -v for v in L[i]]
        r, sc = score(cls)
        if r is False and sc >= best:
            if sc > best: hist.append((e, sc))
            best = sc
        else:
            cls[i] = old
    json.dump(dict(p=p, k=k, n=n, m=len(L), evals=evals, seed=seed, best_conflicts=best, history=hist,
                   time=time.time()-t0, clauses=cls), open(out, 'w'))
    print(f"p={p} k={k} n={n}: best conflicts {best} after {evals} evals ({time.time()-t0:.0f}s); improvements {hist[-5:]}", flush=True)

if __name__ == '__main__':
    main()
