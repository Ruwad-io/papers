"""NUMERICAL EXPERIMENT.  Satisfiability threshold of random SUB-FAMILIES of lines (each instance: m lines chosen
uniformly among all lines of F_p^k, random signs; this is a linear 3-CNF, NOT an instance of LINE-3-SAT, which
uses all lines) versus random 3-CNF with the same n and m.  Records SAT fraction and median conflicts (Glucose4)."""
import random, json, statistics as st, sys
from pysat.solvers import Solver
from lines import points_and_lines, random_3cnf

def solve(cls):
    with Solver(name='glucose4', bootstrap_with=cls) as s:
        r = s.solve(); return r, s.accum_stats()['conflicts']

out = open('threshold_results.jsonl', 'w')
for p, k in [(2, 7), (3, 5), (2, 8)]:
    n, L = points_and_lines(p, k)
    for alpha in [3.6, 3.9, 4.1, 4.27, 4.4, 4.6, 5.0]:
        m = int(round(alpha*n))
        rng = random.Random(int(alpha*1000) + 17*k + p)
        res = {}
        for fam in ('lines', 'random3cnf'):
            sats = []; confs = []
            for t in range(60):
                if fam == 'lines':
                    cls = [[v if rng.random() < .5 else -v for v in l] for l in rng.sample(L, m)]
                else:
                    cls = random_3cnf(n, m, rng)
                r, c = solve(cls); sats.append(r); confs.append(c)
            res[fam] = (sum(sats)/len(sats), st.median(confs), max(confs))
        rec = dict(p=p, k=k, n=n, alpha=alpha, m=m, lines_satfrac=res['lines'][0], lines_conf_med=res['lines'][1],
                   lines_conf_max=res['lines'][2], r3_satfrac=res['random3cnf'][0], r3_conf_med=res['random3cnf'][1],
                   r3_conf_max=res['random3cnf'][2])
        out.write(json.dumps(rec)+'\n'); out.flush()
        print(f"p={p} k={k} n={n} alpha={alpha}: SAT frac lines {res['lines'][0]:.2f} vs 3-CNF {res['random3cnf'][0]:.2f}; "
              f"median conflicts {res['lines'][1]} vs {res['random3cnf'][1]}; max {res['lines'][2]} vs {res['random3cnf'][2]}", flush=True)
