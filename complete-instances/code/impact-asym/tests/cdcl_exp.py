"""NUMERICAL EXPERIMENT (not a theorem).  CDCL (Glucose 4 via PySAT) on LINE-3-SAT_p instances and on
random 3-CNF with the same numbers of variables and clauses.  Records: SAT/UNSAT, time, conflicts,
decisions, propagations, and widths of learned clauses (from the DRUP proof, UNSAT runs only).
Usage: python3 cdcl_exp.py OUTFILE  (appends JSON lines)."""
import sys, json, time, random, threading, statistics
from pysat.solvers import Solver
from lines import points_and_lines, random_signs, planted, random_3cnf

TLIM = 120.0

def run(cls, want_proof=True):
    s = Solver(name='glucose4', bootstrap_with=cls, with_proof=want_proof)
    timer = threading.Timer(TLIM, lambda: s.interrupt()); timer.start()
    t = time.time(); r = s.solve_limited(expect_interrupt=True); dt = time.time() - t
    timer.cancel()
    st = s.accum_stats()
    out = dict(result=r, time=dt, **st)
    if want_proof and r is False:
        pr = s.get_proof()
        ws = [len(l.split()) - 1 for l in pr if not l.startswith('d')]
        ws = [w for w in ws if w >= 0]
        if ws:
            out['learned'] = len(ws); out['lw_max'] = max(ws); out['lw_mean'] = statistics.mean(ws)
            out['lw_median'] = statistics.median(ws)
    s.delete()
    return out

def main(outfile):
    plan = [(2, k, 10) for k in range(4, 12)] + [(2, 12, 3)] + [(3, k, 10) for k in range(2, 7)] + [(3, 7, 3)]
    with open(outfile, 'a') as f:
        for p, k, R in plan:
            n, L = points_and_lines(p, k)
            for seed in range(R):
                rng = random.Random(1000*p + 100*k + seed)
                fams = {'random_signs': random_signs(L, rng),
                        'planted_sat': planted(L, n, rng)[0],
                        'random_3cnf_same_nm': random_3cnf(n, len(L), rng)}
                for fam, cls in fams.items():
                    res = run(cls, want_proof=(n <= 2047))
                    rec = dict(p=p, k=k, n=n, m=len(L), seed=seed, family=fam, **res)
                    f.write(json.dumps(rec) + '\n'); f.flush()
                    print(json.dumps(rec), flush=True)

if __name__ == '__main__':
    main(sys.argv[1])
