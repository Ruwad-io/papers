"""Summary of the CDCL experiment (NUMERICAL).  Fits log(median conflicts) against log(n) for UNSAT random-sign
instances, per p."""
import json, collections, statistics as st, math
recs = [json.loads(l) for l in open('cdcl_results.jsonl')]
g = collections.defaultdict(list)
for r in recs: g[(r['p'], r['k'], r['family'])].append(r)
print(f"{'p':>2} {'k':>3} {'n':>5} {'m':>7} {'family':>20} {'runs':>4} {'sat':>3} {'unsat':>5} {'conf_med':>8} {'conf_max':>8} {'time_max':>8} {'lw_max':>6} {'lw_mean':>7}")
for key in sorted(g):
    rs = g[key]
    sat = sum(r['result'] is True for r in rs); uns = sum(r['result'] is False for r in rs)
    lw = [r['lw_max'] for r in rs if 'lw_max' in r]; lm = [r['lw_mean'] for r in rs if 'lw_mean' in r]
    print(f"{key[0]:>2} {key[1]:>3} {rs[0]['n']:>5} {rs[0]['m']:>7} {key[2]:>20} {len(rs):>4} {sat:>3} {uns:>5} "
          f"{st.median(r['conflicts'] for r in rs):>8} {max(r['conflicts'] for r in rs):>8} {max(r['time'] for r in rs):>8.3f} "
          f"{(max(lw) if lw else '-'):>6} {(round(st.mean(lm),2) if lm else '-'):>7}")
print()
for p in (2, 3):
    for fam in ('random_signs', 'random_3cnf_same_nm', 'planted_sat'):
        pts = [(math.log(g[(p,k,fam)][0]['n']), math.log(max(1, st.median(r['conflicts'] for r in g[(p,k,fam)]))))
               for k in range(1, 20) if (p,k,fam) in g and all(r['result'] is not None for r in g[(p,k,fam)])
               and g[(p,k,fam)][0]['n'] >= 60]
        if len(pts) >= 3:
            xs, ys = zip(*pts); mx, my = st.mean(xs), st.mean(ys)
            slope = sum((x-mx)*(y-my) for x, y in pts)/sum((x-mx)**2 for x in xs)
            print(f"p={p} {fam:>20}: fitted exponent of median conflicts in n (n>=60, {len(pts)} sizes): {slope:+.3f}")
