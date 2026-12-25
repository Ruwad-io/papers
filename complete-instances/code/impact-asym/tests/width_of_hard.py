"""Exact resolution width (widthsat.c saturation) of the instances found by hard_search.py.  Usage: python3 width_of_hard.py FILE.json"""
import sys, json
from exact_width import exact_width
d = json.load(open(sys.argv[1]))
w, kept, dt = exact_width(d['clauses'], d['n'], wmax=7, timeout=3000)
print(f"{sys.argv[1]}: p={d['p']} k={d['k']} n={d['n']} CDCL conflicts={d['best_conflicts']} exact width w(F)={w} [{kept} clauses kept, last step {dt:.0f}s]", flush=True)
