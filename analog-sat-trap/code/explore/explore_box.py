#!/usr/bin/env python3
"""NUMERICS ONLY. Fraction never-read (to X=100) for s(0) uniform in a box c +- w (a=1)."""
import sys, numpy as np
from explore_scan import run
rng = np.random.default_rng(5)
c = np.array([float(v) for v in sys.argv[1].split(',')]); w = float(sys.argv[2]); n=int(sys.argv[3])
bad=[]
for k in range(n):
    s0 = c + rng.uniform(-w,w,4)
    read,_ = run(s0, X=60.0)
    if read: bad.append(np.round(s0,3))
print(f"box c={c} w={w}: never-read {1-len(bad)/n:.3f}  examples read: {bad[:5]}")
