#!/usr/bin/env python3
"""Fact (C8): is every band of (C4) in one of the families?

USAGE.  families.py families.txt list.txt       OUTPUT. "bands outside all families: 0"
"""

import sys

F = [tuple(map(float, l.split()[2:6])) for l in open(sys.argv[1]) if l.startswith("F ")]
n = k = 0
for l in open(sys.argv[2]):
    xh, xl, yh, yl = map(float, l.split()[:4])
    x, y = xh + xl, yh + yl
    n += 1
    k += not any(a - 1e-15 <= x <= b + 1e-15 and c - 1e-15 <= y <= d + 1e-15 for a, b, c, d in F)
print(n, "bands,", len(F), "families, bands outside all families:", k)
