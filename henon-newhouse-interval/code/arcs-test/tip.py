"""Tip T and half-length of S+, 60 digits, computed by the first two parts of ../c12/c12.py.

USAGE.  tip.py table.bin
"""

import sys, os

f = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "c12", "c12.py")
s = open(f).read()
g = {"__file__": f, "__name__": "c12"}
tab = sys.argv[1]
sys.argv = [f, tab]
exec(s[: s.index("# === 3.")], g)
z = lambda q: q.str(60, radius=False)
print("T", z(g["T"][0]), z(g["T"][1]), "RS", z(g["RS"]))
