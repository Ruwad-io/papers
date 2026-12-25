"""Consistency checks (exact): (1) the Lyapunov norms of lyap.py coincide with K's
focal_norms.json wherever both exist; (2) the T_i(v_n) polynomials used in exact.py
(jets.lyap_polys, written separately) have the same norms as lyap.py's."""
import json, pickle, sys
from fractions import Fraction as Fr
import flint
from jets import lyap_polys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
K = json.load(open("kref/focal_norms.json"))
L = {f: pickle.load(open(f"lyap_{f}_{N}.pkl", "rb")) for f in ("full", "c0", "res")}
fam = {1: "full", 2: "c0", 3: "res"}
ok = True; cnt = 0
for key, val in K.items():
    n, i = key.split(",")
    n = int(n)
    if i == "v":
        mine = L["full"]["v"].get(n)
    else:
        mine = L[fam[int(i)]]["T"].get(n)
    if mine is None:
        continue
    cnt += 1
    if mine != Fr(val):
        ok = False; print("MISMATCH", key, mine, val)
print(f"(1) {cnt} norms compared with K/tests/focal_norms.json:", "identical" if ok else "MISMATCH")
W = {"a": Fr(2), "b": Fr(1), "c": Fr(1), "d": Fr(1, 2), "e": Fr(1, 2)}
def norm5(dd):
    s = Fr(0)
    for ex, co in dd.items():
        w = Fr(1)
        for nm, e in zip("abcde", ex):
            w *= W[nm] ** e
        s += abs(Fr(int(co.p), int(co.q))) * w
    return s
ok2 = True
for i, f in fam.items():
    T = lyap_polys(f, 2 * i + 12)
    for n, dd in T.items():
        if norm5(dd) != L[f]["T"].get(n, Fr(0)):
            ok2 = False; print("MISMATCH jets", i, n)
print("(2) jets.lyap_polys vs lyap.py norms:", "identical" if ok2 else "MISMATCH")
print("ALL CHECKS PASSED" if ok and ok2 else "SOME CHECK FAILED")
