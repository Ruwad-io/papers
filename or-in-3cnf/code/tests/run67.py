import sys
from wmax_cpsat import solve, is_MU
h=int(sys.argv[1]); tl=float(sys.argv[2])
for ft in (True, False):
    st, val, bd, M = solve(h, tl, ft)
    assert is_MU(h, M)
    print(f"h={h} {'no hidden triples' if ft else 'all clauses'}: W>={val} bound={bd} status={st} |M|={len(M)}", flush=True)
    if not ft: print(sorted(M,key=len))
