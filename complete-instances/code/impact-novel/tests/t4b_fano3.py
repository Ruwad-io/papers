"""t4b: is there a cap of size 65 > 4^3 in Fano^[3] (343 points)?  (numerical; SAT with budget).
A positive answer would show c(Fano) > 4.  Symmetry-free plain search."""
import math, time
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from common import moore_power, fano
pts, L = moore_power(fano(), 7, 3)
N = len(pts)
for k in (64, 65):
    cnf = [[-(a+1), -(b+1), -(c+1)] for a, b, c in L]
    card = CardEnc.atleast(lits=list(range(1, N+1)), bound=k, top_id=N, encoding=EncType.seqcounter)
    t = time.time()
    with Glucose4(bootstrap_with=cnf + card.clauses) as s:
        s.conf_budget(20_000_000)
        r = s.solve_limited()
        if r:
            m = s.get_model(); X = [i for i in range(N) if m[i] > 0]
            assert len(X) >= k and all(not (a in X and b in X and c in X) for a, b, c in L)
    print(f"Fano^[3]: cap of size >= {k}: {r}  ({time.time()-t:.0f}s)", flush=True)
