"""t4: caps in Moore powers of small Steiner triple systems (numerical; lower bounds on c(H)=Theta_M(H)).
cap = set containing no line.  Supermultiplicative (product of caps is a cap in H^[a+b]), and
2 im(H^[n]) <= r(H^[n]) <= im(H^[n+1]), so Theta_M(H) = lim r(H^[n])^{1/n} (note.tex, Lemma 6.2).
r is computed by SAT with a cardinality constraint (pysat), with a conflict budget per call:
'>= k' means a cap of size k was found; 'exact' means size k+1 was refuted within the budget."""
import itertools, math, time
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from common import moore_power, trivial_sts, fano, is_linear, pairs_covered

def max_cap(N, lines, lo, hi, budget=2_000_000):
    best, exact = None, False
    for k in range(lo, hi+1):
        cnf = [[-(a+1), -(b+1), -(c+1)] for a, b, c in lines]
        card = CardEnc.atleast(lits=list(range(1, N+1)), bound=k, top_id=N, encoding=EncType.seqcounter)
        with Glucose4(bootstrap_with=cnf + card.clauses) as s:
            s.conf_budget(budget)
            r = s.solve_limited()
            if r is True:
                m = s.get_model()
                X = [i for i in range(N) if m[i] > 0]
                assert all(not all(x in set(X) for x in l) for l in lines)
                best = k
                continue
            exact = (r is False)
            break
    return best, exact

for n in (1, 2, 3, 4):
    pts, L = moore_power(trivial_sts(), 3, n)
    r, exact = max_cap(len(pts), L, 1, 25)
    print(f"AG({n},3): r {'=' if exact else '>='} {r}   (known: 2, 4, 9, 20)")
pts, L = moore_power(fano(), 7, 1)
r1, e1 = max_cap(7, L, 1, 7); print(f"Fano: r {'=' if e1 else '>='} {r1}")
pts, L = moore_power(fano(), 7, 2)
assert is_linear(L) and pairs_covered(L, 49)
r2, e2 = max_cap(49, L, 16, 40)
print(f"Fano^[2] (49 points, {len(L)} lines): r {'=' if e2 else '>='} {r2};"
      f"  c(Fano) >= {r2}^(1/2) = {math.sqrt(r2):.4f}; exponent log_7 c(Fano) >= {math.log(r2)/(2*math.log(7)):.4f}"
      f"  (from r(Fano)=4 alone: {math.log(4)/math.log(7):.4f})")
