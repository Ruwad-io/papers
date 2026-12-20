"""Size of the unique-extension and counting encodings for n = 10^6 (clauses are
generated and counted, not solved)."""
from or_encodings import or_lits, Pool, H_or
class Counter(list):
    def __init__(self): self.c = 0; self.maxlen = 0
    def append(self, cl): self.c += 1; self.maxlen = max(self.maxlen, len(cl))
    def __iadd__(self, L):
        for cl in L: self.append(cl)
        return self
for n in (10**4, 10**6):
    for mode in ("unique", "count"):
        pool = Pool(n + 1); out = Counter()
        or_lits(list(range(1, n + 1)), pool, out, mode)
        print(f"n={n} mode={mode}: aux={pool.next-1-n} (H_or={H_or(n)}), clauses={out.c}, max length={out.maxlen}", flush=True)
