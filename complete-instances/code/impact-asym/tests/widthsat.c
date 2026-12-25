/* Copied unchanged from ../referee-merge/widthsat.c (written by the merge referee of paper D). */
/* Width-bounded resolution saturation (decides whether a CNF has a resolution refutation of
   width <= w).  Forward subsumption (all subsets of a new clause are looked up) and tautology
   deletion; both preserve the existence of a width-<=w refutation.
   Input on stdin:  n m w, then m lines "k l1 ... lk" with literals +-(1..n).  n <= 64.
   Output: "REFUTABLE <count>" or "NOT_REFUTABLE <count>" (count = clauses kept). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint64_t p, q; } cl_t;   /* p: positive vars, q: negative vars */
static cl_t *C; static size_t nC = 0, capC = 0;
static size_t *H; static size_t capH = 0;  /* hash table of indices+1 */
static size_t **occ; static size_t *occn, *occcap; /* occ[lit] lists, lit index 0..2n-1 */
static int n, W;

static uint64_t hsh(cl_t c) { uint64_t h = c.p * 0x9E3779B97F4A7C15ULL ^ (c.q + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL; h ^= h >> 29; return h; }
static int lookup(cl_t c) {
  size_t i = hsh(c) & (capH - 1);
  while (H[i]) { cl_t d = C[H[i] - 1]; if (d.p == c.p && d.q == c.q) return 1; i = (i + 1) & (capH - 1); }
  return 0;
}
static void hins(size_t idx) {
  size_t i = hsh(C[idx]) & (capH - 1);
  while (H[i]) i = (i + 1) & (capH - 1);
  H[i] = idx + 1;
}
static void rehash(void) {
  size_t old = capH; size_t *oH = H; (void)oH; (void)old;
  capH *= 2; free(H); H = calloc(capH, sizeof(size_t));
  for (size_t i = 0; i < nC; i++) hins(i);
}
static int subsumed(cl_t c) {
  /* enumerate all subsets of the literal set of c */
  int lits[64]; int k = 0;
  for (int v = 0; v < n; v++) { if (c.p >> v & 1) lits[k++] = v + 1; if (c.q >> v & 1) lits[k++] = -(v + 1); }
  for (uint64_t mask = 0; mask < (1ULL << k); mask++) {
    cl_t s = {0, 0};
    for (int i = 0; i < k; i++) if (mask >> i & 1) { if (lits[i] > 0) s.p |= 1ULL << (lits[i] - 1); else s.q |= 1ULL << (-lits[i] - 1); }
    if (lookup(s)) return 1;
  }
  return 0;
}
static int litidx(int l) { return l > 0 ? 2 * (l - 1) : 2 * (-l - 1) + 1; }
static void add(cl_t c) {
  if (nC == capC) { capC = capC ? 2 * capC : 1024; C = realloc(C, capC * sizeof(cl_t)); }
  C[nC] = c; if (2 * (nC + 1) > capH) rehash(); hins(nC);
  for (int v = 0; v < n; v++) {
    if (c.p >> v & 1) { int li = litidx(v + 1); if (occn[li] == occcap[li]) { occcap[li] = occcap[li] ? 2 * occcap[li] : 64; occ[li] = realloc(occ[li], occcap[li] * sizeof(size_t)); } occ[li][occn[li]++] = nC; }
    if (c.q >> v & 1) { int li = litidx(-(v + 1)); if (occn[li] == occcap[li]) { occcap[li] = occcap[li] ? 2 * occcap[li] : 64; occ[li] = realloc(occ[li], occcap[li] * sizeof(size_t)); } occ[li][occn[li]++] = nC; }
  }
  nC++;
}
int main(void) {
  int m; if (scanf("%d %d %d", &n, &m, &W) != 3) return 2;
  capH = 1 << 16; H = calloc(capH, sizeof(size_t));
  occ = calloc(2 * n, sizeof(size_t *)); occn = calloc(2 * n, sizeof(size_t)); occcap = calloc(2 * n, sizeof(size_t));
  for (int i = 0; i < m; i++) {
    int k; scanf("%d", &k); cl_t c = {0, 0};
    for (int j = 0; j < k; j++) { int l; scanf("%d", &l); if (l > 0) c.p |= 1ULL << (l - 1); else c.q |= 1ULL << (-l - 1); }
    if (c.p & c.q) continue;
    if (c.p == 0 && c.q == 0) { printf("REFUTABLE 0\n"); return 0; }
    if (!subsumed(c)) add(c);
  }
  for (size_t a = 0; a < nC; a++) {
    for (int v = 0; v < n; v++) {
      int sgn;
      for (sgn = 0; sgn < 2; sgn++) {
        cl_t A = C[a];
        if (sgn == 0 && !(A.p >> v & 1)) continue;
        if (sgn == 1 && !(A.q >> v & 1)) continue;
        int li = sgn == 0 ? litidx(-(v + 1)) : litidx(v + 1);
        for (size_t t = 0; t < occn[li]; t++) {
          cl_t B = C[occ[li][t]]; A = C[a];
          uint64_t bit = 1ULL << v;
          cl_t R = { (A.p | B.p) & ~bit, (A.q | B.q) & ~bit };
          if (R.p & R.q) continue;
          if (__builtin_popcountll(R.p) + __builtin_popcountll(R.q) > W) continue;
          if (R.p == 0 && R.q == 0) { printf("REFUTABLE %zu\n", nC); return 0; }
          if (subsumed(R)) continue;
          add(R);
        }
      }
    }
  }
  printf("NOT_REFUTABLE %zu\n", nC);
  return 0;
}
