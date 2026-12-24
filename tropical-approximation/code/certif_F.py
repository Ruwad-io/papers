# Interval certificate for the constants of Theorem 8.1 (thm:as-matching).
# F_theta(k) = h(k) - (k+theta) h(2 theta/(k+theta)) - (1-k+theta) h(theta/(1-k+theta)) on [1/3, 2/3 + theta/2];
# theta is any value with 2*eps/gamma <= theta <= 1/10; the script checks theta = 1/30 and theta = 1/50.
# On this range both arguments of h are < 1/2 (checked below), so h* = h.
# Interval arithmetic: mpmath.iv at 40 digits (tested with mpmath 1.4.1). Runtime: a few seconds.
from mpmath import iv
iv.dps = 40
def h(x): return -x*iv.log(x) - (1-x)*iv.log(1-x)
def F(K, t):
    a = K + t; b = 1 - K + t
    return h(K) - a*h(2*t/a) - b*h(t/b)
def certify(t, seuil, pieces=20000):
    lo = iv.mpf(1)/3; hi = iv.mpf(2)/3 + t/2
    assert (2*t/(lo+t)).b < 0.5 and (t/(1-hi+t)).b < 0.5
    pts = [lo + (hi-lo)*j/pieces for j in range(pieces+1)]   # pts[0] = lo and pts[-1] = hi exactly (as intervals)
    worst = None
    for j in range(pieces):
        K = iv.mpf([pts[j].a, pts[j+1].b])                    # the pieces cover [lo, hi] without gaps
        v = F(K, t)
        worst = v.a if worst is None or v.a < worst else worst
        if v.a <= seuil: return False, j
    return True, worst
for t, s in [(iv.mpf(1)/30, iv.mpf('0.2924')), (iv.mpf(1)/50, iv.mpf('0.3999'))]:
    ok, w = certify(t, s)
    print("theta =", t.a, " threshold", s.a, " certified:", ok, " smallest lower endpoint:", w)
