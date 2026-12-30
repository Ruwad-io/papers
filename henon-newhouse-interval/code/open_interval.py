"""Two hypotheses of the main theorem and of its corollary that do not come from (C1)-(C12).

1. F(Q) is in the interior of Q, in exact rational arithmetic. Q is convex and F is injective, so it is enough
   that the image of the boundary is in the interior.
2. The multipliers of F^2 at the fixed point p satisfy 0<lambda<1<sigma, lambda sigma<1, and lambda^l sigma^m !=
   1 for l+m<=10^6, in ball arithmetic (python-flint). The article proves the last property for all l and m;
   here it is only an independent numerical check.

USAGE.  open_interval.py       OUTPUT. "OPEN INTERVAL OK"
"""

from fractions import Fraction as Q
from flint import arb, ctx

a, b = Q(7, 5), Q(3, 10)


# 1. F(Q) in the interior of Q
# convexity of the polygon V, and the least distance of F(boundary) to its sides
def attempt(V, a=a):
    n = len(V)
    R = [(V[k], V[(k + 1) % n]) for k in range(n)]
    side = lambda A, B, z: (B[0] - A[0]) * (z[1] - A[1]) - (B[1] - A[1]) * (
        z[0] - A[0]
    )  # <0 in the interior (clockwise order)
    convex = all(side(*R[k], V[(k + 2) % n]) < 0 for k in range(n))
    worst = None
    for P, S in R:  # edge of Q, parametrized by z(t)=P+t(S-P)
        ux, uy = S[0] - P[0], S[1] - P[1]
        for A, B in R:  # g(t)=side(A,B,F(z(t))) is a polynomial of degree 2: c0+c1 t+c2 t^2
            dx, dy = B[0] - A[0], B[1] - A[1]
            g = lambda t: (lambda x, y: dx * (b * x - A[1]) - dy * (1 - a * x * x + y - A[0]))(
                P[0] + t * ux, P[1] + t * uy
            )
            c0 = g(Q(0))
            c2 = (g(Q(1)) + g(Q(-1))) / 2 - c0
            c1 = g(Q(1)) - c0 - c2
            T = [Q(0), Q(1)]
            if c2 != 0 and 0 < -c1 / (2 * c2) < 1:
                T.append(-c1 / (2 * c2))
            m = max(g(t) for t in T) / 1
            d = float(-m) / float(dx * dx + dy * dy) ** 0.5
            if worst is None or d < worst[0]:
                worst = (d, m < 0)
    return convex, worst


V = [
    (Q(-133, 100), Q(42, 100)),
    (Q(132, 100), Q(133, 1000)),
    (Q(1245, 1000), Q(-14, 100)),
    (Q(-106, 100), Q(-1, 2)),
]
cv, p = attempt(V)
ok1 = cv and p[1]
print(
    f"1. Q convex: {cv}; F(Q) in the interior of Q: {p[1]}, at distance >= {int(p[0]*1e5)/1e5:.5f} from each side"
)
print(
    f"   negative test (two vertices moved: 1.32 -> 1.27, 1.245 -> 1.195): {attempt([V[0],(Q(127,100),V[1][1]),(Q(1195,1000),V[2][1]),V[3]])[1][1]}"
)
# 2. multipliers of F^2 at p, and non-resonance lambda^l sigma^m != 1
ctx.prec = 200
x = (arb(609).sqrt() - 7) / 28
t = arb(14) / 5 * x
r = (t * t + arb(6) / 5).sqrt()
s, l = ((t + r) / 2) ** 2, ((r - t) / 2) ** 2  # squares of the eigenvalues of DF(p)
q = (1 / l).log() / s.log()
ok2 = (0 < l) and (l < 1) and (s > 1) and (l * s < 1)
print(
    "2. p: x =",
    x.str(12) + "; lambda =",
    l.str(12) + "; sigma =",
    s.str(12) + "; ln(1/lambda)/ln(sigma) =",
    q.str(20) + "; order:",
    ok2,
)
N = 10**6
mi = (9.0, 0, 0)
ok3 = True
f = float(q.mid())
for k in range(1, N):  # lambda^k sigma^m = 1  <=>  m = k q
    m = round(k * f)
    if k + m > N:
        break
    e = abs(float(k * f - m))
    if e < mi[0]:
        d = q * k - m
        ok3 = ok3 and not d.contains(0)
        mi = (e, k, m)
print(
    f"   closest: {mi[1]} q - {mi[2]} = {(q*mi[1]-mi[2]).str(8)} for l+m <= {N}; no resonance: {ok3 and mi[0]>1e-9}"
)
print("OPEN INTERVAL OK" if ok1 and ok2 and ok3 and mi[0] > 1e-9 else "FAILURE")
