"""Check every number of the paper that is not already printed by another script.
Exact model evaluation at 60 digits (mpmath).  Run from this folder: python3 checks.py"""
import json, itertools
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps = 60
ok = True
def claim(name, cond):
    global ok
    ok &= bool(cond); print(("OK   " if cond else "FAIL ") + name)

raw = json.load(open("model.json"))
def fr(x, d): return [fr(y, d) for y in x] if isinstance(x, list) else F(x, d)
P = {k: fr(*v) for k, v in raw.items()}
mv = lambda M, x: [sum(a * b for a, b in zip(r, x)) for r in M]
E = P["E"]; q = mv(P["Q"], E[3])
s = [sum(a * b for a, b in zip(mv(P["K"], e), q)) / 2 for e in E]
claim("scores 2649/8192, 1303/4096, -6735/8192, -39/256",
      [str(x) for x in s] == ["2649/8192", "1303/4096", "-6735/8192", "-39/256"])
VAL = [mv(P["O"], e) for e in E]
Z = [[sum(P["W"][j][k] * (E[3][k] + VAL[i][k]) for k in range(4)) + P["b"][j] for i in range(4)] for j in range(8)]
mpf = lambda x: mp.mpf(x.numerator) / x.denominator
w = [mp.exp(mpf(x)) for x in s]; Zm = [[mpf(z) for z in r] for r in Z]
u = [mpf(x) for x in P["u"]]; c0 = mpf(P["c"][0])
def out(a, b, c):
    n = [a, b, c, 1]; t = [w[i] * n[i] for i in range(4)]; D = sum(t); o = c0
    for j in range(8):
        z = sum(t[i] * Zm[j][i] for i in range(4)) / D
        if z > 0: o += u[j] * z
    return o
wrong = lambda a, b, c: (out(a, b, c) > 0) != (a > b)

first = next(L for L in range(1, 60) if any(wrong(a, b, L - a - b) for a in range(L + 1) for b in range(L + 1 - a)))
claim("no error on length <= 51, first errors at length 52", first == 52)
mino = min(abs(out(a, b, L - a - b)) for L in range(1, 53) for a in range(L + 1) for b in range(L + 1 - a))
print("     smallest |o| over all texts of length <= 52:", mp.nstr(mino, 5))
claim("signs of the length search are certain: smallest |o| > 1e-6, far above the 1e-50 error of 60-digit evaluation", mino > mp.mpf("1e-6"))
claim("one a and many c: output tends to -16.95 (c = 1e12 gives -16.949...)", abs(out(1, 0, 10**12) + mp.mpf("16.949")) < 1e-3)
claim("(24,23,5) is misclassified, output -0.0177...", wrong(24, 23, 5) and abs(out(24, 23, 5) + mp.mpf("0.01773735715")) < 1e-9)
c61 = next(c for c in range(200) if wrong(1, 0, c))
minc = min(abs(out(1, 0, c)) for c in list(range(0, 400)) + [10**3, 10**4, 10**5, 10**6])
claim("signs on one a, no b are certain: smallest |o| > 1e-6", minc > mp.mpf("1e-6"))
# proof for every c >= 61: with n = (1, 0, c, 1), each pre-activation is N_j(c)/D(c) with N_j, D affine in c,
# so the ReLU pattern changes only at the roots of the N_j; on each piece, o(c) D(c) is affine in c,
# hence negative on the whole piece iff negative at both ends (slope <= 0 on the unbounded piece).
def affine(j):  # N_j(c) = A + B c
    return (w[0] * Zm[j][0] + w[3] * Zm[j][3], w[2] * Zm[j][2])
Dl = (w[0] + w[3], w[2])
roots = sorted(r for r in (-A / B for A, B in map(affine, range(8)) if B != 0) if r > 61)
pts = [mp.mpf(61)] + roots
def L(c, pat):
    v = c0 * (Dl[0] + Dl[1] * c)
    for j in range(8):
        if pat[j]: A, B = affine(j); v += u[j] * (A + B * c)
    return v
okall = True
for k, lo in enumerate(pts):
    hi = pts[k + 1] if k + 1 < len(pts) else None
    mid = lo + 1 if hi is None else (lo + hi) / 2
    pat = [affine(j)[0] + affine(j)[1] * mid > 0 for j in range(8)]
    slope = c0 * Dl[1] + sum(u[j] * affine(j)[1] for j in range(8) if pat[j])
    okall &= L(lo, pat) < 0 and (L(hi, pat) < 0 if hi is not None else slope <= 0)
claim("one a, no b: output < 0 for every real c >= 61 (piecewise-affine proof, %d pieces)" % len(pts), okall)
claim("one a, no b: wrong from c = 61 (checked for c < 400 and c = 1e3..1e6)", c61 == 61 and all(wrong(1, 0, c) for c in list(range(61, 400)) + [10**3, 10**4, 10**5, 10**6]))
claim("(215,200,570) misclassified, with #a >= 1.07 #b + 1 and #c <= 3(#a+#b)",
      wrong(215, 200, 570) and F(215) >= F(107, 100) * 200 + 1 and 570 <= 3 * 415)
claim("(17,15,93) misclassified", wrong(17, 15, 93))
lim = out(115 * 10**9, 100 * 10**9, 3 * 215 * 10**9)
claim("output along #a=1.15#b, #c=3(#a+#b) tends to 1.69742...", abs(lim - mp.mpf("1.69742")) < 1e-5)

fc = json.load(open("float_certificate.json"))
claim("certified margins 13905/8192 > 1.6973 and 5069/1024 < 4.9502",
      fc["accept"]["delta"] == "13905/8192" and F(13905, 8192) > F(16973, 10000) and fc["reject"]["delta"] == "5069/1024")
claim("float guarantees up to 26300 and 76268 letters (binary32), 1.41e13 and 4.09e13 (binary64)",
      fc["accept"]["letters32"] == 26300 and 1.41e13 <= fc["accept"]["letters64"] < 1.42e13
      and fc["reject"]["letters32"] == 76268 and 4.09e13 <= fc["reject"]["letters64"] < 4.10e13)
claim("first margin optimal up to 1e-4", lim - mpf(F(13905, 8192)) < mp.mpf("1e-4"))

e = mp.e
claim("gadget bound e(e^(1/4)-1)/(e-1) < 0.45", e * (mp.exp(mp.mpf(1) / 4) - 1) / (e - 1) < mp.mpf("0.45"))

# far witness of test_onehead.py (seed 3, the system it prints as 'far witness ... None'), found by far_witness.py: rows [r_1, r_2, r_3, r_0], scores [0, 2, 2, 2]
R = [[3, -4, -1, -1], [4, 0, -3, 2], [-1, 2, -2, -4]]; sc = [0, 2, 2, 2]
val = lambda n: [sum(r[i] * mp.exp(sc[i]) * n[i] for i in range(3)) + r[3] * mp.exp(sc[3]) for r in R]
claim("far witness (72,7,0) of the one-head test", all(v > 0 for v in val((72, 7, 0))))

# ---- interval re-check (python-flint arb, 256 bits): the claims above certified, not just computed ----
import flint
flint.ctx.prec = 256
fa = lambda x: flint.arb(x.numerator) / x.denominator
W_ = [flint.arb.exp(fa(x)) for x in s]; Z_ = [[fa(z) for z in r] for r in Z]
U_ = [fa(x) for x in P["u"]]; C0_ = fa(P["c"][0])
def sgn(x):
    if x > 0: return 1
    if x < 0: return -1
    raise ValueError("sign not certified")
def oarb(a, b, c):
    n = [a, b, c, 1]; t = [W_[i] * n[i] for i in range(4)]; D = sum(t); o = C0_
    for j in range(8):
        z = sum(t[i] * Z_[j][i] for i in range(4)) / D
        if sgn(z) > 0: o += U_[j] * z
    return o
errs = [(a, b, L - a - b) for L in range(1, 53) for a in range(L + 1) for b in range(L + 1 - a)
        if (sgn(oarb(a, b, L - a - b)) > 0) != (a > b)]
claim("[arb] no error on length <= 51, errors at length 52, all signs certified", errs and min(sum(e) for e in errs) == 52)
claim("[arb] one a, no b: correct for c <= 60, wrong for 61 <= c < 400", all((sgn(oarb(1, 0, c)) > 0) == (c <= 60) for c in range(400)))
def aff(j): return (W_[0] * Z_[j][0] + W_[3] * Z_[j][3], W_[2] * Z_[j][2])
DA = (W_[0] + W_[3], W_[2])
rts = []
for j in range(8):
    A, B = aff(j)
    if sgn(B) != 0:
        r = -A / B
        if r > 61: rts.append(r)
        else: assert r < 61
rts.sort(key=lambda r: r.mid())
for x, y in zip(rts, rts[1:]): assert y - x > 0      # disjoint root intervals
pts = [flint.arb(61)] + rts
def Larb(c, pat): return C0_ * (DA[0] + DA[1] * c) + sum((U_[j] * (aff(j)[0] + aff(j)[1] * c) for j in range(8) if pat[j]), flint.arb(0))
good = True
for k, lo in enumerate(pts):
    hi = pts[k + 1] if k + 1 < len(pts) else None
    mid = flint.arb((lo.mid() + 1) if hi is None else (lo.mid() + hi.mid()) / 2)
    pat = [sgn(aff(j)[0] + aff(j)[1] * mid) > 0 for j in range(8)]
    slope = C0_ * DA[1] + sum((U_[j] * aff(j)[1] for j in range(8) if pat[j]), flint.arb(0))
    good &= Larb(lo, pat) < 0 and (Larb(hi, pat) < 0 if hi is not None else slope < 0)
claim("[arb] one a, no b: o < 0 for every real c >= 61, certified with interval roots (%d pieces)" % len(pts), good)
print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
