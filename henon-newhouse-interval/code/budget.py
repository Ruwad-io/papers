#!/usr/bin/env python3
"""Budget of the constants: every numerical inequality that the text uses to join the facts (C1)-(C12), in ball
arithmetic.

USAGE.  budget.py [paper] [outputs=folder] [key=value ...]
        Without "paper": the constants certified by the programs of this folder. The numbers Y_k and two bounds
        for the curvature are read from the outputs (folder reference/ by default). The others are in the table
        CERTIFIED below, and check_constants() compares them with the outputs.
        With "paper": the weaker constants that are stated in the article.
        key=value replaces one constant (used by budget_negative_tests.sh).
OUTPUT. One line "yes ..." or "NO ..." for each inequality g < d, with both sides, and "BUDGET CLOSED".
"""

import glob, sys, re, os
from fractions import Fraction
from flint import arb, ctx

ctx.prec = 200
here = os.path.dirname(os.path.abspath(__file__))
a = arb
CERTIFIED = dict(
    E="1.305e5",
    Hmin="3.59e-8",
    Hmax="1.065e-7",
    C94="96",
    C80="80",
    zA="0.3",
    dlog="24.6",
    ratio="0.00834",
    h142="1.772e30",
    Nsum="2.4775e17",
    Nmax="1.2063e17",
    N1="3.9037",
    Sinv="20.657",
    NN="500",
    NB="450",
    c7="4002",
    zmin="1.084e-3",
    eta="0.012",
    hvar="0.06",
    w="1.153e-4",
    Gam="2.4e22",
    C41="4.1",
)
PAPER = dict(
    CERTIFIED,
    E="1.10e5",
    Hmin="2e-8",
    C94="96",
    dlog="300",
    h142="1.74e30",
    Nsum="2.6e20",
    Nmax="1.43e20",
    N1="4.1",
    Sinv="22.1",
    c7="4000",
)
YN = [
    "1.5e-10",
    "4.5e-7",
    "4.5e-7",
    "4.7e-4",
    "1.3e-3",
    "2.6e-2",
    "0.24",
    "30",
    "720",
    "1.4e4",
    "1.3e5",
    "1.6e7",
    "3.9e8",
    "7.9e9",
]
args = sys.argv[1:]
paper = "paper" in args
outputs = here + "/reference"
P = dict(PAPER if paper else CERTIFIED)
changed = False
for z in args:
    if z == "paper":
        continue
    k, v = z.split("=", 1)
    if k == "outputs":
        outputs = v
        continue
    assert k in P, k
    P[k] = v
    print("parameter changed:", z)
if paper:
    Y = [a(y) for y in YN]
else:
    t = open(outputs + "/c8/chains.txt").read()
    Y = [a(y) * a("0.9995") for y in re.findall(r"Y_k >= ([0-9.e+-]+)", t)][
        :14
    ]  # printed with 4 digits: 5e-4 is subtracted
    if len(Y) < 14:
        raise SystemExit("NO   numbers Y_k not found in c8/chains.txt (%d)" % len(Y))
C = {k: a(v) for k, v in P.items()}
ko = 0
f = lambda z: str(z.mid().str(6, radius=False))


def check(g, d, t):
    """Tests g < d, which must hold for all points of the two balls."""
    global ko
    ok = bool(g < d)
    ko += not ok
    print("yes" if ok else "NO ", t + ": %s < %s" % (f(g), f(d)))
    return ok


# Where the constants come from: (constant, files, pattern of the number in the file, side of the bound).
SOURCES = [
    ("E", "c8/c8_[a-ev].txt", r"(?m)^E >= ([\d.e+]+)", ">="),
    ("dlog", "c1/c1.txt", r"\|d/dx ln\|phi-psi\|\| <= ([\d.]+)", "<="),
    ("ratio", "c1/thickness.txt", r"THRESHOLD ([\d.]+) CERTIFIED", ">="),
    ("h142", "c12/c12.txt", r"\|h_142\| >= 1\.74e30: ([\d.e+]+)", ">="),
    ("Nsum", "c2c3/norms.txt", r"sum<=([\d.e+]+)", "<="),
    ("Nmax", "c2c3/norms.txt", r"max N_k<=([\d.e+]+)", "<="),
    ("N1", "c2c3/norms.txt", r"N_1<=([\d.e+]+)", "<="),
    ("Sinv", "c2c3/c2.txt", r"sum of the inverses <= ([\d.]+)", "<="),
    ("C80", "c2c3/blocks_a.txt", r"A: at the arrivals <= ([\d.]+)", "<="),
    ("C94", "c2c3/blocks_b.txt", r"A: at the arrivals <= ([\d.]+)", "<="),
    ("zA", "c4c6/c6_*.txt", r"\|zA-1\| <= ([\d.]+)", "<="),
    ("zA", "c4c6/c6_*.txt", r"\|zA-1\| at every arrival at \|D\|<1e-3, d>=2e-8: <= ([\d.]+)", "<="),
    ("C41", "c4c6/c6_*.txt", r"earlier vectors, steps>=41: ([\d.]+)", "<="),
    ("c7", "c7/c7_[0-3].txt", r"distance/H' >= ([\d.]+)", ">="),
    ("zmin", "c9c11/c9_[0-3o]*.txt", r"arrivals with z>=([\d.e-]+)", ">="),
]


def check_constants():
    """Compares the constants with the numbers printed by the programs. A printed number can be rounded in the
    wrong direction, so for the constants of the article it is first made worse by one unit of its last digit."""
    print("--- the constants and the outputs of the programs")
    unit = lambda t: Fraction(10) ** (
        int((t.lower() + "e0").split("e")[1]) - len(t.lower().split("e")[0].partition(".")[2])
    )
    for k, files, pattern, side in SOURCES:
        F = sorted(glob.glob(outputs + "/" + files))
        L = [z for f in F for z in re.findall(pattern, open(f).read())]
        if not L or not all(re.search(pattern, open(f).read()) for f in F):
            report(False, k + ": number not found in " + files)
            continue
        s = 1 if side == "<=" else -1
        t = max(L, key=lambda z: s * Fraction(z))
        exact = Fraction(t) == Fraction(
            P[k]
        )  # a threshold that was given to the program, or the printed number itself
        v = Fraction(t) + (s * unit(t) if paper and not exact else 0)
        report(s * (Fraction(P[k]) - v) >= 0, "%s: the programs give %s %s, used %s" % (k, side, t, P[k]))
    H = [Fraction(l.split()[2]) for l in open(here + "/c9c11/reduced_widths.txt") if l.strip() and l[0] != "#"]
    report(
        Fraction(P["Hmin"]) <= min(H) and max(H) <= Fraction(P["Hmax"]),
        "half-widths from %s to %s" % (P["Hmin"], P["Hmax"]),
    )
    t = re.search(r'bet="([\d.e+]+)"', open(here + "/c12/c12.py").read())
    report(
        t and Fraction(t[1]) >= Fraction(P["Gam"]), "Gam: c12.py is run with %s, used %s" % (t and t[1], P["Gam"])
    )
    if paper:
        L = re.findall(r"Y_k >= ([0-9.e+-]+)", open(outputs + "/c8/chains.txt").read())
        report(
            len(L) >= 14 and all(Fraction(x) - unit(x) >= Fraction(y) for x, y in zip(L, YN)), "the 14 numbers Y_k"
        )


# prints one inequality and counts the failures
def report(good, text):
    global ko
    ko += not good
    print("yes" if good else "NO ", text)


E, w, d0 = C["E"], C["w"], a("3e-4")
H, Hm = C["Hmin"], C["Hmax"]
dl = a("2e-8")
print(
    "--- constants",
    "stated in the article" if paper else "certified by the programs",
    "E=%s, H from %s to %s" % (P["E"], P["Hmin"], P["Hmax"]),
)
print("    Y_k =", " ".join(f(y) for y in Y))
if not changed:
    check_constants()
print("--- Durable arcs: lengths and |D|")
# |dD/dx| is in [A,B] on a line, at distance <=3.2e-4 from the fold (curvature <=0.113), and in [Ag,Bg] at any
# healthy point (curvature and slope <=1/4): c2c3/blocks.rs, mode d
A, B = a("0.933"), a("1.067")
Ag, Bg = a("0.90"), a("1.10")
slope_len = (1 + a("0.0625")).sqrt()
read_bound = lambda f, m: a(
    re.search(m, open(outputs + f).read())[1]
)  # maxima printed by c4.rs and c9_virtual.rs, rounded upward
check(
    read_bound("/c4c6/c4_long.txt", r"5\.2e-4, past included: curvature <= ([0-9.]+)"),
    a("0.113"),
    "curvature on a true line, at distance <=5.2e-4 from the fold",
)
check(
    read_bound("/c9c11/c9_virtual.txt", r"\|y''\| <= ([0-9.]+)") + a("1.4e-7"),
    a("0.113"),
    "curvature on an extended line, up to 7.3e-4 from the tip",
)
check(slope_len / Ag, a("1.146"), "length / |D|, any healthy point")
rem = a("1.5e-4") * slope_len / Ag
check(rem, a("1.72e-4"), "length of |D|<1.5e-4")
check(a("9.8e-5"), a("2.7e-4") - rem, "(1) what remains after the cut")
check(a("4.5e-4"), 5 * a("9.8e-5"), "(1) growth 5")
check(a("9.8e-5"), 5 * a("9.8e-5") - a("1.72e-4"), "(1) after another cut")
check(a("4.5e-4"), a("7e-4") / Bg, "(1) arc from d0 to 1e-3")
check(a("4.5e-4"), a("4e-3") / a("8.8"), "(2) length 4e-3, factor 8.8")
print("--- Neighbouring tips: lengths in the steps of the proof")
check(a("1.72e-4") * 1 + a("1.7e-4"), a("3.6e-4"), "first case: D vanishes at distance <3.6e-4 from the tip")
check(a("2.7e-4"), a("4.5e-4") - a("1.72e-4"), "first case (ii): the arc is still durable after the cut")
check(a("2.7e-4"), a("1e-3") / Bg - a("5.6e-4"), "third case: the remaining arc is durable")
check(d0 * slope_len / Ag, a("3.44e-4"), "folds are on lines: length to go")
check(
    a("3.44e-4") * 1,
    a("3.6e-4"),
    "folds are on lines: passage in the list (C5), and the arc is too short to be durable",
)
print("--- Growth and edges")
check(a(4), Y[4] / d0, "uniform growth: five arrivals multiply by more than 4")
zi = (2 * C["NN"] + 2) * a("1.2") * Hm
check(zi, a("1.29e-4"), "forbidden zone")
side_ = (a("4.5e-4") - zi) / 2
check(a("1.6e-4"), side_ + a("1e-9"), "choice of an edge: arc that remains")
check(zi + a("2e-5") + a("1.1e-4"), zi + a("1.6e-4"), "choice of an edge: contains [d,d+1.1e-4]")
check(zi, a("3.4e-4"), "choice of an edge: (C11) stays outside the zones")
print("--- Holes and tips")
check(2 * C["NB"], 2 * C["NN"], "holes: margin N of the edges")
check((C["NB"] + 1) * a("2.4") * Hm, w + a("1e-12"), "w >= 451 x 2.4 H")
r = (C["c7"] - C["NB"] * a("2.4")) / ((C["NB"] + 1) * a("2.4"))
check(a("2.697"), r, "returns of tips: dist(e,W)/|W|")
check(a("2.697") * w, a("3.11e-4"), "returns of tips: distance that is followed")
Pr = (1 + 1 / a("2.697")).log()
print("--- Distortion: one step")
check(w + a("1.2") * Hm, d0, "W is close to its fold at time n")
W1 = a("1.7e-4") * A
check(a("1.5e-4"), W1, "between two passages: length")
dW = a("2.995e-4")
check(B * dW, a("3.2e-4"), "between two passages: |D| on W', stopped at 2.995e-4")
m2 = dW - w / 5
check(a("2.76e-4"), m2, "between two passages: distance")
check(a("2.54e-4"), A * a("2.76e-4"), "between two passages: |D|")
check(w / 5, dW - a("1.7e-4"), "between two passages: the arc is too long")
L1 = (w / (a("1.4") * E)).sqrt()
L2 = (L1 / (a("1.4") * E)).sqrt()
L3 = (L2 / (a("1.4") * E)).sqrt()
check(L1, a("2.74e-5"), "|W| one passage earlier")
check(L2, a("1.34e-5"), "two passages earlier")
check(L3, a("9.4e-6"), "three or more")
sl = (1 + a("0.171") ** 2).sqrt()  # length along the leaf / abscissa at a passage
check(a("6.4e-4") * sl, 9 * a("0.80e-4") / Bg, "arc Gamma, Step 2: length after a cut")
check(a("3.75") * w, a("4.4e-4"), "arc Gamma, Step 2: allowed length")
check(a("4.4e-4") / 9, a("4.9e-5"), "arc Gamma, Step 3: part beyond 3.01e-4")
check(a("3.5e-4") * sl, a("3.59e-4"), "arc Gamma, Step 4: distance to the tip along the leaf")
check(a("6.5e-5") + a("1.3e-4") + a("6e-8"), a("2e-4"), "arc Gamma, Step 4: error of the model curve")
check(a("1.6e5") / a("0.3") ** 14, a("4e12"), "arc Gamma, Step 4: preimages")
check(a("4e12") * a("1e-18"), a("7e-4"), "arc Gamma, Step 4: the preimages are in Q")
check(
    (a("5.7e-5") ** 2 + a("3.7") * w / (a("1.4") * E * a("-0.06").exp())).sqrt(),
    a("8e-5"),
    "arc Gamma, Step 5: window case",
)
check(a("1.2") * dl, a("1.19e-6"), "arc Gamma: start far from the virtual fold")
check(a("4e-4") + a("6e-8"), a("4.5e-4"), "young tips: length without the end zone")
check(a("1.4e-4"), 4000 * a("3.59e-8") - a("6e-8"), "young tips: distance to the fold")
smin = a("6.3e-13")
check(a("5.7e-11"), a("1.4") * E * a("-0.06").exp() * (dl**2 - smin**2), "case alpha, s<s_min: length of the rest")
check(a("1.7e-19") / a("5.7e-11"), a("3e-9"), "case alpha, s<s_min: lengths")
check(smin**2 / (dl**2 - smin**2), a("1.1e-9"), "case alpha, s<s_min: integrals")
check(C["C94"], a(100), "derivative of the stretch: constant 100")
check(a("0.54") * a("0.2") + a("9.6"), a(10), "derivative of the stretch: first arrival")
check(a("3.11e-4") + w, a("4.3e-4"), "returns of tips: arc up to the fold")
check(a("1.146") * d0 + a("1e-7"), a("3.5e-4"), "tips: length of a walk")


def l78(wp, n=4000, nm=6000):
    """Upper bound of ln(1+rho)-ln(1+1/m) for m in [1.41,2.7]: (ln g)'<=B=1.3/zeta+100; e^{-ln g} decreases: Riemann sums on both sides."""
    AA = a("0.017")
    BB = AA - C["zmin"]
    p = (1 + C["zA"]) / (100 * AA)
    G = lambda t: (-100 * t).exp() * (((AA * (100 * t).exp() - BB) / (AA - BB)).log() * (-p)).exp()
    N = n
    v = [G(wp * a(i) / N) for i in range(N + 1)]
    IW = sum(v[:N], a(0)) * wp / N  # upper bound on W
    pir = a(-9)
    S = a(0)
    n1 = 2000
    h = a("1.41") * wp / n1
    for i in range(1, n1 + 1):
        S += G(wp + h * i) * h  # lower bound on G up to m=1.41
    h = a("1.29") * wp / nm
    for i in range(nm):  # m in [m_i,m_{i+1}]: S=integral up to m_i
        mj = a("1.41") + a("1.29") * (i + 1) / nm
        d = (1 + IW / S).log() - (1 + 1 / mj).log()
        pir = d if bool(d > pir) else pir
        S += G(wp * (1 + mj)) * h
    return pir


check(l78(w), a("0.0675"), "case gamma, beyond W: w")
check(l78(a("2.74e-5")), a("0.018"), "case gamma, beyond W: 2.74e-5")
print("--- Distortion: the last three passages")
et = lambda l: C["eta"] * (l / w).sqrt() + a("1.2e-4")
z0 = a("0.0042")
Pi = [Pr]
losses = a(0)
wk = [None, w, a("2.74e-5"), a("2.74e-5")]
for k in (1, 2, 3):
    e = et(wk[k])
    R = (Pi[-1] + e) / 2
    n = 1 / (Pi[-1].exp() - 1)
    print("    k=%d eta %s n %s R %s Pi %s" % (k, f(e), f(n), f(R), f(Pi[-1] + R / 2 + e + z0)))
    for m in (n, a("0.99") * n):
        check(
            C["hvar"].exp()
            / (m + 1)
            * ((m / 2 + a("0.75")) * C["eta"] * (wk[k] / w).sqrt() + (m / 2 + a("1.5")) * a("1.2e-4"))
            + a("1e-8"),
            e,
            "case alpha: variation of h",
        )
    check(wk[k] * ((1 + C["zA"]) / C["zmin"] + C["C80"]), R, "(B_k), case gamma")
    check(wk[k] / C["zmin"], Pi[-1] + R / 2 + e + z0, "(A_k), case gamma")
    check((1 + 1 / (a("0.99") * n)).log(), Pi[-1] + z0, "0.99 n_k")
    check(a("370") * wk[k], R / 2, "(A_k), virtual fold")
    check(a("0.0675") if k == 1 else a("0.018"), R / 2, "(A_k), beyond W")
    check(a("1.41"), a("0.99") * n, "n_k >= 1.41")
    check(n, a("2.7"), "n_k <= 2.7")
    losses += R + e
    Pi.append(Pi[-1] + R / 2 + e + z0)
check(a("0.99") * a("2.697") * w, a("3.2e-4"), "the window is short enough")
print("--- Distortion: older passages")
YY = list(Y)
while len(YY) < 200:
    YY.append(YY[len(YY) - 9] * YY[8] / d0)
q9 = d0 / YY[8]
mi = lambda x, y: x if bool(x < y) else y
Yb = YY[:]
for i in range(198, -1, -1):
    Yb[i] = mi(YY[i], Yb[i + 1])
tail = lambda S: S * q9 / (1 - q9)  # each group of nine ranks is divided by Y_9/d0
sL = sum((w / Yb[k - 1] for k in range(4, 190)), a(0))
sL += tail(sum((w / Yb[k - 1] for k in range(181, 190)), a(0)))
L = [mi(L3, w * d0 / Yb[k - 2]) for k in range(4, 190)]
sW = sum(L, a(0)) + tail(sum(L[-9:], a(0)))
print("    sum of w/Y^k, k>=4: %s; sum of the lengths: %s" % (f(sL), f(sW)))
older = (1 + C["zA"]) * sL + C["C80"] * sW
begin = C["C80"] * w
tot = losses + older + begin
print("    last three %s, older %s, start %s" % (f(losses), f(older), f(begin)))
check(tot, a("1.12"), "total distortion")
check(a("1.12"), (C["NB"] / 120).log(), "1.12 < ln(450/120)")
print("--- Contracted directions")
G = C["Gam"]
Nm, Ns, N1, Si = C["Nmax"], C["Nsum"], C["N1"], C["Sinv"]
rec = 1 / (a("2.8") * H * E)
b = a("0.3")
check(Nm * rec + b**22 * rec**2 * G, G, "Gamma: block that shortens")
check(Nm + b * G, G, "Gamma: other block")
T = N1 * Si**2 / (1 - b)
check(T, a(3000), "trip outside Z")
check(a(3000) + b * G, G, "Gamma: trip")
s1 = sum((mi(a(8200) * b**k, C["C41"] ** k) for k in range(1, 80)), a(0)) + a(8200) * b**80 / (1 - b)
bl = 2 * (Ns + 1) + G * s1
tr = a(3000) * Si + Si + G * b / (1 - b)
check(bl + tr, a("5e24"), "sum over a block and its trip")
sY = sum((1 / YY[k - 1] for k in range(2, 190)), a(0))
sY += tail(sum((1 / YY[k - 1] for k in range(181, 190)), a(0)))
sb = 6 * (1 + rec + d0 * sY)
sw = a("5e24") * sb / C["h142"]
print("    1/(2.8 H E) = %s; sum of the 1/|h_e| <= %s/|h_142|" % (f(rec), f(sb)))
check(4 + a(5) * (1 + rec + d0 * sY), sb, "number of blocks")
check(sw, a("0.03"), "sum of the |w_j|")
h0 = a("1.01e-33")
u = a("0.04") ** 2 * b**141
res = a("2.8") * u * a(7) * a("1.9e30")
check(res, a("1e-40"), "stable leaves: terms j>=142 of the derivative of ln|h|")
check((a("3.4") + a("1e-40")) * 2 * h0, a("1e-32"), "stable leaves: ln|h_n|")
check(a("0.04") * b**141 * 2 * h0, a("1e-100"), "stable leaves: image at time 142")
check(a("0.03") * (1 + a("1e-30")), a("0.04"), "stable leaves: the curve is complete")
check(a("1e-98") / (2 * dl) * a("1.12").exp(), a("1e-90"), "stable leaves: difference compared with the hole")
ra = a("0.99") * C["NB"] * (-a("1.12")).exp() / a("1.01")
check(a(140), ra, "thickness: ratio")
check(a(139), a(140) * (-C["dlog"] * a("1e-32")).exp(), "tangency: passage from x0 to x1")
check(1 / C["ratio"], a(120), "(C1)")
check(L1, a("1e-3"), "tangency: a hole is shorter than the distance of (C12)(5)")
print("--- Speed")
x2 = a("1.33") ** 2
t1 = (2 * Ns + b / (1 - b) * G) / C["h142"] * x2
t2 = a("0.09") ** 20 * x2 * 20
v = a("0.519760520")
q = sw * x2 + t1 + t2 + a("1e-9")
print("    speed %s, rest <= %s" % (f(v), f(q)))
check(a("0.44"), v - q, "speed >= 0.44")
check(v + q, a("0.60"), "speed <= 0.60")
print("BUDGET " + ("CLOSED" if ko == 0 else "NOT CLOSED, %d failure(s)" % ko))
sys.exit(ko > 0)
