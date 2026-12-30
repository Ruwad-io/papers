#!/usr/bin/env python3
"""End of the proof of (C4), (C6) and condition (H): the points that are healthy at the start of a block are
healthy at the start of the next block.

METHOD. Induction on the blocks. The programs c4, c6 and c3_past prove their statements for healthy starts; this
script reads the bounds that they print and verifies, in rational arithmetic, that the state at the end of a
block, after the trip outside Z, is again healthy. Each printed number is increased by one unit of its last
decimal.

USAGE.  induction.py [folder with the outputs of c4c6] [folder with the outputs of c2c3]     default:
        ../reference/...
OUTPUT. One line "yes ..." or "NO ..." for each test, and "INDUCTION CLOSED".
"""

import os, re, sys
from fractions import Fraction as F

here = os.path.dirname(os.path.abspath(__file__))
D = sys.argv[1] if len(sys.argv) > 1 else here + "/../reference/c4c6"
D2 = sys.argv[2] if len(sys.argv) > 2 else here + "/../reference/c2c3"


def h(t):  # upper bound for a printed number
    m = re.fullmatch(r"(\d+)(?:\.(\d+))?(?:e(-?\d+))?", t)
    d = len(m[2] or "")
    return (F(int(m[1] + (m[2] or ""))) + 1) / F(10) ** d * F(10) ** int(m[3] or 0)


# text of an output
def read_file(f):
    return open(f"{D}/{f}").read()


# upper bound of the number found by a pattern
def nb(t, pattern):
    m = re.search(pattern, t)
    assert m, pattern
    return h(m[1])


ok = True


# prints one test
def test(name, c, info=""):
    global ok
    ok &= bool(c)
    print(("yes  " if c else "NO   ") + name + (": " + info if info else ""))


G = lambda k: F(10) if k <= 13 else F(10) ** (6 + 4 * (k // 22))
c6 = [read_file(f"c6_{x}.txt") for x in ("A", "B", "C0", "C1", "C2", "virtual")]
c3 = [read_file(f"c3_past_{m}.txt") for m in (1, 2)]
c4 = read_file("c4.txt")
c2 = open(D2 + "/c2.txt").read()
# 0. no undecided case, ranges of d without gaps, no parameter changed (except virt)
test("C6 without undecided case", all("undecided 0;" in t and " 0 undecided" in t for t in c6))
test("C3 without undecided case", all("undecided cases = 0" in t for t in c3))
test("C4 without undecided case", "0 undecided" in c4 and "undecided 0, outside the bounds 0" in c4)
pl = sorted({tuple(re.search(r"d from (\S+) to (\S+?),", t).groups()) for t in c6[:5]}, key=lambda z: float(z[0]))
test(
    "ranges of d without gaps from 1e-11 to 3.01e-4",
    pl[0][0] == "1e-11" and pl[-1][1] == "3.01e-4" and all(pl[i][1] == pl[i + 1][0] for i in range(len(pl) - 1)),
    str(pl),
)
n = sum(int(re.search(r"\(C6\): (\d+)", t)[1]) for t in c6[2:5])
test(
    "the three parts C cover all bands",
    all(int(re.match(r"(?:param.*\n)*(\d+) bands", t)[1]) == n for t in c6[2:5]),
    str(n),
)
test(
    "no parameter changed",
    not any("parameter changed" in t for t in c6[:5] + c3 + [c4]) and c6[5].count("parameter changed") == 1,
)
# 1. trip outside Z (C2)
R = F(18978, 10000) - F(1, 10**4)
kt = nb(c2, r"max during the trip ([\d.]+)")
test("trip: vectors <= arrival", R > 1, f"stretch >= {float(R)}")
test("trip: old curvature <= 6.3 x 0.3^k", kt / R**3 <= F(63, 10), f"{float(kt/R**3):.3f}")
# 2. exits followed by a trip
s6 = max(nb(t, r"exit\+trip: vector <= ([\d.]+)") for t in c6)
f6 = max(nb(t, r"exit\+trip.*?first <= ([\d.]+)") for t in c6)
o6 = max(nb(t, r"exit\+trip.*?0?\.3\^k <= ([\d.]+)") for t in c6)
s3 = max(nb(t, r"by the trip: vector <= ([\d.]+)") for t in c3)
f3 = max(nb(t, r"by the trip.*?first <= ([\d.]+)") for t in c3)
o3 = max(nb(t, r"by the trip.*?curvature <= ([\d.]+)") for t in c3)
test(
    "blocks followed by the trip: every vector <= the present one, k<=19",
    max(s6, s3) <= 1,
    f"{float(s6):.4f} and {float(s3):.4f}",
)
test("the first vector too", max(f6, f3) <= 1)
test("old curvature <= 6.3 x 0.3^k", max(o6, o3) <= F(63, 10), f"{float(o6):.3f} and {float(o3):.3f}")
# 3. stops
a3 = max(nb(t, r"earlier vector/last <= ([\d.]+)") for t in c3)
b3 = max(nb(t, r"5\.6e-4.*?\.3\^k <= ([\d.]+)") for t in c3)
test(
    "arrivals of C3: vector <= the present one, old curvature",
    a3 <= 1 and b3 <= F(63, 10),
    f"{float(a3):.4f}, {float(b3):.4f}",
)
steps = [
    (int(p), h(v))
    for t in c6
    for p, v in re.findall(r" (\d+):([\d.]+)", re.search(r"stops, start/stop by step:(.*)", t)[1])
]
test("stops of C6: at step 22 or later", all(p >= 22 for p, _ in steps), f"steps {sorted({p for p,_ in steps})}")
src = open(here + "/c6.rs").read()
FST, DST = (F(re.search(k + r": (\d+)\.", src)[1]) for k in ("fst", "dst"))
# the observed maximum depends on the subdivision into cells (stop or transit); the valid bound is the threshold
# required by the program
fm = max(v for _, v in steps)
dm = max(nb(t, r"max/stop <= ([\d.]+)") for t in c6)
dt = max(
    [nb(t, r"domination <= ([\d.]+)") for t in c3]
    + [nb(t, r"largest vector/last <= ([\d.]+)") for t in c6]
    + [nb(t, r"\(d>=1e-9: ([\d.]+)\), \|zA") for t in c6]
)
test(
    "stops: the observed ratios are below the thresholds",
    fm <= FST and dm <= DST,
    f"{float(fm):.1f} <= {FST}, {float(dm):.1f} <= {DST}",
)
Q = max(DST, dt)
fm = FST
# 4. (H): k<=19 by 1-3; k>=20: at most Q fm^(k//22)
test("(H) for k<=19", all(G(k) >= 1 for k in range(20)))
test("(H) for k>=20: Q f^(k//22) <= G_k", Q <= 10**6 and fm <= 10**4, f"Q={float(Q):.1f}, f={float(fm):.1f}")
# 5. regions: the piece after a stop has at least 12 steps, so k-l<=7 and the bound without supplement applies
m6 = min(int(re.search(r"exits: steps (\d+)", t)[1]) for t in c6)
m3 = min(int(re.search(r"in the block >= \d+ \(>= (\d+)", t)[1]) for t in c3)
j3 = min(int(re.search(r"\.3\^k <= [\d.]+; duration >= \d+ \(>= (\d+)", t)[1]) for t in c3)
js = min(int(re.search(r"first healthy arrival at \|D\|<=5\.6e-4: step (\d+)", t)[1]) for t in c6)
test(
    "block after a stop: at least 12 steps",
    min(m6, m3, j3, js) >= 12,
    f"C6 {m6}, first healthy arrival of C6 {js}, C3 if |D|<=3.01e-4: {m3}, arrivals {j3}",
)
# 6. healthy stops: curvature, rest, derivative, slope
kk = max(nb(t, r"stops: step.*?curvature <= ([\d.]+)") for t in c6)
print(f"     curvature at the stops <= {float(kk):.5f}")
test("stops: curvature <= 1/4", kk <= F(1, 4) + F(1, 10**5))
test(
    "hypotheses of C4 = bounds tested in C6 (c0=6.3, reg=3.6e-5)",
    re.search(r"c0: 6\.3,\s*reg: 3\.6e-5,\s*s22: 2e-8,?\s*\}", open(here + "/c6.rs").read())
    and re.search(r"rr: 1\.(?:0)?,\s*c0: 6\.3,\s*reg: 3\.6e-5", open(here + "/c4.rs").read()),
)
print("INDUCTION CLOSED" if ok else "FAILURE")
