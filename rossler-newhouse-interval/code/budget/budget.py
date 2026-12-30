#!/usr/bin/env python3
"""The inequalities between constants that the text of the article proves by hand from the facts (F1) to (F11).

One entry for each inequality, with the lemma where it is used and the facts that it needs.

USAGE   python3 budget.py [quiet] [log=FILE] [name=value ...]
  quiet        print only the false entries and the summary
  log=FILE     compare the facts with FILE, which contains the outputs of graph, passages, edges and thin
  name=value   replace a fact or a chosen constant (for the negative tests; see the table FACTS)
EXIT CODE   0 all inequalities hold; 1 an inequality is false; 2 a fact is not implied by the log, or bad arguments.

ARITHMETIC  Python standard library. Every number is an interval whose ends are decimals of 60 digits; every operation is
rounded outwards (decimal, ROUND_FLOOR and ROUND_CEILING). An entry is true if the inequality holds for all points of the
interval.
RULE        A number is typed only (1) in the table FACTS, or (2) as the bound claimed by the text in one entry. chk() returns
the claimed bound, and the later entries use this object. So a change of a fact is propagated to everything that uses it.
Small integers and exponents that are part of a formula (the 2 of t^2/2, the 7 steps of (F3), ...) are written in the formula.
"""

import re
import sys
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext

PREC = 60
LO = Context(prec=PREC, rounding=ROUND_FLOOR, Emin=-99999999, Emax=99999999)
HI = Context(prec=PREC, rounding=ROUND_CEILING, Emin=-99999999, Emax=99999999)
getcontext().prec = PREC


class I:
    """Interval [l, r] of decimals."""

    __slots__ = ("l", "r")

    def __init__(self, l, r=None):
        if isinstance(l, I):
            self.l, self.r = l.l, l.r
        else:
            self.l = Decimal(l)
            self.r = self.l if r is None else Decimal(r)
        assert self.l <= self.r

    def __add__(a, b):
        b = I(b)
        return I(LO.add(a.l, b.l), HI.add(a.r, b.r))

    def __neg__(a):
        return I(-a.r, -a.l)

    def __sub__(a, b):
        return a + (-I(b))

    def __mul__(a, b):
        b = I(b)
        p = [(x, y) for x in (a.l, a.r) for y in (b.l, b.r)]
        return I(min(LO.multiply(x, y) for x, y in p), max(HI.multiply(x, y) for x, y in p))

    def __truediv__(a, b):
        b = I(b)
        assert b.l > 0 or b.r < 0, "division by an interval that contains 0"
        p = [(x, y) for x in (a.l, a.r) for y in (b.l, b.r)]
        return I(min(LO.divide(x, y) for x, y in p), max(HI.divide(x, y) for x, y in p))

    def __pow__(a, n):
        if n < 0:
            return I(1) / a ** (-n)
        x = I(1)
        for _ in range(n):
            x = x * a
        return x

    __radd__, __rmul__ = __add__, __mul__

    def __rsub__(a, b):
        return I(b) - a

    def __rtruediv__(a, b):
        return I(b) / a


def exp(x):
    x = I(x)
    return I(LO.next_minus(LO.exp(x.l)), HI.next_plus(HI.exp(x.r)))


def ln(x):
    x = I(x)
    return I(LO.next_minus(LO.ln(x.l)), HI.next_plus(HI.ln(x.r)))


def ten(x):
    return exp(I(x) * ln(10))


def log10(x):
    return ln(x) / ln(10)


def mx(*a):
    a = [I(x) for x in a]
    return I(max(x.l for x in a), max(x.r for x in a))


def mn(*a):
    a = [I(x) for x in a]
    return I(min(x.l for x in a), min(x.r for x in a))


def geo(q, n=None):
    """1 + q + q^2 + ... (n terms, or the infinite sum)."""
    if n is None:
        return 1 / (1 - I(q))
    s, p = I(0), I(1)
    for _ in range(n):
        s, p = s + p, p * q
    return s


def steps(big, base):
    """Smallest k such that base^k >= big, for the largest base and the smallest big."""
    k, p = 0, I(1)
    while p.r < I(big).l:
        p, k = p * I(base).r, k + 1
    return k


# ----------------------------------------------------------------------------------------------------------------- the facts
# name: (value, where it is stated, regular expression in the log or None, how the value follows from the number in the log)
#   'ub' the log gives an upper bound that must be <= value; 'lb' a lower bound that must be >= value; 'eq' equal;
#   'near' equal after rounding to the digits of the value; 'ln-..' the log gives the logarithm
N = r"(-?[\d.]+(?:e-?\d+)?)"
FACTS = {
    # chosen constants
    "H": ("1e-39", "Table 1", r"H=" + N + ",", "eq"),
    "w": ("1e-6", "Table 1", None, None),
    "rho": ("1e-2", "Table 1", r"rho=" + N + ":", "eq"),
    "eta": ("1e-7", "Table 1", None, None),
    "mu0": ("1e-4", "Table 1", r"\(cone " + N + r"\)", "eq"),
    "h0": ("1e-48", "Table 1", None, None),
    "C": ("-6.738713871714", "Section 3.1", None, None),
    "rZ": ("0.1", "Section 3.1", r"zone \|y-C\|<" + N + ":", "eq"),
    "rZ1": ("0.101", "Section 3.1", r"distances in \[H," + N + r"\]", "eq"),
    "ylo": ("-10.58", "Section 3.1", r"image in \[" + N + ",", "lb"),
    "yhi": ("-3.08", "Section 3.1", r"image in \[-[\d.]+," + N + r"\]", "ub"),
    "k0": ("2.5", "curvature, (F2)", r"\(k0 " + N + r"\)", "eq"),
    "karr": ("6e-3", "curvature at an arrival, (F1)", None, None),
    # F1
    "Amax": ("2.66", "F1", r"\|a\|<=" + N, "ub"),
    "bmax": ("3.05", "F1", r"\|a\|<=[\d.]+ b in \[[\d.]+," + N + r"\]", "ub"),
    "albe": ("7.5e-7", "F1", r"\|U_u\|<=" + N, "ub"),
    "detmin": ("1e-17", "F1", r"log det in \[" + N + ",", "ln-lb"),
    "detmax": ("3.4e-7", "F1", r"log det in \[-[\d.]+," + N + r"\]", "ln-ub"),
    "Pc": ("4.2", "F1", r"\|P_c\|<=" + N, "ub"),
    "D2Y": ("5.08", "F1", r"\(entries " + N + r"\) D2U", "ub"),
    "D2U": ("2.6e-3", "F1", r"D2U<=" + N, "ub"),
    "M2": ("1.87", "F1", r"M2=" + N, "ub"),
    "kmin": ("1.517", "F1", r"kappa in \[" + N + r",[\d.]+\] M2", "lb"),
    "kmax": ("1.676", "F1", r"kappa in \[[\d.]+," + N + r"\] M2", "ub"),
    "GU": ("4.1e-5", "F1", r"slope at age 1 <= " + N, "ub"),
    "bZmin": ("0.52", "F1", r"Y_yy in \[[\d.]+,[\d.]+\] b in \[" + N + ",", "lb"),
    "bZmax": ("0.66", "F1", r"Y_yy in \[[\d.]+,[\d.]+\] b in \[[\d.]+," + N, "ub"),
    "AC": ("6e-5", "F1", r"on y=C: \|A\| <= " + N, "ub"),
    "kCmin": ("1.592", "F1", r"\|y-C\|<=1e-6: kappa in \[" + N, "lb"),
    "kCmax": ("1.611", "F1", r"\|y-C\|<=1e-6: kappa in \[[\d.]+," + N, "ub"),
    "bCmin": ("0.585", "F1", r"\|y-C\|<=1e-6: kappa in \[[\d.]+,[\d.]+\], b in \[" + N, "lb"),
    "bCmax": ("0.586", "F1", r"\|y-C\|<=1e-6: kappa in \[[\d.]+,[\d.]+\], b in \[[\d.]+," + N, "ub"),
    # F2
    "A2": ("5.6e-3", "F2", r"G2 \|A\|>=" + N, "eq"),
    "sl": ("2.3e-6", "F2", r"G2 \|A\|>=[\d.]+: slope <= " + N, "ub"),
    "k1": ("1.79", "F2", r"\), curvature <= " + N, "ub"),
    "slZ": ("5.7e-8", "F2", r"arrival in Z1: slope <= " + N, "ub"),
    "kZ": ("8.8e-5", "F2", r"arrival in Z1: slope <= [^,]+, curvature <= " + N, "ub"),
    "Aout": ("0.156", "F2", r"outside the zone \|A\| >= " + N, "lb"),
    # F3
    "dpre": ("0.38", "F3", r"preimages stay at distance >= " + N, "lb"),
    "Apre": ("0.5", "F3", r"\|A\| >= " + N + " on all preimages", "lb"),
    "tau7": ("-93.35", "F3 (log10)", r"contraction over 7 steps <= " + N, "ub"),
    # F4
    "cellgap": ("7e-5", "F4", r"ends of the cells >= " + N, "lb"),
    "lam": ("1.1501", "F4", None, None),
    "gA": ("1.7575", "F4", r"rate 1.000\): min factor " + N, "lb"),
    "gE": ("0.1358", "F4", r"rate 1.150\): min factor " + N, "lb"),
    "tol": ("1e-12", "F4", None, None),
    # F5
    "yW": ("1e-11", "F5", r"\|y_W - C\| <= " + N, "ub"),
    "amin": ("5.8e-3", "F5", r"\|a_j\| >= " + N, "lb"),
    "dC": ("3.6e-3", "F5", r"critical orbits: distance to C >= " + N, "lb"),
    "D1": ("1", "F5", r"D_j >= " + N + " for j>=1", "lb"),
    "D4": ("3.45", "F5", r"and >= " + N + " for j>=4", "lb"),
    "a1": ("1.57", "F5", r"\|a_1\| >= " + N, "lb"),
    "logD": ("78", "F5 (log10)", r"largest D_j >= 10\^" + N, "lb"),
    "V1": ("1e-14", "F5", r"\|V_1\| <= " + N, "ub"),
    "V2": ("1e-21", "F5", r"\|V_2\| <= " + N, "ub"),
    "V3": ("1e-37", "F5", r"\|V_3\| <= " + N, "ub"),
    "V4": ("1e-52", "F5", r"\|V_4\| <= " + N, "ub"),
    "detZ": ("3.6e-17", "F5", r"det on the zone <= " + N, "ub"),
    "det1": ("3.3e-7", "F5", r"det on the zone <= [^,]+, at age 1 <= " + N, "ub"),
    "det2": ("3.8e-17", "F5", r"at age 2 <= " + N, "ub"),
    "det3": ("1.1e-17", "F5", r"at age 3 <= " + N, "ub"),
    # F6
    "jmax": ("431", "F6(i)", r"have an exit age <= " + N, "ub"),
    "E": ("0.085", "F6(i)", r"distortion exponent E <= " + N, "ub"),
    "xe": ("5.2e-5", "F6(ii)", r"exit displacement >= " + N, "lb"),
    "G": ("43.39", "F6(iii)", r"growth up to the next arrival >= " + N, "lb"),
    "S": ("2.62", "F6(iv)", r"sum of D_i/\(\|a_i\| D_j\) <= " + N, "ub"),
    "dist": ("5.2e4", "F6(iv)", r"distortion of a passage <= " + N, "ub"),
    # F7
    "hfac": ("1.2", "F7", r"with t in \[H," + N + r"H\]", "eq"),
    "dch": ("0.0099", "F7", r"\|y-C\| >= " + N + " afterwards", "lb"),
    "pbox": ("1e-4", "F7", None, None),
    # F8
    "j0": ("264", "F8", r"age j0=" + N, "eq"),
    "logD0": ("48.16", "F8 (log10)", r"log10 D=" + N, "lb"),
    "yj0": ("-7.3552", "F8 (rounded)", r"age j0=\d+, y=" + N, "near"),
    "logs0": ("-49.4", "F8 (log10, rounded: +-0.05)", r"half-length s0=10\^" + N, "near"),
    "qout": ("0.0581", "F8", r"\(extent <= " + N, "ub"),
    "qin": ("0.01", "F8", r"ends X\+- at distance >= " + N, "lb"),
    "E0": ("0.04", "F8", r"log10 D=[\d.]+, half-length s0=10\^[-\d.]+, E=" + N, "ub"),
    "Q0": ("0.4", "F8", r"D_i/D_j0 <= " + N, "ub"),
    "S0": ("0.4", "F8", r"D_i/\(\|a_i\| D_j0\) <= " + N, "ub"),
    # F9
    "kh": ("0.83", "F9", r"with \|h'\| <= " + N, "ub"),
    # F10
    "AA": ("2.39", "F10", r"\|A\| >= " + N + " on A", "lb"),
    "AD": ("1.21", "F10", r"on B, " + N + " on D", "lb"),
    "tAmin": ("1.1e-14", "F10", r"tc=det/\|A\| in \[" + N, "lb"),
    "tAmax": ("3e-10", "F10", r"tc=det/\|A\| in \[[^,]+," + N, "ub"),
    "tBmax": ("1.4e-14", "F10", r"on A, \[[^,]+," + N + r"\] on B", "ub"),
    "tDmin": ("7.2e-18", "F10", r"on B, \[" + N + r",[^\]]+\] on D", "lb"),
    "Fmin": ("3.9e-16", "F10", r"branches over A: in \[" + N, "lb"),
    "Fmax": ("1.31e-14", "F10", r"branches over A: in \[[^,]+," + N, "ub"),
    "LipA": ("8e10", "F10", r"ln tau on A <= " + N, "ub"),
    "ratio": ("6.769e-29", "F10", r"child/gap >= " + N, "lb"),
    "sizeL": ("1.2e-25", "F10", r"leaves over N <= " + N, "ub"),
    "LBlo": ("5.0e-55", "F10", r"spread of C_0 at C in \[" + N, "lb"),
    "LBhi": ("5.3e-55", "F10", r"spread of C_0 at C in \[[^,]+," + N, "ub"),
    # F11
    "vlo": ("-0.6993", "F11", r"SPEED in \[" + N, "lb"),
    "vhi": ("-0.6575", "F11", r"SPEED in \[[^,]+," + N, "ub"),
    "nbox": ("28", "F11", None, None),
    "tail": ("2.9e-6", "F11", r"tail <= " + N, "ub"),
    "extra": ("9e-6", "F11", None, None),
    "form30": ("500", "F11, hypothesis on pi_30", None, None),
    "r530": ("530", "F11", None, None),
    "f13": ("1.3", "F11", None, None),
    "slack": ("1.2e-5", "F11", None, None),
}

ENTRIES = []
QUIET = False


def chk(label, text, value, op, bound, source):
    """Entry `value op bound`. Returns the claimed bound; the later entries use it."""
    v, b = I(value), I(bound)
    ok = {"<": v.r < b.l, "<=": v.r <= b.l, ">": v.l > b.r, ">=": v.l >= b.r}[op]
    ENTRIES.append((label, ok))
    if not (QUIET and ok):
        side = v.r if op[0] == "<" else v.l
        print(f"{'yes' if ok else 'NO '} [{label}] {text}: {side:.5g} {op} {(b.l if op[0] == '<' else b.r):.5g}   {{{source}}}")
    return b


def compare_with_log(path, given):
    text = open(path, encoding="utf-8").read()
    bad = n = 0
    for name, (value, where, regex, kind) in FACTS.items():
        if regex is None:
            continue
        m = re.search(regex, text)
        if not m:
            print(f"LOG: nothing found for {name} ({where})")
            bad += 1
            continue
        found, v = I(m.group(1)), given[name]
        if kind.startswith("ln-"):
            # the log rounds to two decimals
            found, kind = exp(found + I("-0.005", "0.005")), kind[3:]
        ok = {
            "ub": found.r <= v.l,
            "lb": found.l >= v.r,
            "eq": found.l == v.l,
            "near": abs(found.l - v.l) <= Decimal(5).scaleb(v.l.as_tuple().exponent - 1),
        }[kind]
        n += 1
        if not ok:
            print(f"LOG: {name} = {v.l} ({where}) does not follow from the value {m.group(1)} of the log")
            bad += 1
    print(f"log: {n} facts compared, {bad} problems")
    return bad


def budget(F):
    H, w, rho, eta, mu0, h0 = F["H"], F["w"], F["rho"], F["eta"], F["mu0"], F["h0"]
    Amax, bmax, albe, detmin, detmax, D2Y, D2U, M2 = (F[k] for k in "Amax bmax albe detmin detmax D2Y D2U M2".split())
    kmin, kmax, GU, E, xe, S = (F[k] for k in "kmin kmax GU E xe S".split())
    j0, jmax = int(F["j0"].l), int(F["jmax"].l)
    eE = exp(E)

    # ---------------------------------------------------------------------------------------------------- growth, end of (F4)
    c = "F4"
    k135 = chk(c, "constant of the growth outside Z", F["gE"], ">=", "0.135", "F4")
    r115 = chk(c, "rate 1.1501 minus the errors 1e-12", F["lam"] * exp(-F["tol"]), ">=", "1.15", "F4")
    k1757 = chk(
        c, "growth to an arrival for n<=1000, with the errors 1e-12", F["gA"] * exp(-1000 * F["tol"]), ">=", "1.757", "F4"
    )
    chk(c, "the first bound is better for n>1000", k135 * r115**1001, ">=", k1757, "previous entries")

    # ----------------------------------------------------------------------------------------------------------------- le:strip
    c = "le:strip"
    v100 = chk(c, "vertical distance of two curves of the family", 2 * eta * ten(F["tau7"]), "<=", "1e-100", "eta, F3")
    s90 = chk(c, "slopes of v and of the curve through x", mu0 * (1 / F["Apre"]) ** 7 * ten(F["tau7"]), "<=", "1e-90", "cone, F3")
    ddet = (2 * D2Y * albe + (Amax + bmax) * D2U) * (1 + mu0)
    c = "le:logdist"
    L15 = chk(c, "Lipschitz constant of ln det", ddet / detmin, "<=", "1.5e15", "F1")
    curv = M2 + bmax * F["k0"]
    L16 = chk(c, "derivative of ln tau along curves, |A|>=0.156", L15 + curv / F["Aout"], "<=", "1.6e15", "F1, F2")
    c = "le:strip"
    La7 = chk(
        c,
        "Lipschitz constant of ln(psi-phi) after 7 steps",
        L16 * sum((1 / F["Apre"]) ** k for k in range(1, 8)),
        "<=",
        "4.1e17",
        "previous entry, F3",
    )
    s82 = chk(c, "difference of the slopes of two curves of the family", La7 * v100, "<", "1e-82", "previous entries")
    s78 = chk(c, "difference of the slopes", s82 + s90, "<=", "1e-78", "previous entries")

    # ------------------------------------------------------------------------------------------------------------------ le:pass
    c = "le:pass"
    nD = chk(c, "norm of DP", mx(Amax + bmax, 2 * albe), "<=", "5.72", "F1")
    n2 = chk(c, "norm of D^2P", 4 * D2Y, "<=", "21", "F1")
    chk(
        c,
        "the critical orbits are long enough: exit before the largest D_j",
        ten(F["logD"]) * kmin * H**2 / 2 / eE,
        ">",
        rho * Amax,
        "F5, F6",
    )
    chk(c, "no exit at age 1 (j>=2)", F["V1"] * F["rZ1"] + kmax * F["rZ1"] ** 2 / 2, "<=", rho * F["a1"], "F1, F5")
    chk(c, "part of the ordinate in the change of A (factor 1+1e-3)", (2 * mu0 * D2Y + mu0**2 * D2Y) / M2, "<=", "1e-3", "F1")
    chk(
        c,
        "2.1 is twice 1.05, and pays for the change of A in one step",
        1
        / (
            1
            - M2 * rho * I("1.001")
            - bmax * mx(GU / F["a1"], I("2.1") * albe * (1 + mu0) / F["amin"] / F["Aout"])
            - I("1e-13") / F["amin"]
        ),
        "<=",
        "1.05",
        "F1, F5, E recursion",
    )
    # remainder: d_{i+1} <= nD d_i + n2 nD^(i-1) s (V1 + 1.7 s) |V_i|, coefficients of s and s^2
    k17 = chk(c, "norm of G", kmax * (1 + GU), "<=", "1.7", "F1")
    co, V = {1: (I(0), I(0))}, {1: F["V1"], 2: F["V2"], 3: F["V3"]}
    for i in (1, 2, 3):
        f = n2 * nD ** (i - 1) * V[i]
        co[i + 1] = (nD * co[i][0] + f * F["V1"], nD * co[i][1] + f * k17)
    r41 = chk(c, "|R_4|: coefficient of s", co[4][0], "<=", "1e-24", "F5")
    r42 = chk(c, "|R_4|: coefficient of s^2", co[4][1], "<=", "3e-11", "F5")
    s5 = I("1e-5")
    r31 = chk(c, "|R_i|, i<=3: coefficient of s", mx(co[2][0], co[3][0]), "<=", "1e-25", "F5")
    r32 = chk(c, "|R_i|, i<=3: coefficient of s^2", mx(co[2][1], co[3][1]), "<=", "3e-12", "F5")
    tA = chk(c, "tau/|A| on the orbit", detmax / F["A2"] ** 2, "<=", "0.011", "F1, F2")
    bA = chk(c, "b/|A| on the orbit", bmax / F["A2"], "<=", "545", "F1, F2")
    k700 = chk(c, "growth of R after the age 4", (1 + bA * (1 + mu0) * geo(tA)) * eE, "<=", "700", "previous entries, F6(i)")
    q9 = k700 / F["D4"] / kmin
    e9 = chk(c, "|R_i|/(kappa s D_i e^-E), i>=4", q9 * eE * (F["V4"] / H + r41 + r42 * F["rZ1"]), "<=", "1e-9", "F5, F6(i)")
    chk(
        c,
        "integral of |R_i|/(kappa t^2 D_i e^-E/2), i>=4",
        q9 * 2 * eE * (F["V4"] / H + r41 / 2 + r42 * F["rZ1"] / 3),
        "<=",
        e9,
        "F5, F6(i)",
    )
    chk(c, "|R_i|/(kappa s D_i), i<=3, s>=1e-5", (F["V1"] / s5 + r31 + r32 * F["rZ1"]) / kmin / F["D1"], "<=", "7e-10", "F5")
    e29 = chk(
        c,
        "relative error of kappa, kappa' in (b)",
        mx(e9, eE * (2 * F["V1"] / s5 + r31 + r32 * F["rZ1"]) / kmin / F["D1"]),
        "<=",
        "2e-9",
        "F5",
    )
    x3 = chk(c, "|xi_i| for i<=3, t<1e-5", nD**2 * s5 * (F["V1"] + k17 * s5), "<=", "6e-9", "F1, F5")
    chk(c, "so (a) is clear at these ages", x3, "<=", rho * F["amin"], "F5")
    chk(
        c,
        "effect of the remainder on A is less than 1e-13",
        M2 * mx(F["V1"] * F["rZ1"] + r31 * F["rZ1"] ** 2 + r32 * F["rZ1"] ** 3, x3 * 2 * F["V1"] / s5),
        "<=",
        "1e-13",
        "E recursion of F6",
    )
    Dt2 = chk(c, "D_j t^2 up to the exit age", 2 * rho * Amax**2 * eE / kmin, "<=", "0.11", "F1, F6(i)")
    k168 = chk(c, "slope of A in Z", kmax, "<=", "1.68", "F1")
    k983 = chk(c, "factor 1-1.68 rho", 1 - k168 * rho, ">=", "0.983", "previous entry")
    d35 = chk(c, "|y(x_i)-C| for c_i in Z", k983 * F["dC"] - rho * F["AC"], ">", "3.5e-3", "F1, F5")
    chk(c, "|y(x_i)-C| for c_i outside Z", F["rZ"] - rho * Amax, ">", d35, "F1")
    b68 = chk(c, "effect of the slopes on A in Z1", (mu0 + F["sl"]) * F["bZmax"], "<=", "6.8e-5", "F1, F2")
    f188 = chk(c, "relative effect of the displacement on A", M2 * rho * (1 + I("1e-3")), "<=", "0.0188", "F1")
    chk(c, "|A| at x_i in Z1", F["amin"] * (1 - f188) - b68, ">", F["A2"], "F5")
    chk(c, "|A| outside Z", F["Aout"], ">", F["A2"], "F2")
    chk(c, "slope of T_1 for t>=1e-5", (GU * s5 * kmin + F["V1"]) / (s5 * kmin - F["V1"]), "<=", GU + I("1e-8"), "F1, F5")
    chk(c, "slope of T_4 for t<1e-5", (F["sl"] + 2 * e9) / (1 - 2 * e9), "<=", GU + I("1e-8"), "F2")
    chk(c, "these slopes are in the cone", GU + I("1e-8"), "<=", mu0, "Table 1")
    chk(c, "7e-5 from Z is in a rectangle that meets Z", "7e-5", "<=", F["cellgap"], "F4")
    k43 = chk(
        c,
        "(d) growth from an arrival, with the errors 2e-9 and 1e-12",
        F["G"] * (1 - e29) * (1 - I("1e-9")),
        ">=",
        "43",
        "F6(iii)",
    )
    e27 = chk(c, "(e) second component of D^2P(T,T)/T^2", D2U * (1 + mu0) ** 2 + M2 * F["sl"], "<=", "2.7e-3", "F1")
    k188 = chk(c, "(e) first component", M2 * (1 + 2 * e29), "<=", "1.88", "F1")
    k44 = chk(c, "(e) constant 4.4", k188 + k700 * e27, "<=", "4.4", "previous entries")
    l3 = chk(c, "|B_j|", 30 * w, "<=", "3e-5", "hypothesis of (e)")
    k42 = chk(c, "(e) displacement on B divided by its lower bound", 1 - l3 / xe, ">=", "0.42", "F6(ii)")
    seg = F["bZmax"] * eE * (1 + k700 * detmax)
    chk(c, "vertical segment at the end of the path: effect on xi_i, divided by D_i", seg * v100, "<=", "1e-97", "le:strip")
    # sum over k<i of |D^2P(T_k, delta_k)| D_i/D_{k+1} e^2E, with |T_k| <= kmax t D_k e^E, |delta_k| <= seg 1e-100 D_k, D_i <= Dt2/t^2
    m60 = chk(
        c,
        "the same and the difference of slopes on T_i, divided by D_i",
        seg * s78 + (D2Y * (1 + mu0) ** 2 + k700 * e27) * seg * v100 * kmax * eE * S * Dt2 / H,
        "<=",
        "1e-60",
        "le:strip, F6(iv)",
    )
    chk(c, "this is negligible: relative effect on T_i", m60 / (kmin * H / eE), "<=", "1e-20", "Table 1")
    small = sum(n2 * (nD ** (i - 1) * (F["V1"] + k17 * s5)) ** 2 * nD ** (3 - i) for i in (1, 2, 3)) * k700 / F["D4"]
    s23 = chk(c, "(e) terms with i<=3, s<1e-5, divided by D_j", small, "<=", "2e-3", "F1, F5")
    k17e = chk(
        c, "(e) constant 1.7 of the first contribution", eE**4 / (2 * k42) * (1 + s23 / kmin) * (1 + 4 * e29), "<", "1.7", "F6(i)"
    )
    chk(c, "(e) it is smaller than the first term of F6(iv)", k17e, "<=", "2.2", "F6(iv)")
    k74 = chk(c, "(e) constant 7.4 of the second contribution", k44 * eE**6 * (1 + 4 * e29), "<", "7.4", "F6(i)")
    chk(c, "(e) M_2+2.5b^+ > 9, with M_2>=1.8 and b^+>=3", I("1.8") + I("2.5") * 3, ">", "9", "F6")
    chk(c, "(e) it is smaller than the second term of F6(iv)", k74 * (1 + mu0), "<=", "9", "F6(iv)")
    a7 = chk(c, "D_i/D_j before the exit", S * Amax, "<", "7", "F1, F6(iv)")
    k83 = chk(c, "(e) |T_i|/|T_j|", a7 * eE**2 * (1 + 2 * e29), "<=", "8.3", "previous entry, F6(i)")

    # ----------------------------------------------------------------------------------------------------- definition of arrivals
    c = "ss:free"
    chk(c, "an arc that meets Z is in Z1", F["rZ"] + l3, "<=", F["rZ1"], "|B_m|<=3e-5")
    chk(c, "depth of a point of Z1", F["rZ1"] + F["yW"], "<=", F["rZ1"] + I("1e-10"), "F5")
    chk(c, "|y-C|<3.5e-3 is in Z", d35, "<", F["rZ"], "Section 3.1")

    # ------------------------------------------------------------------------------------------------------------------ le:cone
    c = "le:cone"
    d22 = chk(c, "displacement at the age j for all points", xe - l3, ">=", "2.2e-5", "F6(ii)")
    t24 = chk(c, "t^2 D_j", 2 * d22 / (kmax * eE), ">=", "2.4e-5", "le:pass(b)")
    X1a = chk(c, "|chi_1|: constant term", 2 * F["V1"] * kmax * (1 + GU), "<=", "4e-14", "F1, F5")
    X1b = chk(c, "|chi_1|: coefficient of t", 2 * GU * kmax**2, "<=", "2.4e-4", "F1")
    k72 = chk(c, "curvature at age 1, t>=1e-5", (X1a + X1b * s5) / ((kmin * s5 - F["V1"]) ** 3), "<=", "7.2e5", "F1")
    A1 = F["a1"] * (1 - f188) - bmax * (mu0 + F["sl"])
    f7 = chk(c, "det/|A|^3 at age 1", detmax / A1**3, "<=", "1e-7", "F1, F5")
    p1 = chk(c, "contribution of age 1 at age 2", k72 * f7, "<", "0.1", "previous entries")
    chk(c, "curvature at age 2", p1 + F["k1"], "<=", F["k0"], "F2")
    D24 = chk(c, "D_j for t<1e-5", t24 / s5**2, ">=", "2.4e5", "previous entries")
    j14 = chk(c, "exit age for t<1e-5", 1 + steps(D24, Amax), ">=", "14", "F1")
    chk(c, "ages >= j-7 are >= 4", j14 - 7, ">=", "4", "previous entry")
    t9 = chk(c, "t^2 D_i at the ages j-1, j", t24 / Amax, ">=", "9e-6", "F1")
    k139 = chk(c, "|T_i| = 1.39 t D_i", kmin / eE * (1 - e29), ">=", "1.39", "le:pass(b)")
    chk(c, "|T_i|^3 at the ages j-1, j", (k139 * t9 / s5) ** 3, ">", "1", "previous entries")
    m20 = chk(
        c,
        "terms of chi_i from the ages 0,1,2,3",
        (X1a + X1b * s5) * detmax ** (int(j14.l) - 2)
        + sum(
            2 * (nD**i * (F["V1"] + k17 * s5)) * n2 * (nD ** (i - 1) * (F["V1"] + k17 * s5)) ** 2 * detmax ** (int(j14.l) - 2 - i)
            for i in (1, 2, 3)
        ),
        "<=",
        "1e-20",
        "F1, F5",
    )
    chk(c, "curvature at the ages j-1, j", F["k1"] + m20, "<=", F["k0"], "F2")
    chk(c, "the word is constant: no return to Z in 7 steps", F["dpre"], ">", F["rZ1"], "F3")
    chk(c, "curvature at an arrival", F["kZ"], "<=", F["karr"], "F2")

    # ----------------------------------------------------------------------------------------------------------- le:edge, le:hole
    c = "le:edge"
    chk(c, "the graph of h is in I_m", F["kh"] * 2 * eta, "<=", F["pbox"], "F7, F9")
    chk(c, "distance from C before the age j", d35, ">=", 2 * w, "le:pass(a)")
    chk(c, "distance from C later", F["dch"], ">=", 2 * w, "F7")
    chk(c, "the edges are in |y-C|<2w", F["hfac"] * H + F["yW"], "<", 2 * w, "F5, F7")
    chk(
        c,
        "the interval I of F7 is not empty: quotient of its ends",
        F["kCmin"] * F["hfac"] ** 2 / F["kCmax"] / eE**2,
        ">",
        "1",
        "F1, F7",
    )
    c = "ss:holes"
    k15s = chk(c, "|X^+- - c_1|/s_0", F["qin"] * exp(-2 * F["E0"]) / F["qout"], ">=", "0.15", "F8")
    chk(c, "at time j_0 the image of S does not meet Z", F["C"] - F["yj0"] - F["qout"] - I("1e-4"), ">", F["rZ"], "F8")
    c = "le:hole"
    chk(c, "depth less than H implies |y-C|<w", H + F["yW"], "<", w, "F5")
    k241 = 2 * F["hfac"] * (1 + F["slZ"])
    k241 = chk(c, "length of a hole divided by H", k241, "<=", "2.41", "le:edge")
    chk(c, "length of the neighbour", 2 * w - F["yW"] - F["hfac"] * H, ">=", w, "F5")

    # ----------------------------------------------------------------------------------------------------------------- le:dense
    c = "le:dense"
    p39 = chk(c, "|T_i|/|T_m| at the ages >=4", kmin * H * F["D4"] / eE * (1 - e29), ">=", "4e-39", "le:pass(b), F5")
    chk(c, "at the ages 1,2,3 for depths >= 1e-5", kmin * s5 * F["D1"] / eE * (1 - e29), ">=", p39, "le:pass(b), F5")
    Dj = 2 * xe / (kmax * eE * (1 + e29)) / s5**2
    chk(c, "exit age of a point of depth < 1e-5", 1 + steps(Dj, Amax), ">=", "15", "F1, F6(ii)")
    chk(c, "length of the projection of the strip", F["yhi"] - F["ylo"], "<=", "7.5", "Section 3.1")
    chk(c, "growth between two arrivals", k43, ">", "1", "le:pass(d)")

    # ------------------------------------------------------------------------------------------------------------------ le:dist
    c = "le:dist"
    w101 = chk(c, "length of W at time n", w + k241 * H, "<=", I("1.01") * w, "le:hole")
    chk(c, "at an arrival B_m is in rectangles that meet Z", l3, "<=", F["cellgap"], "F4")
    chk(c, "depth of the points of Z1 outside Z", F["rZ"] - F["yW"], ">", "0.09", "F5")
    k75 = chk(c, "inverse of 0.135", 1 / k135, "<=", "7.5", "F4")
    k61 = chk(c, "variation of ln|A| outside Z divided by the length", curv / F["Aout"], "<", "61", "F1, F2")
    total, q, k = I(0), I(1), 0
    while k < 400:
        k += 1
        q = q / r115
        total = total + mn(1 / k1757, k75 * q)
    total = total + k75 * q * geo(1 / r115)
    k16 = chk(c, "sum of the lengths before an arrival", total, "<", "16", "F4")
    k3 = chk(c, "variation outside passages", k61 * k16, "<=", "1e3", "previous entries")
    v54 = chk(c, "variation between two arrivals", (F["dist"] + k3) * w101, "<=", "0.054", "F6(iv)")
    k40 = chk(c, "growth of all points between two arrivals", k43 * exp(-v54), ">", "40", "F6(iii)")
    v55 = chk(c, "total variation after j_0", (F["dist"] + k3) * w101 * geo(1 / k40), "<", "0.055", "previous entries")
    v3 = chk(c, "variation up to j_0", k44 * exp(4 * F["E0"]) * F["S0"] * w101, "<", "1e-3", "F8")
    v6 = chk(c, "total variation", v55 + v3, "<=", "0.06", "previous entries")
    chk(c, "lengths before j_0", F["Q0"] * exp(2 * F["E0"]), "<=", "1", "F8")
    f18 = chk(c, "|T_1| at depths < 1e-5", F["V1"] + k17 * s5, "<=", "1.8e-5", "F1, F5")
    chk(c, "|T_i| at the ages 1,2,3 and depths < 1e-5", nD**2 * f18, "<", "1", "F1")
    l1 = chk(c, "all lengths (arc divided at the depth 1e-5)", (k83 * I("1.01") + 1) * w101, "<", "1.01e-5", "le:pass(e)")
    chk(c, "this is better than the assumption", l1, "<", l3, "previous entries")
    NN = chk(c, "N", exp(-v6) * w / (k241 * H), ">", "3.8e32", "previous entries")

    # ------------------------------------------------------------------------------------------------------- le:grow (eq:h)
    c = "le:grow"
    h96 = chk(c, "|h_i| for i<=j_0", F["D1"] * exp(-F["E0"]), ">=", "0.96", "F5, F8")
    h48 = chk(c, "|h| at the first arrival after j_0", ten(F["logD0"]) * exp(-F["E0"]) * k1757, ">=", "2.4e48", "F4, F8")
    p48 = chk(c, "|h_i|/|h_m| at the ages >=4", kmin * H * F["D4"] / eE * (1 - I("1e-9")), ">", "4.8e-39", "le:pass(b), F5")
    chk(c, "|T_j| t/|xi_j| at the exit age", 2 * kmin / kmax / eE**2 * (1 - 2 * e29), ">=", "1", "le:pass(b)")
    p5 = chk(c, "|h_j|/|h_m| at the exit age", xe / F["rZ1"] * (1 - e29) / 1, ">=", "5e-4", "F6(ii)")
    h10 = chk(
        c, "|h_i| for i>j_0", h48 * mn(p48, p5 * k135, kmin * s5 * F["D1"] / eE * (1 - e29)), ">=", "1e10", "previous entries"
    )
    chk(c, "|h_i| for i>j_0 before the first arrival", ten(F["logD0"]) * exp(-F["E0"]) * k135, ">=", h10, "F4, F8")
    t4 = chk(c, "tau_i where |A|>=5.6e-3", detmax / F["A2"], "<", "1e-4", "F1")
    chk(c, "tau_i at an arrival of depth >= 1e-5", F["detZ"] / (kmin * s5 / eE * (1 - e29)), "<=", t4, "F5")
    chk(c, "ages 1,2,3 are at distance <1e-6 from c_i", x3 + v100, "<=", "1e-6", "le:pass")
    d56 = chk(
        c, "product of the four determinants of a step P^4", F["detZ"] * F["det1"] * F["det2"] * F["det3"], "<", "1e-56", "F5"
    )
    chk(c, "tau_i of a step P^4", d56 / p48, "<=", t4, "previous entries")

    # ------------------------------------------------------------------------------------------------- eq:omega, eq:v, le:ell
    c = "eq:omega"
    b4 = nD**4
    o0 = bmax / h96 * geo(t4) + b4 / h10 * geo(t4)
    n10 = chk(c, "norm of omega_i, i<=j_0", o0 + (1 + o0 * mu0) / h96, "<=", "10", "le:grow")
    n6 = chk(c, "norm of omega_i, i>j_0", b4 / h10 * geo(t4) + 2 / h10, "<=", "1e-6", "le:grow")
    c = "le:ell"
    k20 = chk(c, "factor in the distance of the orbits", 2 * n10, "<=", "20", "eq:v")
    k200 = chk(c, "additional factor at the ages 1,2,3", nD**3, "<", "200", "le:pass")
    k4000 = chk("def E'", "factor 4000", k20 * k200, "<=", "4000", "previous entries")
    chk(c, "distance for i>j_0 (log10)", log10(k4000 * h0) + j0 * log10(detmax), "<", "-1700", "F1, F8")
    chk(
        c,
        "relative change of the factors A along the leaf, i<=j_0",
        2 * n2 * k20 * h0 * geo(detmax) / F["amin"] * (1 + bA),
        "<",
        "1e-30",
        "F1",
    )
    chk(
        c,
        "relative change for i>j_0 (log10), with |A|>=1e-39",
        log10(k4000 * h0) + j0 * log10(detmax) + log10(I("1e3") / H**2),
        "<",
        "-30",
        "Table 1",
    )
    d2 = {1: n2}
    for k in (1, 2, 3):
        d2[k + 1] = n2 * nD ** (2 * k) + nD * d2[k]
    n23 = chk("le:M", "norm of D^2(P^3)", d2[3], "<=", "3e4", "F1")
    n24 = chk(c, "norm of D^2(P^4)", d2[4], "<=", "1e6", "F1")
    k104 = chk(
        c,
        "derivative of ln|h_n| along the leaf (eq:lnh)",
        2 * n10**2 * n2 * geo(nD * detmax) + 2 * n24 * n10**2 * (nD * detmax) ** (j0 - 1) * geo(nD**4 * detmax),
        "<=",
        "1e4",
        "eq:omega",
    )
    v43 = chk(c, "variation of ln|h_n| on the leaf", k104 * 2 * h0, "<", "1e-43", "Table 1")

    # ---------------------------------------------------------------------------------------------------------- eq:sigma, le:lip
    c = "eq:sigma"
    c4 = chk(c, "|t_k|/(3.4e-7)^(k-1), k<=j_0", bmax / h96**2 * (1 + I("1e-20")), "<=", "4", "le:grow")
    chk(c, "the same for the later steps", b4 / h10**2, "<=", c4, "le:grow")
    c = "le:lip"
    s0 = ten(F["logs0"] + I("-0.05", "0.05"))
    d45 = chk(c, "distance of the points of E'_n from c_1", k4000 * h0 + s0 + h0, "<", "5e-45", "F8")
    d44 = chk(c, "delta", 2 * d45, "<=", "1e-44", "previous entry")
    M0 = 1 + steps(I("1e-6") / d44, nD)
    M = chk(c, "time M", M0, ">=", "50", "F1")
    m = int(M.l)
    chk(c, "sum of the late terms, divided by the first one", c4 * geo(detmax), "<=", "8", "eq:sigma")
    chk(
        c,
        "late terms divided by delta (log10)",
        log10(16) + (m - 5) * log10(detmax) + 6 + m * log10(nD),
        "<",
        "-100",
        "previous entries",
    )
    chk(c, "the ratio decreases with M", detmax * nD, "<", "1", "F1")
    f4 = chk(c, "factor of a step P^4 at depths >= 1e-5", kmin * s5 * F["D4"] / eE * (1 - e29), ">=", "4e-5", "le:pass(b), F5")
    d35p = chk(c, "product of the four determinants of this step", F["detZ"] * detmax**3, "<", "1e-35", "F1, F5")
    chk(c, "tau_i of this step", d35p / f4, "<=", t4, "previous entries")
    k240 = chk(c, "derivative of det DP", 2 * ddet, "<=", "240", "F1")
    chk(c, "error of |h_k|, k=2 (recursion 21 k 5.72^2k)", n2 * nD**0, "<=", n2 * 2 * nD**4, "F1")
    chk(
        c,
        "the recursion: 5.72 k 5.72^2k + 5.72^(2k-2) <= (k+1) 5.72^(2k+2), at k=2",
        nD * 2 * nD**4 + nD**2,
        "<=",
        3 * nD**6,
        "F1",
    )
    chk(c, "k=1: difference of the terms t_1 divided by delta", 2 * D2Y / h96**2 + bmax * n2 / h96**3, "<=", "1e3", "le:grow")
    tot = I("1e3")
    for k in range(2, m):
        lhs = (
            k240 * k * detmax ** (k - 2) * nD**k * bmax / h96**2
            + detmax ** (k - 1) * 2 * D2Y * nD ** (k - 1) / h96**2
            + detmax ** (k - 1) * bmax * n2 * (k * nD ** (2 * k) + (k + 1) * nD ** (2 * k + 2)) / h96**3
        )
        rhs = I("2e4") * k**2 * (nD**4 * detmax) ** (k - 2)
        if k <= 4:
            chk(c, f"k={k}: difference of the terms t_k divided by delta", lhs, "<=", rhs, "le:grow")
        else:
            assert lhs.r <= rhs.l
        tot = tot + rhs
    tot = tot + I("2e4") * 4 * m**2 * (2 * nD**4 * detmax) ** (m - 2) * geo(2 * nD**4 * detmax)
    L6 = chk(c, "Lipschitz constant of sigma", tot + 1, "<", "1e6", "previous entries")

    # ---------------------------------------------------------------------------------------------------------------- le:stable
    c = "le:stable"
    chk(c, "|sigma_n - sigma_m| divided by (3.4e-7)^(n-1)", 2 * c4 * geo(detmax), "<=", I(8) * (1 + I("1e-6")), "eq:sigma")
    chk(c, "|g'|", n10, "<=", "10", "eq:omega")
    g40 = chk(c, "exponent in Gronwall's lemma", L6 * 2 * h0, "<=", "1e-40", "le:lip")
    chk(c, "speed on the leaf at time l>=2 (at l=2)", k4000 * detmax, "<=", k20 * nD, "eq:v")
    g2 = chk(c, "|g''|", k20 * L6, "<=", "1e8", "le:lip")
    chk(c, "width factor of the curves l_q", v43 * (1 + v43), "<=", g40, "le:ell")
    U19 = chk(c, "length of a hole times sup|h_n|, divided by H", 2 * (1 - v43), ">=", "1.9", "le:edge")
    k1000 = chk(
        c,
        "distance of l_e and g_e divided by |U| (log10)",
        log10(4 * k104 * h0 * (1 + g40) / (U19 * H)) + j0 * log10(detmax),
        "<",
        "-1000",
        "previous entries",
    )
    u101 = chk(c, "(c) upper factor", 1 + 3 * g40 + 2 * ten(k1000), "<=", "1.01", "previous entries")
    u99 = chk(c, "(c) lower factor", 1 - 3 * g40 - 2 * ten(k1000), ">=", "0.99", "previous entries")
    c = "pr:thick"
    N2 = chk(c, "N'", u99 * NN / u101, ">=", "3.7e32", "le:dist, le:stable")

    # ------------------------------------------------------------------------------------------------------------------ le:thin
    c = "le:thin"
    AA, AD, tA0 = F["AA"], F["AD"], F["tAmin"]
    d6 = chk(c, "distance of the two points of A_0", 2 * F["Fmax"] * (1 + bmax / AA * (1 + mu0)), "<", "6e-14", "F1, F10")
    s6 = chk(c, "effect of the slopes on ln tau", 2 * F["sl"] * bmax / AA, "<=", "6e-6", "F1, F2, F10")
    chk(c, "quotient of the two factors tau, above", exp(F["LipA"] * d6 + s6), "<=", "1.005", "F10")
    chk(c, "quotient of the two factors tau, below", exp(-(F["LipA"] * d6 + s6)), ">=", "0.995", "F10")
    dA = chk(c, "variation of the abscissa y' over A_0", F["Fmax"] * bmax / AA * (1 + mu0), "<=", "1.7e-14", "F1, F10")
    q12 = chk(c, "delta'/delta over A_0", 2 * F["sl"] / F["Fmin"], "<=", "1.2e10", "F2, F10")
    dF = chk(c, "effect of this variation on ln F", q12 * dA, "<=", "2.1e-4", "previous entries")
    r68 = chk(c, "child/gap at the first node", F["ratio"] * exp(-4 * s6 - dF), ">=", "6.76e-29", "F10")
    L9 = chk(c, "Lipschitz constant L over A_0", F["LipA"] * (1 + mu0) + F["k0"] * bmax / AA, "<=", "9e10", "F1, F10")
    q15 = chk(c, "delta'/delta over N_0", (q12 + L9) / AA, "<=", "1e15", "previous entries")
    q16 = chk(c, "Lipschitz constant of ln(psi-phi)", q15 + (L15 + curv / AD) * geo(1 / AD), "<", "1e16", "F1, F10")
    d25 = chk(
        c, "distance of the points of the same image abscissa", F["sizeL"] * (1 + bmax / AD * (1 + mu0)), "<=", "5e-25", "F1, F10"
    )
    s24 = chk(c, "change of the slope along a leaf", F["k0"] * F["sizeL"] * bmax / AD * (1 + mu0), "<=", "3e-24", "F2, F10")
    lt16 = chk(c, "Lipschitz constant of ln tau", ddet / detmin + 2 * D2Y * (1 + mu0) / AD, "<=", "1e16", "F1")
    s2e = chk(c, "difference of the slopes", q16 * F["sizeL"] + s24, "<", "2e-9", "previous entries")
    k6 = chk(c, "quotient of two factors, first step", lt16 * d25 + bmax / AD * (s2e), "<=", "2e-8", "previous entries")
    f9 = chk(c, "factor of the distances at the next steps", mx(F["tAmax"], F["tBmax"]) * (1 + k6), "<", "1e-9", "F10")
    e5 = chk(c, "change of the abscissa in the gap and in the child", q16 * d25, "<=", "5e-9", "previous entries")
    e4 = chk(c, "total change of the quotient", 2 * (k6 + e5) * geo(f9), "<", "1e-7", "previous entries")
    r67 = chk(c, "child/gap at all nodes", r68 * (1 - e4), ">=", "6.7e-29", "previous entries")

    # -------------------------------------------------------------------------------------------------------------------- le:M
    c = "le:M"
    d54 = chk(c, "distance of the leaves of L_B from c^", F["LBhi"] + v100, "<=", "5.4e-55", "le:strip, le:thin")
    tt = I("1e-35")
    m60 = chk(c, "|U(q)-u(c_1)| at t=0", albe * d54, "<=", "1e-60", "F1")
    chk(c, "U(q) is in Y", 2 * (F["V1"] * tt + m60 + kmax * GU * tt**2), "<=", h0, "F1, F5")
    ds = chk(c, "slopes of phi and phi_p at y_*", q16 * d54, "<", "6e-39", "le:thin")
    k4 = chk(c, "|T_1(0)-V_1|, first component", F["bCmax"] * (ds + s78) + n2 * d54 * 2, "<=", "4e-39", "F1")
    k41 = chk(c, "|T_1(0)-V_1|, second component", albe * (ds + s78) + 4 * D2U * d54, "<=", "1e-44", "F1")
    g7 = chk(c, "|second component of the derivative of T_1|", GU * F["kCmax"], "<=", "7e-5", "F1")
    u14 = chk(c, "|T_1^u|", F["V1"] + k41 + g7 * tt, "<=", "2e-14", "F5")
    low = chk(c, "Delta'' from below", F["kCmin"] - 10 * g7 - g2 * u14**2, ">=", "1.58", "F1, le:stable")
    upp = chk(c, "Delta'' from above", F["kCmax"] + 10 * g7 + g2 * u14**2, "<=", "1.62", "F1, le:stable")
    chk(c, "the points of the strip of S are at distance <= 2 s_0 from c_1", s0 + 20 * m60, "<=", 2 * s0.l, "F8")
    o50 = chk(c, "|omega_1(V_1)|", n10 * (F["V4"] + n23 * 2 * s0 * F["V1"]), "<", "1e-50", "F5, eq:omega")
    d5 = chk(c, "|Delta'(0)|", k4 + n10 * k41 + o50, "<", "5e-39", "previous entries")
    t36 = chk(c, "|t*|", d5 / low, "<", "4e-39", "previous entries")
    chk(c, "the minimum is an interior point", t36, "<", tt, "eq:M")
    th0 = chk(c, "theta from below", F["bCmin"] - 10 * albe, ">=", "0.58", "F1")
    chk(c, "theta from above", F["bCmax"] + 10 * albe, "<=", "0.59", "F1")
    chk(c, "|S|", 2 * s0, "<", "1e-49", "F8")
    chk(
        c,
        "variation of b-g'beta",
        n2 * 4 * tt + albe * (4 * n2 * tt + g2 * 4 * (F["V1"] * tt + m60)) + albe * L6 * 2 * s0,
        "<",
        "1e-20",
        "le:lip, le:stable",
    )
    e10 = chk(c, "relative error in (b)", 2 * q16 * tt + 2 * I("1e-20") / th0, "<=", "1e-10", "le:thin")
    m70 = chk(c, "Delta(0)-Delta(t*)", upp / 2 * t36**2, "<", "1e-70", "previous entries")
    y55 = chk(c, "|Y(q)-y(c_1)| at t=0", F["bCmax"] * d54 * (1 + I("1e-9")), "<=", "4e-55", "F1")
    z55 = chk(c, "error of M = y(c_1)-y(s)", y55 + 10 * m60 + m70, "<=", "5e-55", "previous entries")
    s51 = chk(c, "|y(X^+-)-y(c_1)|", k15s * s0, ">", "1e-51", "F8")
    chk(c, "(c) the signs", s51, ">", z55, "previous entries")

    # ------------------------------------------------------------------------------------------------------------------ pr:tang
    c = "pr:tang"
    m28 = chk(c, "Step 1: width of the noses", th0 * F["LBlo"] * (1 - e10), ">=", "2.8e-55", "le:M, le:thin")
    u27 = chk(c, "Step 1: |U|", m28 / u101, ">", "2.7e-55", "le:stable(c)")
    g48 = chk(c, "growth from time 1 to an arrival after j_0", h48, ">=", "1e48", "le:grow")
    u86 = chk(c, "|U|", k241 * H / g48, "<", "1e-86", "le:hole")
    chk(c, "the contradiction in Step 1", u27, ">", u86, "previous entries")
    N3 = chk(c, "gap/child from the thick set", N2 * (1 - e10) ** 2 / (1 + e10) ** 2, ">=", "3.6e32", "pr:thick, le:M")
    n28 = chk(c, "gap/child from the thin set", 1 / r67, "<=", "1.5e28", "le:thin")
    chk(c, "the contradiction in Step 3", N3, ">", n28, "previous entries")

    # ----------------------------------------------------------------------------------------------------------------- le:speed
    c = "le:speed"
    x1 = chk(
        c, "|z-c_1| (U changes by |T_1^u| t*, Y by 10 times this)", I("1e-60") + y55 + m60 + 11 * u14 * t36, "<=", "1e-48", "le:M"
    )
    chk(c, "|x_n-c_n| for n<=29", nD**28 * x1, "<=", "1e-9", "F1, F11")
    # omega_i(0,1) = main part (steps k<j_0) + rest (steps k>=j_0)
    bAz = chk(
        c,
        "b/|A| at the times < j_0: b<=0.66 in Z1, |A|>=0.156 outside Z",
        mx(F["bZmax"] / F["A2"], bmax / F["Aout"]),
        "<=",
        "118",
        "F1, F2",
    )
    r120 = chk(c, "|main part of pi_n(0,1)| |h_n|, 30<=n<=j_0", bAz * geo(tA), "<=", "120", "previous entry")
    f1042 = chk(c, "|main part of pi_n(1,0)| D_n", (1 + r120 * F["sl"]) * exp(F["E0"]), "<=", "1.05", "F2, F8")
    chk(c, "this is less than the 1.3 of F11", f1042, "<=", F["f13"], "F11")
    chk(c, "|main part of pi_n(0,1)| D_n / 1.3", r120 * exp(F["E0"]) / F["f13"], "<=", F["r530"], "F8, F11")
    rest = chk(c, "rest of pi_n(0,1), summed over 30<=n<=j_0+1", nD**4 / h10 * geo(t4) * (1 + geo(t4)), "<=", "2.3e-7", "le:grow")
    r6 = chk(c, "contribution of the rest to the speed", rest * (1 + F["sl"]) * F["Pc"], "<=", "1e-6", "F1")
    rest30 = nD**4 / h10 * geo(t4) * t4 ** (j0 - 30) * ten(F["logD"])
    chk(c, "|pi_30(0,1)|/|pi_30(1,0)|", (r120 + rest30) / (1 - (r120 + rest30) * F["sl"]), "<=", F["form30"], "F5, F11")
    c = "le:speed"
    z6 = chk(c, "|pi_0(0,1)|", F["bCmax"] + 10 * albe, "<=", "0.6", "F1")
    chk(c, "|pi_0(1,0)|/|pi_0(0,1)|", F["slZ"], "<=", "1e-7", "F2, F11")
    p58 = chk(c, "sum outside Z", k75 * geo(1 / r115), "<=", "58", "F4")
    p84 = chk(
        c,
        "sum of |pi_n| over one passage and the time outside Z",
        n6 * (jmax - 3 + nD + nD**2 + nD**3 + p58),
        "<=",
        "8e-4",
        "eq:omega, F6(i)",
    )
    chk(
        c, "the same with the terms of the next arrival", n6 * (jmax - 3 + nD + nD**2 + nD**3 + p58 + 2), "<=", "8e-4", "eq:omega"
    )
    p3 = chk(c, "sum of |pi_n| for n>j_0", p84 * geo(1 / I(43)) + n6 * p58, "<=", "1e-3", "le:pass(d)")
    p43 = chk(c, "terms with n>j_0", F["Pc"] * p3, "<=", "4.3e-3", "F1")
    past = z6 * F["tAmax"] * (1 + mu0) * F["Pc"] * geo(F["tBmax"])
    p8 = chk(c, "terms with n<-1", past, "<", "1e-8", "F1, F10")
    chk(c, "rest of the terms 28<n<=j_0 and terms n<-1", r6 + p8, "<=", F["extra"], "F11")
    chk(c, "slack of F11", F["tail"] + F["extra"], "<=", F["slack"], "F11")
    lo = chk(c, "speed from below", F["vlo"] - p43, ">=", "-0.71", "F11")
    hi = chk(c, "speed from above", F["vhi"] + p43, "<=", "-0.64", "F11")
    c = "pr:homo"
    chk(c, "speed of the approximate tangencies, from below", lo, ">", "-0.9", "le:speed")
    chk(c, "speed of the approximate tangencies, from above", hi, "<", "-0.4", "le:speed")

    # ------------------------------------------------------------------------------------------------------------- introduction
    c = "intro"
    chk(c, "product of the thicknesses", r67 * N2, ">", "2e4", "le:thin, pr:thick")
    chk(c, "factors that amplify a change of c: D_j up to the exit (log10)", log10(Dt2 / H**2), "<=", F["logD"], "le:pass")
    chk(c, "w = 1e33 H (Figure 5)", w / H, ">=", "1e33", "Table 1")
    chk(c, "error of a leaf per turn", t4, "<=", "1e-4", "le:grow")
    chk(c, "distortion e^0.06, growth 43", F["G"], ">", "43", "F6(iii)")
    chk(c, "largest exit age: more than 430", jmax, ">", "430", "F6(i)")
    chk(c, "tau >= 1e-18 where |A|>=5.6e-3", detmin / Amax, ">=", "1e-18", "F1")


def main():
    global QUIET
    given, log = {k: I(v[0]) for k, v in FACTS.items()}, None
    for arg in sys.argv[1:]:
        if arg == "quiet":
            QUIET = True
        elif arg.startswith("log="):
            log = arg[4:]
        elif "=" in arg and arg.split("=")[0] in FACTS:
            k, v = arg.split("=")
            given[k] = I(v)
        else:
            print("unknown argument", arg)
            sys.exit(2)
    budget(given)
    false = [lab for lab, ok in ENTRIES if not ok]
    print(
        f"budget: {len(ENTRIES)} inequalities, {len(ENTRIES) - len(false)} true, {len(false)} false"
        + (f" (in {', '.join(sorted(set(false)))})" if false else "")
    )
    bad = compare_with_log(log, given) if log else 0
    sys.exit(1 if false else 2 if bad else 0)


if __name__ == "__main__":
    main()
