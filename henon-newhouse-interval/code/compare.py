"""Reads the outputs of run_all.sh or run_quick.sh and gives the verdict.

usage:  python3 compare.py OUTPUT REFERENCE

1. No box is undecided and no test has failed, in every output. Two programs leave a few cells undecided on one line each;
   they are treated again with thinner bands or with a smaller half-width, and this second run must leave none (LEFT).
2. The numbers printed by the programs satisfy the inequalities (C1) to (C12) of the article (BOUNDS).
3. The tests on orbits found no contradiction, and every negative test (tests/negative_*.txt) was refused.
4. Every output is equal to the output of the same name in REFERENCE. Durations are ignored, and so are the lines that give
   examples of undecided cells, which begin with three spaces and a parenthesis. Negative tests are not compared, because
   some of them are stopped after a fixed time.

Exit code: 0 if everything is certified and equal to the reference; 3 if everything is certified but some numbers differ,
which can happen in the last digits with another library of elementary functions; 1 if something is not certified.
"""

import glob, os, re, sys

OUT, REF = sys.argv[1], sys.argv[2]
N = r"([-+]?\d+(?:\.\d+)?(?:e[-+]?\d+)?)"  # a number
files = sorted(os.path.relpath(p, OUT) for p in glob.glob(os.path.join(OUT, "**", "*.txt"), recursive=True))
text = {f: open(os.path.join(OUT, f)).read() for f in files}
wrong = []


# prints one line of the report, and keeps it if it is a failure
def test(ok, name, info=""):
    if not ok:
        wrong.append(name)
    print(("yes  " if ok else "NO   ") + name + (": " + info if info else ""))


# ---------------------------------------------------------------------------------------------- 1. nothing undecided
ZERO = [
    r"undecided (?:cases = )?(\d+)",
    r"(\d+) undecided",
    r"not certified (\d+)",
    r"(\d+) not certified",
    r"outside the bounds (\d+)",
    r"outside all families: (\d+)",
    r"cells without finite image (\d+)",
    r"failures (\d+)",
    r"violated (\d+)",
    r"faults (\d+)",
    r"and (\d+) where no line fits",
    r"contradictions[^\n;]*? (\d+)\b",
]
# cells that remain on one line, and the run that treats this line again
LEFT = {
    r"c9c11/c9_\d\.txt": (r"^ +\((-0\.06891153422163\d+), .*, 52, 3\)$", "c9c11/c9_one_line.txt"),
    r"c9c11/c10_\d\.txt": (r"^ +\((-0\.00717401657768\d+), .*, 64\.0\)$", "c9c11/c10_one_line.txt"),
}
WORDS = r"^NO |FAILED|FAILURE|NOT CERTIFIED|NOT CLOSED"
negative = [f for f in files if os.path.basename(f).startswith("negative_")]
bad, left = [], []
for f in files:
    if f in negative:
        continue
    n = sum(int(z) for p in ZERO for z in re.findall(p, text[f]))
    if n and not re.search(WORDS, text[f], re.M):
        for p, (line, again) in LEFT.items():
            # the program prints the first cells that remain; all of them must be on the line that is treated again
            samples = re.findall(r"^ +\(.*\)$", text[f], re.M)
            if re.fullmatch(p, f) and again in files and len(samples) == n:
                if all(re.match(line, z) for z in samples):
                    left.append((f, n, again))
                    n = 0
    if n or re.search(WORDS, text[f], re.M):
        bad.append(f)
print("--- undecided boxes and failures")
test(not bad and files, f"nothing undecided in {len(files) - len(negative)} outputs", " ".join(bad))
for f, n, again in left:
    print(f"     {f}: {n} cells on one line, treated again in {again}")

# ------------------------------------------------------------------------------------ 2. the constants of the article
# statement, files, pattern whose groups are numbers, relation, constant of the article
C6 = "c4c6/c6_[ABC]*.txt"
LARGER = "c[45]*/c6_larger_error*.txt"
FAR = "c[45]*/c6_larger_error_far.txt"
BOUNDS = [
    ("(C1) ratio child / gap", "c1/thickness.txt", rf"least lower bound {N}", ">=", 0.00834),
    ("(C2)(1) margin of the cones", "c2c3/c2.txt", rf"min angular margin {N}", ">=", 0.003),
    ("(C2)(2) growth at the arrival", "c2c3/c2.txt", rf"at any earlier time >= {N}", ">=", 1.89),
    ("(C2)(2) slope at the arrival", "c2c3/c2.txt", rf"at the arrival in Z {N}", "<=", 0.16),
    ("(C2)(2) sum of the inverses", "c2c3/c2.txt", rf"sum of the inverses <= {N}", "<=", 22.1),
    ("(C2)(3) curvature during the trip", "c2c3/c2.txt", rf"during the trip {N}, at the arrival 0", "<=", 45.4),
    ("(C2)(3) curvature at the arrival", "c2c3/c2.txt", rf"^curvature .*at the arrival {N}", "<=", 0.1654),
    ("(C2)(3) derivative of the logarithm", "c2c3/c2.txt", rf"^derivative of the log.*at the arrival {N}", "<=", 9.6),
    ("(C2)(4) N_1", "c2c3/norms.txt", rf"N_1<={N}", "<=", 4.1),
    ("(C2)(4) N_k, k<=57", "c2c3/norms.txt", rf"max N_k<={N}", "<=", 1.43e20),
    ("(C2)(4) sum of the N_k, k<=57", "c2c3/norms.txt", rf" sum<={N}", "<=", 2.6e20),
    ("(C2)(4) sum of .3^k N_k", "c2c3/norms.txt", rf"total sum .3\^k N_k <= {N}", "<", 7),
    ("(C2)(4) distance from F(Q) to the edges of Q", "c2c3/margin_q.txt", rf"edges of Q: {N}", ">=", 7e-4),
    ("(C2)(5) |D| outside Z", "c2c3/blocks_v.txt", rf"\|D\| >= {N}", ">=", 0.031),
    ("(C2)(5) steps without arrival", "c4c6/return_time.txt", rf"step {N}: no arrival possible\n*\Z", "==", 7),
    ("(C3)(1) steps", "c2c3/blocks_1*.txt", rf"max step {N}", "<=", 36),
    ("(C3)(1) growth at the exit", "c2c3/blocks_1*.txt", rf"exit: growth >= {N}", ">=", 1.25),
    ("(C3)(1) growth, |D|<=1e-3", "c2c3/blocks_1*.txt", rf"exit: growth >= \S+ \(>= {N}", ">=", 5),
    ("(C3)(1) earlier vectors", "c2c3/blocks_1*.txt", rf"exit: .*domination <= {N}", "<=", 8.7),
    ("(C3)(1) growth at the arrivals", "c2c3/blocks_1*.txt", rf"growth of the abscissa >= {N}", ">=", 2.46),
    ("(C3)(1) growth at the arrivals, |D|<=1e-3", "c2c3/blocks_1*.txt", rf"growth of the abscissa .*?\(>= {N}", ">=", 20),
    ("(C3)(2) steps", "c2c3/blocks_2*.txt", rf"max step {N}", "<=", 53),
    ("(C3)(2) growth at the exit", "c2c3/blocks_2*.txt", rf"exit: growth >= {N}", ">=", 1.25),
    ("(C3)(2) growth, |D|<=1e-3", "c2c3/blocks_2*.txt", rf"\(>= {N} if", ">=", 5),
    ("(C3)(2) earlier vectors", "c2c3/blocks_2*.txt", rf"domination <= {N}", "<=", 4.5),
    ("(C3)(2) growth at the arrivals", "c2c3/blocks_2*.txt", rf"growth of the abscissa >= {N}", ">=", 2.2),
    ("(C3)(2) growth at the arrivals, |D|<=1e-3", "c2c3/blocks_2*.txt", rf"growth of the abscissa .*?\(>= {N}", ">=", 20),
    ("(C3)(3) A, first part", "c2c3/blocks_a*.txt", rf"A: at the arrivals <= {N}", "<=", 80),
    ("(C3)(3) A, second part", "c2c3/blocks_b*.txt", rf"A: at the arrivals <= {N}", "<=", 96),
    ("(C3)(3) A at the next arrival", "c2c3/blocks_[ab]*.txt", rf"next arrival in Z <= {N}", "<=", 60),
    ("dD/dx on a line, from below", "c2c3/blocks_d_0.113*.txt", rf"dD/dx in \[{N},", ">=", -1.067),
    ("dD/dx on a line, from above", "c2c3/blocks_d_0.113*.txt", rf"dD/dx in \[\S+,{N}\]", "<=", -0.933),
    ("(C4)(1) number of lines", "c4c6/c4.txt", rf"{N} kept", "==", 63181),
    ("(C4)(2) error of the second derivative", "c4c6/c4.txt", rf"y'' <= {N}, curvature <= \S+ \(of", "<=", 6.5e-5),
    ("(C4)(2) error of the curvature", "c4c6/c4.txt", rf"curvature <= {N} \(of", "<=", 5.8e-5),
    ("(C4)(2) second derivative up to 3.6e-4", "c4c6/c4_3.6e-4.txt", rf"y'' <= {N}, curvature <= \S+ \(of", "<=", 6.5e-5),
    ("(C4)(2) |k_i'| on the lines", "c4c6/c4.txt", rf"fitted \|y'''\| <= {N}", "<=", 1),
    ("(C4)(2) |k_i'| on the extended lines", "c[59]*/c9_virtual.txt", rf"\|y'''\| <= {N} on the prolon", "<=", 1),
    ("(C4)(2) curvature up to 5.2e-4", "c4c6/c4_long.txt", rf"past included: curvature <= {N}", "<=", 0.113),
    ("(C4)(3) sigma, from below", "c4c6/margins_near.txt", rf"sigma in \[{N}", ">=", 0.287),
    ("(C4)(3) sigma, from above", "c4c6/margins_near.txt", rf"sigma in \[\S+,{N}\]", "<=", 0.439),
    ("(C4)(3) |x|", "c4c6/margins_near.txt", rf"\|x\|<={N}", "<=", 0.0934),
    ("(C4)(3) slope", "c4c6/margins_near.txt", rf"\|m\|<={N}", "<=", 0.171),
    ("(C5) first step", "c5/c5_?.txt", rf"pieces by step {{{N}:", ">=", 22),
    ("(C5) last step", "c5/c5_?.txt", rf"{N}: \d+}}", "<=", 59),
    ("(C5)(1) |D| at the tip", "c5/c5_?.txt", rf"tip at >= {N} from the virtual", ">=", 1.19e-6 * 1.067),
    ("(C5)(1) |D| at X*", "c5/c5_?.txt", rf"X\* at >= {N}", ">=", 1.19e-6 * 1.067),
    ("(C5)(1) distance to the virtual fold", "c5/c5_?.txt", rf"virtual fold at >= {N}", ">=", 1.19e-6),
    ("(C5)(2) position", "c5/gap.txt", rf"vertical distance <= {N}", "<=", 1.1e-21),
    ("(C5)(2) slope", "c5/gap.txt", rf"slopes <= {N}", "<=", 5.7e-16),
    ("(C5)(2) second derivative", "c5/gap.txt", rf"second derivatives <= {N}", "<=", 1.4e-7),
    ("(C5)(2) position, half-hole", "c5/gap_half_hole.txt", rf"vertical distance <= {N}", "<=", 2.6e-24),
    ("(C5)(2) slope, half-hole", "c5/gap_half_hole.txt", rf"slopes <= {N}", "<=", 3e-15),
    ("(C5)(2) second derivative, half-hole", "c5/gap_half_hole.txt", rf"second derivatives <= {N}", "<=", 1.95e-5),
    ("(C5)(2) second derivative, prolongation", "c9c11/c9_virtual.txt", rf"\|y''\| <= {N} and", "<=", 0.1125),
    ("(C5)(3) distance at the start", "c5/gap_image.txt", rf"starts at s <= {N}", "<=", 4.75e-5),
    ("(C5)(3) distance of the image", "c5/gap_image.txt", rf"at least at {N}", ">=", 3.6e-4),
    ("(C5)(3) image of the end zone", "c7/c7_?.txt", rf"end zone in \(3\) <= {N}", "<", 1e-9),
    ("(C5)(4) first step of the list", "c5/young_?.txt", rf"pieces by step {{{N}:", ">=", 22),
    ("(C5)(4) last step of the list", "c5/young_?.txt", rf"{N}: \d+}}", "<=", 37),
    ("(C5)(4) |D| at the tip", "c5/young_bound_?.txt", rf"\|D\| at the tip <= {N}", "<=", 9.4e-4),
    ("(C5)(4) length of the image", "c5/gap_young.txt", rf"length of the image .* to {N}", "<", 6e-8),
    ("(C5)(4) slope", "c5/gap_young.txt", rf"distance .*slopes <= {N}", "<=", 6e-12),
    ("(C5)(4) |2a|", "c5/gap_young.txt", rf"\|2a\| <= {N}", "<=", 1.05e-4),
    ("(C5)(4) third derivative of the prolongation", "c5/gap_young.txt", rf"along the prolongation <= {N}", "<=", 1),
    ("(C5)(4) second derivative at v", "c5/gap_young_half_hole.txt", rf"second derivatives <= {N}", "<=", 1.94e-5),
    ("(C6)(1) steps, d>=2e-8", "c4c6/c6_[AB].txt", rf"exits: .*\(d>=2e-8: {N}\)", "<=", 57),
    ("(C6)(2) steps", C6, rf"exits: steps \d+ to {N}", "<=", 94),
    ("(C6)(3) growth at the exit", C6, rf"exits: .*growth >= {N}", ">=", 1.3),
    ("(C6)(2) first step of growth 1.3, d<=2e-8", C6, rf"possible at step {N}", ">=", 31),
    ("(C6)(3) first stop", C6, rf"stops: steps {N}", ">=", 22),
    ("(C6)(3) start / stop", C6, rf"start/stop <= {N}", "<=", 5900),
    ("(C6)(3) largest / stop", C6, rf"max/stop <= {N}", "<=", 8200),
    ("(C6)(1),(5) largest / last at the exit, d>=1e-9", C6, rf"vector/last <= .*\(d>=1e-9: {N}\)", "<=", 8.8),
    ("(C6)(5) earlier vectors, steps >=41", C6, rf"steps>=41: {N}", "<=", 4.1),
    ("(C6)(5) earlier vectors, steps 22 to 40", C6, rf"steps 22 to 40: {N}", "<=", 500),
    ("(C6)(5) earlier vectors, d>=3e-5", C6, rf"d>=3e-5: {N}", "<=", 4.1),
    ("(C6)(5) last step not healthy", C6, rf"not healthy at \|D\|<1e-3: steps <= {N}", "<=", 37),
    ("(C6)(2) last step of a transit", C6, rf"cells, steps <= {N}", "<=", 31),
    ("(C6)(6) |zA-1| at the exit", C6, rf"exits: .*\|zA-1\| <= {N}", "<=", 0.3),
    ("(C6)(6) |zA-1| at the arrivals", C6, rf"d>=2e-8: <= {N}", "<=", 0.3),
    ("(C6)(7) steps 1 to 31", "c4c6/margins_short.txt", rf"(?<= )(?:[12]?\d|3[01]):{N}/", "<=", 2.9e-8),
    ("(C6)(7) step 1", "c4c6/margins_short.txt", rf"^1:{N}/", "<=", 2.9e-8),
    ("(C6)(8) first step of an exit", LARGER, rf"exits: steps {N}", ">=", 12),
    ("(C6)(8) steps", LARGER, rf"exits: steps \d+ to {N}", "<=", 57),
    ("(C6)(8) growth at the exit", LARGER, rf"exits: .*growth >= {N}", ">=", 1.3),
    ("(C6)(8) largest / last at the exit", LARGER, rf"vector/last <= .*\(d>=1e-9: {N}\)", "<=", 8.8),
    ("(C6)(8) first stop", LARGER, rf"stops: steps {N}", ">=", 22),
    ("(C6)(8) start / stop", LARGER, rf"start/stop <= {N}", "<=", 5900),
    ("(C6)(8) largest / stop", LARGER, rf"max/stop <= {N}", "<=", 8200),
    ("(C6)(8) earlier vectors, steps >=41", LARGER, rf"steps>=41: {N}", "<=", 4.1),
    ("(C6)(8) earlier vectors, steps 22 to 40", LARGER, rf"steps 22 to 40: {N}", "<=", 500),
    ("(C6)(8) |zA-1| at the exit", LARGER, rf"exits: .*\|zA-1\| <= {N}", "<=", 0.3),
    ("(C6)(8) |zA-1| at the arrivals", LARGER, rf"d>=2e-8: <= {N}", "<=", 0.3),
    ("(C6)(8) no stop if d>=3e-4 (999: none)", FAR, rf"stops: steps {N}", ">=", 999),
    ("(C6)(8) no arrival if d>=3e-4 (999: none)", FAR, rf"first one \(d>=2e-8\) at step {N}", ">=", 999),
    ("(C7)(1) first fold in the half-hole", "c7/c7_?.txt", rf"in the half-hole: step {N}", ">=", 49),
    ("(C7)(1) fold before the point 1e-9", "c7/c7_?.txt", rf"image of the point 1e-9: {N}", "==", 0),
    ("(C7)(2) distance / H'", "c7/c7_?.txt", rf"distance/H' >= {N}", ">=", 4000),
    ("(C7)(3) |D| at the tip", "c7/c7_?.txt", rf"\(list of \(C5\)\), tip at >= {N}", ">=", 1.2 * 1.065e-7 * 1.067),
    ("(C7)(4) steps since the last passage", "c7/c7_?.txt", rf"at least {N} steps since", ">=", 41),
    ("(C7)(4) |D| at the point 3e-9", "c7/c7_?.txt", rf"\|D\| at the point 3e-9 <= {N}", "<=", 5e-4),
    ("(C7)(4) point 3e-9 to the tip", "c7/c7_?.txt", rf"point 3e-9 at <= {N}", "<=", 1e-4),
    ("(C7)(5) end zone / half-hole", "c7/c7_?.txt", rf"end zone <= {N} of the half-hole", "<=", 0.01),
    ("(C7)(6) |D| at the tip", "c7/c7_?.txt", rf"\|D\| at the tip <= {N}", "<=", 3.2e-4),
    ("(C7) steps of the ends, from", "c7/c7_?.txt", rf"steps Some\({N}\) to", ">=", 48),
    ("(C7) steps of the ends, to", "c7/c7_?.txt", rf"to Some\({N}\)", "<=", 104),
    ("(C8) Theta", "c8/c8_?.txt", rf"E >= {N}", ">=", 1.10e5),
    ("(C9)(2) variation of h / eta", "c9c11/c9_[0-3o]*.txt", rf"variation of h / eta <= {N}", "<=", 1),
    ("(C9)(2) total variation / 0.06", "c9c11/c9_[0-3o]*.txt", rf"total variation / 0.06 <= {N}", "<=", 1),
    ("(C9)(2) part excluded", "c9c11/c9_[0-3o]*.txt", rf"next to the fold: s<{N}", "<=", 6.3e-13),
    ("(C9)(2) image of this part", "c9c11/c9_[0-3o]*.txt", rf"image <{N}", "<=", 1.7e-19),
    ("(C10) time j0, from", "c9c11/c10_*.txt", rf"j0 from {N}", ">=", 41),
    ("(C10) time j0, to", "c9c11/c10_*.txt", rf"j0 from \d+ to {N}", "<=", 118),
    ("(C11) steps", "c9c11/c11.txt", rf"last step {N}", "<=", 65),
    ("(C12)(5) distance of two leaves", "c12/c12.txt", rf"two leaves .*: {N}$", ">=", 1.009e-3),
]
Y = [1.5e-10, 4.5e-7, 4.5e-7, 4.7e-4, 1.3e-3, 2.6e-2, 0.24, 30, 720, 1.4e4, 1.3e5, 1.6e7, 3.9e8, 7.9e9]
BOUNDS += [(f"(C8) Y_{k}", "c8/chains.txt", rf"k= ?{k}  Y_k >= {N}", ">=", y) for k, y in enumerate(Y, 1)]
# sentences that must be in an output
SENTENCES = [
    ("(C1) thickness", "c1/thickness.txt", "THRESHOLD 0.0083400 CERTIFIED"),
    ("(C1) other statements", "c1/c1.txt", "C1 (REST) CERTIFIED"),
    ("(C4)(3), what is used of the past", "c4c6/margins_near.txt", "uses at most 8 preimages, and (H1) for k <= 8"),
    ("(C12)", "c12/c12.txt", "C12 CERTIFIED"),
    ("speed of the tangency", "c12/speed.txt", ">0.12 True"),
    ("induction on the blocks", "c4c6/induction.txt", "INDUCTION CLOSED"),
    ("inequalities of the article, constants of the programs", "budget.txt", "BUDGET CLOSED"),
    ("inequalities of the article, constants of the article", "budget_article.txt", "BUDGET CLOSED"),
    ("parameters near 7/5", "open_interval.txt", "OPEN INTERVAL OK"),
]
ORDER = {">=": lambda a, b: a >= b, "<=": lambda a, b: a <= b, "<": lambda a, b: a < b, "==": lambda a, b: a == b}
print("--- constants of the article")
for name, pattern, regex, rel, bound in BOUNDS:
    fs = [f for f in files if f in {os.path.relpath(p, OUT) for p in glob.glob(os.path.join(OUT, pattern))}]
    if not fs and not glob.glob(os.path.join(REF, pattern)):
        continue  # run_quick.sh does not run this program
    v = [[float(z) for m in re.finditer(regex, text[f], re.M) for z in m.groups()] for f in fs]
    # 9e9 or more, 999: no case of this kind (see README.md)
    ok = bool(v) and all(z and all(ORDER[rel](t, bound) for t in z) for z in v)
    a = [t for z in v for t in z]
    worst = (min if rel == ">=" else max)(a) if a else None
    test(ok, name, f"{worst:.6g} {rel} {bound:.6g}" if a else "number not found")
for name, f, sentence in SENTENCES:
    if f in files or os.path.exists(os.path.join(REF, f)):
        test(sentence in text.get(f, ""), name, sentence)
if "c2c3/norms.txt" in files:
    norm = {int(k): float(z) for k, z in re.findall(rf"^k=(\d+) N_k<={N}", text["c2c3/norms.txt"], re.M)}
    # not printed: N_13 <= N_12 N_1 and N_14 <= N_12 N_2
    n14 = max([norm[k] for k in range(1, 13)] + [norm[12] * norm[1], norm[12] * norm[2]])
    test(n14 <= 1.6e5, "(C2)(4) N_k, k<=14", f"{n14:.6g} <= 1.6e+05")
if "c5/c5_3.txt" in files:
    pairs = [int(z) for k in range(4) for z in re.findall(r"pairs \(band, step\): (\d+)", text[f"c5/c5_{k}.txt"])]
    test(sum(pairs) == 870 and len(pairs) == 4, "(C5) number of passages", f"{sum(pairs)} == 870")

# -------------------------------------------------------------------------------------------- 3. tests of the programs
REFUSED = (
    r"undecided (?:cases = )?[1-9]|[1-9]\d* undecided|not certified [1-9]|[1-9]\d* not certified|outside the bounds [1-9]|failures [1-9]"
    r"|contradictions[^\n;]*? [1-9]|outside all families: [1-9]|boxes not excluded|least angular margin -|" + WORDS
)
print("--- tests of the programs")
orbits = [f for f in files if "/tests/" in f and f not in negative and "contradictions" in text[f]]
# a test on orbits that met nothing would also report no contradiction: least number of cases, for the files together
COUNTS = [
    ("c2c3/tests/orbits_", r"blocks (\d+)", 100000),
    ("c4c6/tests/orbits_", r"'exit': (\d+)", 1000),
    ("c4c6/tests/orbits_", r"'stop': (\d+)", 500),
    ("c5/tests/", r"'passages': (\d+)", 100),
    ("c7/tests/", r"'sides': (\d+)", 100),
    ("c8/tests/orbits_", r"'starts': (\d+)", 1000),
    ("c9c11/tests/orbits", r"(j)0 = \d+", 16),
    ("arcs-test/tests/orbits_", r"'passages': (\d+)", 3000),
]
empty = []
for start, regex, least in COUNTS:
    found = [z for f in orbits if f.startswith(start) for z in re.findall(regex, text[f])]
    if any(f.startswith(start) for f in orbits) and sum(1 if z == "j" else int(z) for z in found) < least:
        empty.append(start)
if orbits:
    test(not empty, f"{len(orbits)} tests on orbits: no contradiction, enough cases", " ".join(empty))
else:
    print("     no test on orbits in this run")
accepted = [f for f in negative if not re.search(REFUSED, text[f], re.M)]
if negative:
    test(not accepted, f"{len(negative)} negative tests, all refused", " ".join(accepted))


# ------------------------------------------------------------------------------------- 4. comparison with the reference
# lines of an output without the durations and without the examples
def lines(t):
    t = re.sub(r"(time )?\d+(\.\d+)? ?s\b", "", t)
    return [z.rstrip() for z in t.splitlines() if not re.match(r"   +\(", z)]


print("--- comparison with the reference")
refs = {os.path.relpath(p, REF) for p in glob.glob(os.path.join(REF, "**", "*.txt"), recursive=True)}
refs = {f for f in refs if not f.startswith("quick" + os.sep) and not os.path.basename(f).startswith("negative_")}
mine = set(files) - set(negative)
missing, differ, same = sorted(refs - mine), [], 0
for f in sorted(refs & mine):
    a, b = lines(text[f]), lines(open(os.path.join(REF, f)).read())
    if a == b:
        same += 1
        continue
    differ.append(f)
    k = next((i for i, (u, v) in enumerate(zip(a, b)) if u != v), min(len(a), len(b)))
    print(f"     {f} differs, line {k + 1}:\n       now       {a[k][:200] if k < len(a) else '(end)'}")
    print(f"       reference {b[k][:200] if k < len(b) else '(end)'}")
for f in missing:
    print("     missing:", f)
for f in sorted(mine - refs):
    print("     without reference:", f)
print(f"     {same} outputs of {len(refs)} are equal to the reference")
if missing:
    wrong.append("missing outputs")

print()
if wrong:
    print("NOT CERTIFIED:", "; ".join(wrong))
    sys.exit(1)
quick = os.path.basename(os.path.normpath(REF)) == "quick"
verdict = "NO FAILURE, but (C5) to (C11) were computed on a sample only" if quick else "ALL FACTS CERTIFIED"
print(verdict + (f", {len(differ)} outputs differ from the reference" if differ else ""))
sys.exit(3 if differ else 0)
