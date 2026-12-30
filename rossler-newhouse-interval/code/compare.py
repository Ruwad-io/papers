"""Comparison of the outputs of a run with reference/ and with the tables in data/.

usage:  compare.py quick OUT CODE            OUT: folder with the outputs, CODE: folder of this file
        compare.py all OUT CODE WORK         WORK: working folder of run_all.sh with the new tables

Each file gets one of the verdicts
    identical   the same bytes
    close       the same words and integers, and the numbers with a decimal point agree up to a relative error 1e-6
                (this can happen with another compiler or another mathematical library)
    NO          anything else, or a missing file
Exit code: 0 if no verdict is NO, 1 otherwise. The proof does not depend on this comparison: the programs themselves check the
statements. The comparison shows that the run did the same computation as the one of the article.
"""

import re
import sys
import tarfile
from pathlib import Path

NUMBER = re.compile(r"[-+]?\d+\.\d+(?:e[-+]?\d+)?|[-+]?\d+(?:e[-+]?\d+)")
TOLERANCE = 1e-6

QUICK = [
    "graph.txt",
    "words.txt",
    "words.txt.g",
    "passages.txt",
    "edges.txt",
    "thin.txt",
    "budget.txt",
    "negative.txt",
    "budget_tests.txt",
]
ALL = QUICK + [f"checks/{name}.txt" for name in ("cells", "orbits", "steps", "speed", "simulation", "multipliers", "zeta0")]


def verdict(new, old):
    """`new` and `old` are bytes, or None for a missing file. Returns the verdict and the largest relative difference."""
    if new is None or old is None:
        return "NO (missing)", None
    if new == old:
        return "identical", 0.0
    a, b = new.decode(), old.decode()
    if NUMBER.sub("#", a) != NUMBER.sub("#", b):
        return "NO (different text)", None
    worst = 0.0
    for x, y in zip(NUMBER.findall(a), NUMBER.findall(b)):
        x, y = float(x), float(y)
        if x != y:
            worst = max(worst, abs(x - y) / max(abs(x), abs(y)))
    return ("close" if worst <= TOLERANCE else "NO (different numbers)"), worst


def read(path):
    return path.read_bytes() if path.is_file() else None


def archive(path):
    """The files of an archive in data/, as a dictionary."""
    with tarfile.open(path) as t:
        return {m.name: t.extractfile(m).read() for m in t.getmembers() if m.isfile()}


def main():
    mode, out, code = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    rows = []
    for name in QUICK if mode == "quick" else ALL:
        rows.append((name, *verdict(read(out / name), read(code / "reference" / name))))
    if mode == "all":
        work = Path(sys.argv[4])
        tables = {**archive(code / "data/cells.tgz"), **archive(code / "data/lines.tgz")}
        tables["sep.txt"] = read(code / "data/sep.txt")
        for folder in ("cells", "det", "lines", "sep.txt"):
            names = [n for n in sorted(tables) if n == folder or n.startswith(folder + "/")]
            results = [verdict(read(work / n), tables[n]) for n in names]
            bad = [(n, r) for n, r in zip(names, results) if r[0].startswith("NO")]
            same = sum(r[0] == "identical" for r in results)
            worst = max((r[1] for r in results if r[1] is not None), default=None)
            text = bad[0][1][0] + " " + bad[0][0] if bad else "identical" if same == len(results) else "close"
            rows.append((f"{folder} ({same} of {len(results)} files identical)", text, worst))
    failed = 0
    for name, text, worst in rows:
        failed += text.startswith("NO")
        extra = f"   largest relative difference {worst:.1e}" if worst else ""
        print(f"   {name:42s} {text}{extra}")
    same = sum(text == "identical" for _, text, _ in rows)
    print(f"   {len(rows)} outputs: {same} identical, {len(rows) - same - failed} close, {failed} NO")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
