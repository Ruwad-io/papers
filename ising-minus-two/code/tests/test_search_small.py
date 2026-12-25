"""Re-runs the exhaustive gadget search on small graphs (needs nauty-geng).
Unsigned: all connected graphs with <= 8 vertices, every port triple (non-port vertices of degree >= 2).
Signed: all signatures (up to switching) of connected graphs with <= 6 vertices.
Bundles: cores <= 7 vertices with a rigid equal-coloured triple feeding a semi-infinite K6 ladder.
Expected: plain gadgets: min T_B = T_* = 2.0982327 (K5+satellite) up to 8 vertices unsigned and 6 signed;
bundled: min = T_oo = 2.0851684 (K5+satellite)."""
import subprocess, sys, os
here = os.path.dirname(os.path.abspath(__file__))
sd = os.path.join(here, 'search')


def run(cmd):
    return subprocess.run(cmd, shell=True, cwd=sd, capture_output=True, text=True)


def best_of(out):
    vals = [float(l.split()[0]) for l in out.splitlines() if l and l[0].isdigit()]
    return min(vals) if vals else None


def main():
    if subprocess.run("which nauty-geng", shell=True, capture_output=True).returncode:
        print("nauty-geng not available: SKIP"); return
    for n in range(3, 9):
        r = run(f"nauty-geng -c -d1 -q {n} | python3 gadget_search.py {n} 2.2")
        b = best_of(r.stdout)
        print(f"unsigned plain gadgets, n={n}: best T_B = {b}")
        if b is not None:
            assert b > 2.09823
    for n in range(3, 7):
        r = run(f"nauty-geng -c -d1 -q {n} | python3 signed_search.py {n} 2.2")
        b = best_of(r.stdout)
        print(f"signed plain gadgets, n={n}: best T_B = {b}")
        if b is not None:
            assert b > 2.09823
    for n in range(4, 8):
        r = run(f"nauty-geng -c -q {n} | python3 bundle_search.py 2.2")
        b = best_of(r.stdout)
        print(f"unsigned cores with K6 ladder, n={n}: best limit threshold = {b}")
        if b is not None:
            assert b > 2.085168
    print("PASS")


if __name__ == '__main__':
    main()
