#!/usr/bin/env python3
"""Fill Table 1 of addendum2.tex and the certificate summary of RESULT.md from a certificate run."""
import sys, json, re, subprocess
tag = sys.argv[1]
d = json.load(open(f"certify_{tag}.json"))
S, B = d['summary'], d['boxes']
pp = open(f"postprocess_{tag}_output.txt").read()
C = re.search(r"C_\* = ([0-9.eE+-]+)", pp).group(1); L = re.search(r"lambda_\* = ([0-9.eE+-]+)", pp).group(1)
def mx(k): return max(b[k] for b in B)
def mn(k): return min(b[k] for b in B)
rows = [
 ("sub-boxes certified", f"{S['certified']} of {S['boxes']} (radius {S['rad']}, $a(0)$ radius $10^{{-5}}$)"),
 ("steps, run time", f"{S['steps']} steps, {S['seconds']:.0f} s (one core)"),
 ("max widths at $X_0=40$: $s$, $D$, $\\alpha$, $B$", ", ".join(f"{S['max_width'][k]:.1e}" for k in ('s','D','alpha','B'))),
 ("min sign margin in (C6)", f"{mn('sign_margin'):.3f}"),
 ("max $\\kappa$, max $\\hat d$", f"{mx('kappa'):.3f}, {mx('dhat'):.3f}"),
 ("min $c_*$", f"{mn('cmin'):.2e}"),
 ("max $I_E$, max $\\nu_{\\max}$", f"{mx('IE'):.4f}, {mx('numax'):.4f}"),
 ("$C_*$, $\\lambda_*$", f"{float(C):.4f}, {float(L):.4f}"),
]
tab = "\n".join(f"{a} & {b}\\\\" for a, b in rows)
t = open("../addendum2.tex").read()
assert "CERTTABLE" in t
t = t.replace("CERTTABLE", tab)
open("../addendum2.tex", "w").write(t)
summ = "\n".join(f"- {a.replace('$','').replace(chr(92),'')}: {b.replace('$','').replace(chr(92),'')}" for a, b in rows)
summ = f"Run: certify_boxes.py {' '.join(sys.argv[2:])} (tag {tag}).\n" + summ + "\n" + "Coverage/weights (postprocess):\n" + pp
r = open("../RESULT.md").read()
r = r.replace("CERTSUMMARY", summ)
open("../RESULT.md", "w").write(r)
print(tab); print(summ)
