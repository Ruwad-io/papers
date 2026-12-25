"""Figure 1 of the paper: where the trained transformer of Section 8 errs.
(a) sign of the output on texts with #c = 5, against the truth #a > #b;
(b) output on texts with one a, no b and #c letters c (wrong from c = 61)."""
import json
from fractions import Fraction as Fr
from math import exp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

raw = json.load(open("model.json"))
P = {k: np.array(v[0], dtype=float) / v[1] for k, v in raw.items()}
E = P["E"]; q = P["Q"] @ E[3]; K = E @ P["K"].T; s = K @ q / 2
VAL = E @ P["O"].T
Z = np.array([[P["W"][j] @ (E[3] + VAL[i]) + P["b"][j] for i in range(4)] for j in range(len(P["W"]))])
w = np.exp(s)

def out(a, b, c):
    n = np.array([a, b, c, 1.0]); t = w * n; z = Z @ t / t.sum()
    return P["c"][0] + P["u"] @ np.maximum(z, 0)

fig, ax = plt.subplots(1, 2, figsize=(9, 3.6))
M = 60
G = np.zeros((M + 1, M + 1))
for a in range(M + 1):
    for b in range(M + 1):
        o = out(a, b, 5); right = (o > 0) == (a > b)
        G[b, a] = 0 if right else 1
ax[0].imshow(G, origin="lower", cmap="Greys", vmin=0, vmax=1.6, extent=(-.5, M + .5, -.5, M + .5))
xs = np.linspace(0, M, 2)
ax[0].plot(xs, xs, color="0.35", lw=0.8, ls="--", label="#a = #b")
ax[0].plot(xs, (xs - 1) / 1.13, color="0.1", lw=0.9, label="certified borders")
ax[0].plot(xs, xs + 1, color="0.1", lw=0.9)
ax[0].legend(loc="upper left", fontsize=8, frameon=False)
ax[0].text(44, 22, "accept certified", fontsize=8)
ax[0].text(4, 40, "reject certified", fontsize=8)
ax[0].set_xlabel("#a"); ax[0].set_ylabel("#b")
ax[0].set_title("(a) wrong answers (dark), #c = 5", fontsize=10)
ax[0].annotate("(24, 23)", xy=(24, 23), xytext=(33, 12), fontsize=8, arrowprops=dict(arrowstyle="-", lw=0.6))
cs = np.arange(0, 121)
ax[1].plot(cs, [out(1, 0, c) for c in cs], color="0.1", lw=1.2)
ax[1].axhline(0, color="0.5", lw=0.7); ax[1].axvline(61, color="0.5", lw=0.7, ls=":")
ax[1].set_xlabel("#c"); ax[1].set_ylabel("output o")
ax[1].set_title("(b) one a, no b: wrong from c = 61", fontsize=10)
fig.tight_layout()
fig.savefig("../paper/figure1.pdf"); fig.savefig("figure1.png", dpi=110)
print("ok", int(G.sum()), "wrong texts in panel (a)")
