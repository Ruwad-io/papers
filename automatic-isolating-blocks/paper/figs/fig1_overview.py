"""Figure 1 of article M. Usage: python3 fig1_overview.py <path to pistes/blocs-automatiques> [output.pdf]
Reads the exact certificates (vdp_attractif_p96.json, faces_globales_exactes.json, maillage_conforme.npz)."""
import sys, json
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
U = Path(sys.argv[1]); out = sys.argv[2] if len(sys.argv) > 2 else str(Path(__file__).with_name("fig1-overview.pdf"))
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "xtick.labelsize": 7, "ytick.labelsize": 7,
                     "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42})
c = json.load(open(U / "certificats/vdp_attractif_p96.json"))
R = np.array([[float(Fr(a)), float(Fr(b))] for a, b in c["rayons"]])
Pe = R * np.array([float(Fr(x)) for x in c["rho_ext"]])[:, None]; Pi = R * np.array([float(Fr(x)) for x in c["rho_int"]])[:, None]
s = solve_ivp(lambda t, u: [u[1], (1 - u[0]**2) * u[1] - u[0]], [0, 60], [2, 0], rtol=1e-10, atol=1e-12, dense_output=True)
cyc = s.sol(np.linspace(50, 60, 3000))
faces = json.load(open(U / "lorenz-preuve-s10/faces_globales_exactes.json"))
P = np.load(U / "lorenz-preuve-s10/maillage_conforme.npz")["sommets_num_2p30"].astype(float) / 2**30
ALPH = np.array([-19, -13, -6, 6, 13, 19]) / 64; BET = np.array([-6, -5, -3, 3, 5, 6]) / 64
A = np.array([[1, a, b] for a in ALPH for b in BET])
F = np.array([np.linalg.lstsq(A, P.reshape(100, 36, 3)[k], rcond=None)[0] for k in range(100)])  # rows O_k, E_u, E_s
cen = np.array(faces["centre"], float); sc = faces["echelle"]
def gfun(name, X):
    Y = (X - cen) / sc; v = np.zeros(X.shape[:-1])
    for m in faces["faces"][name]["monomes"]:
        e = m["exposants"]; v = v + m["numerateur"] / 2**34 * Y[..., 0]**e[0] * Y[..., 1]**e[1] * Y[..., 2]**e[2]
    return v
T = 1.035750965874
orb = solve_ivp(lambda t, u: [10*(u[1]-u[0]), u[0]*(18-u[2])-u[1], u[0]*u[1]-8/3*u[2]], [0, T], F[0, 0], rtol=1e-11, atol=1e-12, dense_output=True).sol(np.linspace(0, T, 800))
aa = np.linspace(-19/64, 19/64, 401); bb = np.linspace(-6/64, 6/64, 401); AA, BB = np.meshgrid(aa, bb)
X0 = F[0, 0] + AA[..., None] * F[0, 1] + BB[..., None] * F[0, 2]
G = {n: gfun(n, X0) for n in ["u+", "u-", "s+", "s-"]}; inside = np.all([G[n] <= 0 for n in G], axis=0)
fig, ax = plt.subplots(1, 3, figsize=(6.3, 2.35), gridspec_kw=dict(width_ratios=[1, 1.1, 1.25], wspace=0.45))
a0 = ax[0]
for k in range(0, 96, 6): a0.plot([0.25*R[k, 0], 2.75*R[k, 0]], [0.25*R[k, 1], 2.75*R[k, 1]], color="#9A9A9A", lw=0.5, zorder=0)
a0.fill(Pe[:, 0], Pe[:, 1], color="#9ECAE1", lw=0); a0.fill(Pi[:, 0], Pi[:, 1], color="white", lw=0)
a0.plot(*np.vstack([Pe, Pe[:1]]).T, color="#08519C", lw=0.9); a0.plot(*np.vstack([Pi, Pi[:1]]).T, color="#08519C", lw=0.9, ls="--")
a0.plot(cyc[0], cyc[1], color="black", lw=0.8)
k = 12; a0.plot([Pi[k, 0], Pe[k, 0]], [Pi[k, 1], Pe[k, 1]], color="#D94801", lw=2.2, solid_capstyle="butt")
a0.annotate("slice $\\Pi_k$", xy=(Pe[k, 0]*0.93, Pe[k, 1]*0.93), xytext=(0.9, 3.5), fontsize=7, arrowprops=dict(arrowstyle="-", lw=0.5, color="#555555"))
a0.set_aspect("equal"); a0.set_xlim(-3.1, 3.1); a0.set_ylim(-3.3, 4.0)
a0.set_xlabel("$x$"); a0.set_ylabel("$\\dot x$"); a0.set_title("Van der Pol, 96 rays", fontsize=9, loc="left")
a1 = ax[1]; a1.plot(orb[0], orb[2], color="black", lw=0.8)
for k, lab in [(0, "$\\Pi_0$"), (34, "$\\Pi_1$"), (67, "$\\Pi_2$")]:
    cr = np.array([[-19, -6], [19, -6], [19, 6], [-19, 6], [-19, -6]]) / 64
    Q = F[k, 0] + cr[:, :1] * F[k, 1] + cr[:, 1:] * F[k, 2]
    a1.fill(Q[:, 0], Q[:, 2], color="#D94801", lw=2.5, ec="#D94801")
    off = {0: (0.7, -1.6), 34: (-2.6, 0.5), 67: (0.6, 0.4)}[k]
    a1.text(F[k, 0, 0] + off[0], F[k, 0, 2] + off[1], lab, fontsize=8, color="#A63603")
a1.set_xlabel("$x$"); a1.set_ylabel("$z$"); a1.set_title("Lorenz $r=18$: 3 slices", fontsize=9, loc="left"); a1.margins(0.08)
a2 = ax[2]
a2.contourf(AA*64, BB*64, inside.astype(float), levels=[0.5, 1.5], colors=["#9ECAE1"])
sty = {"u+": ("#08519C", "-"), "u-": ("#08519C", "-"), "s+": ("#6B6B6B", "--"), "s-": ("#6B6B6B", "--")}
for n in G: a2.contour(AA*64, BB*64, G[n], levels=[0], colors=[sty[n][0]], linestyles=[sty[n][1]], linewidths=1.0)
a2.text(13, -1.0, "exit\n$u{+}$", fontsize=7, ha="center", va="top", color="#08519C")
a2.text(-13, -1.0, "exit\n$u{-}$", fontsize=7, ha="center", va="top", color="#08519C")
a2.text(0, 5.3, "entry $s{+}$", fontsize=7, ha="center", va="bottom", color="#444444")
a2.text(0, -5.3, "entry $s{-}$", fontsize=7, ha="center", va="top", color="#444444")
for x0, dx in [(8.5, 6), (-8.5, -6)]: a2.annotate("", xy=(x0+dx, 1.2), xytext=(x0, 1.2), arrowprops=dict(arrowstyle="->", lw=0.8))
for y0, dy in [(4.2, -1.6), (-4.2, 1.6)]: a2.annotate("", xy=(-3, y0+dy), xytext=(-3, y0), arrowprops=dict(arrowstyle="->", lw=0.8))
a2.plot(0, 0, "k.", ms=3); a2.set_xlim(-19.5, 19.5); a2.set_ylim(-7.4, 7.4)
a2.set_xlabel("unstable coordinate $64a$"); a2.set_ylabel("stable coordinate $64b$"); a2.set_title("Block section at $\\Pi_0$", fontsize=9, loc="left")
for a, l in zip(ax, "abc"): a.text(-0.18, 1.02, l, transform=a.transAxes, fontweight="bold", fontsize=10, va="bottom")
fig.savefig(out, bbox_inches="tight")
