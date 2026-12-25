"""Figure sigma_p.png: s_p = log_p theta_p against p, with the known interval for sigma_3.

Run in a Claude Science cell (loads the figure-style helpers if available) or as
    python3 make_figure.py
Reads nothing; recomputes theta_p with mpmath (same definition as compute_theta.py).
"""
import math
import os

import mpmath as mp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 30


def theta(p):
    p = mp.mpf(p)
    a = (p - 1) / 3
    f = lambda u: p / mp.expm1(p * u) - 1 / mp.expm1(u) + a
    lo, hi = mp.mpf('0.01') / p, mp.mpf(100) / p
    for _ in range(110):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    x = mp.e ** (-(lo + hi) / 2)
    return (1 - x ** p) / (1 - x) * x ** (-(p - 1) / 3)


def s(p):
    return float(mp.log(theta(p)) / mp.log(p))


PRIMES = [q for q in range(2, 101) if all(q % r for r in range(2, int(q ** 0.5) + 1))]
LOG3 = math.log(3)
# cap-set capacity bounds (see RESULT.md for sources)
LB_REFEREED = math.log(2.2202) / LOG3        # FunSearch, Nature 2024 (refereed)
LB_CLAIMED = math.log(2.229671139787) / LOG3  # Qian 2026 entry, replayed, unrefereed (Tao's constants page)
UB = s(3)                                     # Ellenberg-Gijswijt = tri-coloured exponent
C_LIM = 0.8414343723433004                    # lim theta_p / p
T_STAR = 2.149125799907063


def draw(fig_path, helpers=None):
    fig, ax = plt.subplots(figsize=(5.5, 3.1))
    # continuous curve for real p
    import numpy as np
    xs = np.exp(np.linspace(math.log(2), math.log(1000), 220))
    ax.plot(xs, [s(x) for x in xs], color='#9A9A9A', lw=0.9, zorder=1)
    # two-term asymptotic
    xa = np.exp(np.linspace(math.log(5), math.log(1000), 120))
    ax.plot(xa, [1 + (math.log(C_LIM) + T_STAR / (6 * x)) / math.log(x) for x in xa],
            color='#4A4A4A', lw=0.9, ls=(0, (4, 3)), zorder=1)
    # primes p != 3: proved values
    pp = [q for q in PRIMES if q != 3]
    ax.plot(pp, [s(q) for q in pp], 'o', ms=3.6, color='#1f4e9c', zorder=3)
    # p = 3: interval for sigma_3 and the conjectured value
    ax.plot([3, 3], [LB_REFEREED, UB], color='#c0392b', lw=3.2, solid_capstyle='butt', zorder=2)
    ax.plot([3], [UB], marker='o', ms=5.2, mfc='white', mec='#c0392b', mew=1.4, zorder=4)
    ax.set_xscale('log')
    ax.set_xticks([2, 3, 5, 7, 11, 20, 50, 100, 1000])
    ax.set_xticklabels(['2', '3', '5', '7', '11', '20', '50', '100', '1000'])
    ax.minorticks_off()
    ax.set_xlim(1.8, 1150)
    ax.set_ylim(0.70, 1.0)
    ax.set_xlabel('prime $p$ (log scale)')
    ax.set_ylabel(r'exponent $\sigma_p$')
    # annotations (direct labels)
    ax.annotate(r'$\log_p\theta_p$, proved $=\sigma_p$ ($p\neq3$)', xy=(11, s(11)), xytext=(16, 0.905),
                fontsize=8, color='#1f4e9c', arrowprops=dict(arrowstyle='-', lw=0.6, color='#1f4e9c'))
    ax.annotate(r'$\sigma_3\in[0.7260,\,0.92249]$', xy=(3.15, 0.80), xytext=(4.3, 0.775), fontsize=8,
                color='#c0392b', arrowprops=dict(arrowstyle='-', lw=0.6, color='#c0392b'))
    ax.annotate(r'$\log_3\theta_3$ (Conjecture U)', xy=(3.08, UB), xytext=(4.3, 0.868), fontsize=8,
                color='#c0392b', arrowprops=dict(arrowstyle='-', lw=0.6, color='#c0392b'))
    ax.annotate(r'$1-\frac{\log(1/c)}{\log p}+\frac{t_*}{6p\log p}$', xy=(400, 1 + (math.log(C_LIM) + T_STAR / 2400) / math.log(400)),
                xytext=(60, 0.985), fontsize=8, color='#4A4A4A',
                arrowprops=dict(arrowstyle='-', lw=0.6, color='#4A4A4A'))
    ax.text(4.3, 0.752, r'(unrefereed claims of 2026: $\geq%.4f$)' % LB_CLAIMED, fontsize=7, color='#6B6B6B')
    # Methods:
    # 1. theta_p = min over 0<x<1 of (1+x+...+x^{p-1}) x^{-(p-1)/3}, by bisection on the derivative (mpmath, 30 digits).
    # 2. Points: log_p theta_p at the primes p <= 100, p != 3 (equal to sigma_p by KSS, Norin, Pebody and Theorem 1(a)).
    # 3. Grey line: the same function for real p in [2, 1000]; dashed: two-term expansion with c = 0.84143, t_* = 2.14913.
    # 4. p = 3: bar from log_3 2.2202 (FunSearch, refereed) to log_3 theta_3; unrefereed 2026 claims quoted in text only.
    fig.savefig(fig_path)
    return fig


if __name__ == '__main__':
    fig = draw(os.path.join(HERE, 'sigma_p.png'))
    plt.close(fig)
