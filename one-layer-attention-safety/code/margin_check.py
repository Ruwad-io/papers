"""Numerical check of Lemma lem:lip (Section 'With a margin'): for random one-layer multi-head
transformers with a random ReLU network, |o(n) - o(floor n)| <= K / (|n|_1 - |Sigma| + 1)
at random real count vectors, with K = 2 L_F V rho_H |Sigma|.  Run: python3 margin_check.py"""
import numpy as np
rng = np.random.default_rng(7)
worst = 0.0; trials = 0
for model in range(40):
    S = rng.integers(2, 5); H = rng.integers(1, 5); k = 2          # letters, heads, value dim per head
    sc = rng.integers(-4, 5, size=(H, S + 1)) / 4                     # scores, last = end marker
    val = rng.integers(-3, 4, size=(H, S + 1, k)) / 2
    A1 = rng.integers(-3, 4, size=(6, H * k)) / 2; b1 = rng.integers(-3, 4, size=6) / 2
    A2 = rng.integers(-3, 4, size=(1, 6)) / 2; b2 = rng.integers(-3, 4, size=1) / 2
    LF = np.abs(A1).sum(1).max() * np.abs(A2).sum(1).max()
    V = np.abs(val).max(); rho = np.exp((sc.max(1) - sc.min(1)).max())
    K = 2 * LF * V * rho * S
    def o(n):
        m = np.append(n, 1.0); out = []
        for h in range(H):
            w = np.exp(sc[h]) * m; out.append(w @ val[h] / w.sum())
        x = np.concatenate(out); return (A2 @ np.maximum(A1 @ x + b1, 0) + b2)[0]
    for _ in range(500):
        n = rng.random(S) * rng.choice([10, 100, 1000, 10000]); L1 = n.sum()
        if L1 - S + 1 <= 0: continue
        diff = abs(o(n) - o(np.floor(n))); bound = K / (L1 - S + 1)
        worst = max(worst, diff / bound); trials += 1
print("trials", trials, "largest ratio |o(n)-o(floor n)| / bound:", round(worst, 4))
print("LEMMA BOUND HOLDS" if worst <= 1 else "LEMMA BOUND VIOLATED")

# Lemma lem:liplayers: two-layer models, per-letter representations, constants alpha_l, R_l, c_l of the paper
worst2 = 0.0; tr2 = 0
for model in range(30):
    S = int(rng.integers(2, 4)); d = 3; layers = 2; H = 2
    E = rng.integers(-2, 3, size=(S + 1, d)) / 4
    Ps = [[(rng.integers(-2, 3, size=(d, d)) / 4, rng.integers(-2, 3, size=(d, d)) / 4, rng.integers(-2, 3, size=(d, d)) / 4) for _ in range(H)] for _ in range(layers)]
    Gs = [(rng.integers(-2, 3, size=(d, d * (H + 1))) / 4, rng.integers(-2, 3, size=d) / 4) for _ in range(layers)]
    Fw = rng.integers(-2, 3, size=d) / 2
    R, c = np.abs(E).max(), 0.0
    for l in range(layers):
        beta = max(np.abs(Q.T @ K).sum() for Q, K, V in Ps[l]); nu = max(np.abs(V).sum(1).max() for Q, K, V in Ps[l])
        Lg = np.abs(Gs[l][0]).sum(1).max(); g = np.abs(Gs[l][1]).max(); Sl = beta * R * R
        alpha = 2 * np.exp(2 * Sl) * nu * R + (nu + 8 * beta * nu * R * R) * c
        R, c = g + Lg * max(1, nu) * R, Lg * max(c, alpha)
    K2 = np.abs(Fw).sum() * c * S
    def o2(n):
        m = np.append(n, 1.0); X = E.copy()
        for l in range(layers):
            heads = []
            for Q, K, V in Ps[l]:
                sc = (X @ Q.T) @ (X @ K.T).T                      # sc[sigma, tau]
                w = np.exp(sc) * m[None, :]; heads.append((w @ (X @ V.T)) / w.sum(1, keepdims=True))
            X = np.maximum(np.concatenate([X] + heads, 1) @ Gs[l][0].T + Gs[l][1], 0)
        return Fw @ X[-1]
    for _ in range(300):
        n = rng.random(S) * rng.choice([10, 100, 1000]); L1 = n.sum()
        if L1 - S + 1 <= 0: continue
        worst2 = max(worst2, abs(o2(n) - o2(np.floor(n))) / (K2 / (L1 - S + 1))); tr2 += 1
print("two-layer trials", tr2, "largest ratio / bound:", "%.2e" % worst2)
print("LAYER LEMMA BOUND HOLDS" if worst2 <= 1 else "LAYER LEMMA BOUND VIOLATED")
