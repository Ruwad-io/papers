"""Train a one-layer one-head softmax transformer (no positional encoding) on
'more a than b', then round every weight to a multiple of 1/16 (1/8 for the attention)."""
import numpy as np, json
rng = np.random.default_rng(0)
V, d, m = 4, 4, 8                      # letters a b c $ ; width ; hidden units
P = dict(E=rng.normal(0, .5, (V, d)), Q=rng.normal(0, .5, (d, d)), K=rng.normal(0, .5, (d, d)),
         O=rng.normal(0, .5, (d, d)), W=rng.normal(0, .7, (m, d)), b=rng.normal(0, .3, m),
         u=rng.normal(0, .7, m), c=np.zeros(1))
X = np.array([(a, b, c, 1) for a in range(25) for b in range(25 - a) for c in range(25 - a - b) if a + b + c], float)
Y = (X[:, 0] > X[:, 1]).astype(float)


def fwd(P, X):
    x = P["E"]; q = P["Q"] @ x[3]; k = x @ P["K"].T
    s = k @ q / 2; w = X * np.exp(s); p = w / w.sum(1, keepdims=True)
    v = x @ P["O"].T
    h = x[3] + p @ v
    z = h @ P["W"].T + P["b"]; r = np.maximum(z, 0)
    return r @ P["u"] + P["c"][0], (x, q, k, s, p, v, h, z, r)


def grads(P, X, Y):
    o, (x, q, k, s, p, v, h, z, r) = fwd(P, X)
    y = 1 / (1 + np.exp(-o)); g = (y - Y) / len(Y)
    G = {}
    G["c"] = np.array([g.sum()]); G["u"] = r.T @ g
    gz = np.outer(g, P["u"]) * (z > 0); G["W"] = gz.T @ h; G["b"] = gz.sum(0)
    gh = gz @ P["W"]; gv = p.T @ gh
    gE = gv @ P["O"]; G["O"] = gv.T @ x; gE[3] += gh.sum(0)
    t = gh @ v.T; gs = (p * (t - (p * t).sum(1, keepdims=True))).sum(0) / 2
    gk = np.outer(gs, q); gq = gs @ k
    G["K"] = gk.T @ x; gE += gk @ P["K"]
    G["Q"] = np.outer(gq, x[3]); gE[3] += gq @ P["Q"]
    G["E"] = gE
    return G, (-(Y * np.log(y + 1e-12) + (1 - Y) * np.log(1 - y + 1e-12))).mean()


M = {k: np.zeros_like(v) for k, v in P.items()}; S = {k: np.zeros_like(v) for k, v in P.items()}
DEN = dict(E=8, Q=8, K=8, O=16, W=16, b=16, u=16, c=16)
Rd = lambda P: {k: np.round(v * DEN[k]) / DEN[k] for k, v in P.items()}
T = 12000
for t in range(1, T + 1):
    lr = .01 if t < 6000 else .002
    G, L = grads(Rd(P) if t > 4000 else P, X, Y)      # straight-through rounding at the end
    for k in P:
        M[k] = .9 * M[k] + .1 * G[k]; S[k] = .999 * S[k] + .001 * G[k] ** 2
        P[k] -= lr * M[k] / (1 - .9 ** t) / (np.sqrt(S[k] / (1 - .999 ** t)) + 1e-8)
R = Rd(P); o, _ = fwd(R, X)
print("loss", L, "accuracy on the training lengths (<= 24):", ((o > 0) == (Y > 0)).mean(), "errors", int(((o > 0) != (Y > 0)).sum()), "of", len(Y))
json.dump({k: (np.round(v * DEN[k]).astype(int).tolist(), DEN[k]) for k, v in R.items()}, open("model.json", "w"))
