#!/usr/bin/env python3
"""Check of the ingredients of note.tex, Lemma 4.1 (CP closed under the embedding substitution)
on random examples: (1) division commutes with the merging substitution v_x -> y or 0;
(2) the image of a clause inequality with a negative literal on a non-signal is implied by at
most three Boolean axioms (sum_{a_y<0}|a_y| <= nu and b <= -nu); (3) additions commute.
Standalone: python3 -I test_cp.py"""
import random, math
rng = random.Random(3)
def image(line, sub):
    coef, b = line; out = {}
    for x, a in coef.items():
        y = sub[x]
        if y is not None: out[y] = out.get(y, 0) + a
    return ({y: a for y, a in out.items() if a != 0}, b)
ok = 0
for t in range(20000):
    nv, ny = rng.randint(1, 9), rng.randint(1, 4)
    sub = {x: (rng.randrange(ny) if rng.random() < .7 else None) for x in range(nv)}
    c = rng.randint(2, 5)
    line = ({x: c * rng.randint(-4, 4) for x in range(nv)}, rng.randint(-20, 20))
    im = image(line, sub)
    assert all(a % c == 0 for a in im[0].values())
    div = ({x: a // c for x, a in line[0].items()}, -((-line[1]) // c))
    imdiv = image(div, sub)
    divim = ({y: a // c for y, a in im[0].items()}, -((-im[1]) // c))
    assert imdiv == divim
    l2 = ({x: rng.randint(-3, 3) for x in range(nv)}, rng.randint(-5, 5))
    s = ({x: line[0].get(x, 0) + l2[0].get(x, 0) for x in range(nv)}, line[1] + l2[1])
    i1, i2 = image(line, sub), image(l2, sub)
    ssum = {y: i1[0].get(y, 0) + i2[0].get(y, 0) for y in set(i1[0]) | set(i2[0])}
    assert image(s, sub) == ({y: a for y, a in ssum.items() if a}, i1[1] + i2[1])
    ok += 1
# (2) clause axioms with a negative literal on a non-signal
for t in range(20000):
    ny = rng.randint(1, 3)
    vars3 = rng.sample(range(10), 3)
    sub = {x: (rng.randrange(ny) if rng.random() < .6 else None) for x in vars3}
    neg = {x: rng.random() < .5 for x in vars3}
    ns = [x for x in vars3 if sub[x] is None]
    if not ns: continue
    neg[ns[0]] = True                                   # a negative literal on a non-signal
    coef = {x: (-1 if neg[x] else 1) for x in vars3}
    b = 1 - sum(neg.values())
    im, bb = image((coef, b), sub)
    nu = sum(1 for x in vars3 if neg[x] and sub[x] is not None)
    assert bb <= -nu and sum(-a for a in im.values() if a < 0) <= nu
    # implied on all 0/1 assignments of the image variables
    ys = sorted(im)
    for m in range(1 << len(ys)):
        val = sum(im[y] * ((m >> i) & 1) for i, y in enumerate(ys))
        assert val >= bb
print(f"CP substitution checks passed ({ok} division/addition cases, clause-axiom images)")
