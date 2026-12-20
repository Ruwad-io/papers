"""Shared helpers. Vectors of F_2^w are Python ints (bit i = coordinate i).
A linear map F_2^w -> F_2^m is a list of the images of the basis vectors (ints)."""
import random

def apply(M, v):
    r = 0; i = 0
    while v:
        if v & 1:
            r ^= M[i]
        v >>= 1; i += 1
    return r

def compose(M2, M1):  # M2 o M1
    return [apply(M2, c) for c in M1]

def chain_eval(v0, As, Bs, lam, c):
    z = v0
    for j, (A, B) in enumerate(zip(As, Bs)):
        z = apply(B if (c >> j) & 1 else A, z)
    return apply(lam, z)

def chain_range(v0, As, Bs, lam):
    Z = {v0}
    for A, B in zip(As, Bs):
        Z = {apply(A, z) for z in Z} | {apply(B, z) for z in Z}
    return {apply(lam, z) for z in Z}

def chain_range_by_seeds(v0, As, Bs, lam):
    D = len(As)
    return {chain_eval(v0, As, Bs, lam, c) for c in range(1 << D)}

def rand_map(w, m, rng):
    return [rng.getrandbits(m) for _ in range(w)]
