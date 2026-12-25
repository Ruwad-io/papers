"""Theorem 1.1: strict hierarchy  product of simplices  <  simple facet arrangement
<  simple polytope, on explicit examples, including the 8-dimensional polytope of
the trap of paper B (Section 7)."""
import sympy as sp
from geometry import is_simple_polytope, bad_circuit, is_simplex_product

R = sp.Rational
ex = {}
ex["triangle"] = ([0, 0, 1], [[1, 0], [0, 1], [-1, -1]])
ex["square"] = ([0, 1, 0, 1], [[1, 0], [-1, 0], [0, 1], [0, -1]])
ex["prism Delta2 x Delta1"] = ([0, 0, 1, 0, 1], [[1, 0, 0], [0, 1, 0], [-1, -1, 0], [0, 0, 1], [0, 0, -1]])
ex["trapezoid N=4"] = ([0, 1, 0, R(1, 4)], [[1, 0], [-1, 0], [0, 1], [1, -1]])
ex["pentagon"] = ([0, 0, 3, 3, 5], [[1, 0], [0, 1], [-1, 0], [0, -1], [-1, -1]])
ex["truncated pyramid"] = ([0, 0, 0, 0, -1, 2], [[1, 0, 1], [-1, 0, 1], [0, 1, 1], [0, -1, 1], [0, 0, 1], [0, 0, -1]])
ex["square pyramid"] = ([0, 0, 0, 0, 1], [[1, 0, 1], [-1, 0, 1], [0, 1, 1], [0, -1, 1], [0, 0, -1]])

# Paper B / note 362: coordinates (v, q1..q3, u1..u4), 16 facets.
e = R(1, 64); Dl = 75 * e**2
l = [R(5, 4) * e] * 3 + [R(7, 2)]
h = [R(7, 4) * e] * 3 + [R(9, 2)]
b, G = [], []
def row(**kw):
    r = [0] * 8
    for k, val in kw.items():
        r[int(k[1:])] = val
    return r
b += [0, 1]; G += [row(c0=1), row(c0=-1)]
for i in range(3):
    b += [0, 2 * e]; G += [row(**{f"c{1+i}": 1}), row(**{f"c{1+i}": -1})]
for j in range(4):
    # L_j = u_j - l_j + Dl(1-v),  U_j = h_j - u_j + Dl(1-v)
    b += [-l[j] + Dl, h[j] + Dl]
    G += [row(**{f"c{4+j}": 1, "c0": -Dl}), row(**{f"c{4+j}": -1, "c0": -Dl})]
ex["trap polytope of B (8-dim, 16 facets)"] = (b, G)

expected = {
    "triangle": (True, True, True), "square": (True, True, True),
    "prism Delta2 x Delta1": (True, True, True),
    "trapezoid N=4": (False, True, True), "pentagon": (False, True, True),
    "truncated pyramid": (False, False, True), "square pyramid": (False, False, False),
    "trap polytope of B (8-dim, 16 facets)": (False, False, True),
}
for name, (b, G) in ex.items():
    b = sp.Matrix(b); G = sp.Matrix(G)
    prod = is_simplex_product(b, G)
    bc = bad_circuit(b, G)
    arr = bc is None
    simple = is_simple_polytope(b, G) if G.shape[1] <= 3 else None
    if simple is None:
        # 8-dim example: simple because it is [0,2e]^3 x (combinatorial 5-cube); we check
        # simplicity of the (v,u) factor directly (16 vertices, each with 5 active facets).
        rows = [0, 1] + list(range(8, 16)); cols = [0, 4, 5, 6, 7]
        simple = is_simple_polytope(b.extract(rows, [0]), G.extract(rows, cols))
    print(f"{name:40s} simplex product={prod!s:5s} arrangement simple={arr!s:5s} "
          f"polytope simple={simple!s:5s} bad circuit={bc}")
    assert (prod, arr, simple) == expected[name], name
print("hierarchy examples passed")
