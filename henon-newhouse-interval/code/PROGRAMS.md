# Programs

All programs work at a = 7/5, b = 3/10. The first table gives the programs that prove a statement, in interval or ball
arithmetic with outward rounding. The programs of the last table are tests: they compute true orbits with many digits,
without intervals, and prove nothing.

## Programs that prove a statement

| Program | Statement | What it does |
|---|---|---|
| `c1/thickness.py` | (C1), thickness | ratio child / gap at least 0.00834 for the thin Cantor set, at every depth |
| `c1/c1.py` | (C1), the rest | full shift, hyperbolicity, \|x\| >= 0.155, derivative of the logarithm of the difference of two leaves |
| `c2c3/c2.rs` | (C2)(1)–(3) | covering of the attractor by cells, table of cones, growth and curvature outside Z |
| `c2c3/norms.rs` | (C2)(4) | the numbers N_k, bounds for products of k derivative matrices. The bounds N_13 <= N_12 N_1 and N_14 <= N_12 N_2 are computed in `compare.py` |
| `c2c3/margin_q.py` | (C2)(4), last sentence | every point at a distance less than 7e-4 from F(Q) is in Q, with rational numbers |
| `c4c6/return_time.rs` | (C2)(5) | no return to a passage position in 7 steps or fewer |
| `c2c3/blocks.rs` | (C3), (C2)(5), dD/dx | blocks that start in Z away from the folds; \|D\| outside Z; derivative of D along a leaf |
| `c2c3/blocks.rs` with `past=12`, outputs `*_past12.txt` | (C3), dD/dx, for model curves | the same statements, where the slope of the curve is bounded with 12 preimages instead of 40 (remark after (C3)) |
| `c4c6/c4.rs` | (C4)(1), (2) | the 63,181 bands that contain all folds, and the shape of the leaves near a fold. The bound \|k_i'\| <= 1 is checked with the number "fitted \|y'''\|" of the output, and with the outputs `c9_virtual.txt` for the extended lines |
| `c4c6/c4.rs` with `l=3.6e-4` | (C4)(2) | the bounds of (C4)(2) up to the distance 3.6e-4 from the fold |
| `c4c6/margins.rs` with `near` | (C4)(3) | every healthy point that satisfies the conditions of a fold up to 1e-3 satisfies them with a margin. The program uses only (H2), (H1) for k <= 8 and the last 8 preimages, so this also holds for the model curves of (C6)(8) |
| `c4c6/margins.rs` with `short` | (C6)(7) | the image of the arc between a fold and the point at distance 2e-8 is shorter than 2.9e-8 at each of the first 31 steps |
| `c4c6/c6.rs` | (C6)(1)–(6) | blocks that start close to a fold |
| `c4c6/c6.rs` with `k2err=2.0e-4`, outputs `c6_larger_error*.txt` in `c4c6` and `c5` | (C6)(8), model curves | (C6) again for curves with an error 2e-4 instead of 6.5e-5 in the second derivative, up to the distance 3.6e-4 from the fold |
| `c9c11/c9_virtual.rs` with `k2err=2.0e-4`, output `c5/c9_larger_error.txt` | not used in the article | (C9)(3) again with this error |
| `c4c6/c3_past.rs` | past of a leaf | the blocks of (C3) again, with bounds for the past vectors and for the old part of the curvature |
| `c4c6/induction.py` | past of a leaf, (C4), (C6) | closes the induction on the blocks from the printed bounds |
| `c5/c5.rs` | (C5), (C5)(1) | the 870 pairs (line, step) at which a tip is in front of a virtual fold |
| `c5/gap.rs` | (C5)(2), (3) | distance between a leaf and its prolongation: position, slope, second derivative; length of the image |
| `c5/c5.rs` with `young=9.5e-4` | (C5)(4), young tips | lists every tip that can be at a passage with \|D\| <= 9.5e-4 at the steps 22 to 37 |
| `c7/c7.rs` with `d0=8.5e-4 dt=9.4e-4 last=37` | (C5)(4), young tips | if the point that started at distance 2e-8 from the fold is at a passage with \|D\| <= 8.5e-4, the tip is at a passage with \|D\| <= 9.4e-4 |
| `c5/gap.rs`, outputs `gap_young.txt`, `gap_young_half_hole.txt` | (C5)(4), young tips | for the tips of the list, length and slope of the image of the arc between the distances 1e-11 and 2e-8, and the graph that replaces the leaf there |
| `c7/c7.rs`, `c7/follow.rs` | (C7), end of (C5)(3) | returns of the tips and of the half-holes, until an end. The output lines (1) to (6) belong to the parts (1) to (6); for example (6) bounds \|D\| at the tip when a point of the half-hole can be at a passage |
| `c8/c8.rs` | (C8) | for each line and distance, the possible first arrivals with a lower bound for the growth; the number Theta |
| `c8/chains.py` | (C8) | minimum over all chains of k arrivals: the numbers Y_k |
| `c8/families.py` | (C8) | every band of (C4) is in one of the 58 families of folds |
| `c9c11/fold_list.rs` | list of folds | the 63,181 bands and their sizes; this list is made again at the start of each program |
| `c9c11/c9.rs` | (C9)(1), (2) | stretch at the arrivals, and its variation |
| `c9c11/c9_virtual.rs` | (C9)(3) | the same for the extended lines |
| `c9c11/c10.rs` | (C10) | a free arc next to a fold becomes long |
| `c9c11/c11.rs` | (C11) | an arc next to a fold reaches the stable manifold of p |
| `c12/c12.py` | (C12) | the starting segment, times 1 to 142 |
| `c12/speed.py` | (C12), speed | a shorter, independent program for a part of (C12); speed of the tangency |
| `budget.py` | inequalities in the text | the inequalities that join the constants, in ball arithmetic |
| `open_interval.py` | parameters near 7/5 | F(Q) is in the interior of Q; multipliers at p. The test of non-resonance up to order 10^6 is only a check, the article proves it for all orders |

## Shared files

| File | Used by |
|---|---|
| `c2c3/interval.rs` | every Rust program |
| `c9c11/engine.rs` | the programs for (C4) to (C11) |
| `c9c11/fold_arc.rs` | (C5) to (C10) |
| `c9c11/virtual_folds.rs` | (C5), (C6), (C8), (C9)(3) |
| `c9c11/reduced_widths.txt` | (C5), (C7), (C8), (C10): the five groups of folds whose half-width is smaller than 1.065e-7 |
| `c1/thickness.py` | `c1.py`, `c12.py`, `speed.py`: the invariant boxes |

## Tests

| Program | What it does |
|---|---|
| `c1/check_c1.py` | periodic orbits and leaves, 60 digits |
| `c2c3/check_table.py` | the inequalities of (C2) from the table of cones, written independently of `c2.rs` |
| `c2c3/check_formulas.py` | the recurrences for the curvature against finite differences, 80 digits |
| `c2c3/check_orbits.cpp` | (C2), (C3) along long orbits, double precision |
| `c2c3/negative_tests.sh` | twelve false statements for (C2) and (C3) |
| `c4c6/check_c4c6.py` | (C4), (C6) on true leaves, 50 digits. `starts_of_stops.txt` lists starts that lead to a stop |
| `c5/check_c5.py` | (C5) on true leaves, 90 digits |
| `c7/check_c7.py` | (C7) on true leaves, 90 digits. `larger_widths.txt` is the input of a negative test |
| `c8/check_c8.py` | (C8) on true leaves, 90 digits |
| `c9c11/check_c10.py` | (C10) on eight folds, 60 digits |
| `c12/check_c12.py` | (C12) on true leaves, 150 digits |
| `arcs-test/arcs_test.py`, `arcs-test/tip.py` | the statements on arcs, tips and distortion of the text, on orbits of the starting segment, 330 digits |
| `budget_negative_tests.sh` | ten wrong constants for `budget.py` |

## Scripts

| Script | What it does |
|---|---|
| `run_all.sh` | everything, then the comparison with `reference/` |
| `run_quick.sh` | a part of the bands, then the comparison with `reference/quick/` |
| `compare.py` | verdict: nothing undecided, constants of the article, tests, equality with the reference |
| `common.sh` | functions of the scripts |
| `c1/run.sh`, ... | one folder; it starts the folders that it needs |
