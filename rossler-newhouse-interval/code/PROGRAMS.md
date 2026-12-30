# Which program proves which statement

The names in the column "test" are the texts that the programs print after `NOT PROVED` when the statement is not proved. So
each of them can be found in the source with a search. The numbers in the tests are the constants of the article. "Output" is the
line of `reference/*.txt` that shows the computed bound.

All programs of the proof use c = 57/10. A *cell* is one of the 15,360 rectangles Q_i of (F4). The tables give enclosures on whole closed
cells, and neighbouring cells have a common end, so the tube is covered.

## Enclosures

| Program | Writes | Content |
|---|---|---|
| `capd/cells` | `cells/part_0..9.txt` | on each cell: P = (Y,U), DP, D²P, return time |
| `capd/det` | `det/part_0..9.txt` | on each cell: ln det DP (Liouville's formula), ∂P/∂c; at the center: P and DP |
| `orbits/lines` | `lines/WORD.txt` | for each of the 40 words: s_W, and y(c_j), a_j, V_j with error bounds until D_j > 10^78 |
| `facts/thin pairs` | `pairs.txt` | 600 pieces of A₀ with their preimages in B₀ and D₀; input of `sep` |
| `capd/sep` | `sep.txt` | the distance F(y) of the two branches on the 600 pieces |

`facts/src/table.rs` reads the tables of the cells. It stops if a line is incomplete, if a cell is missing or occurs twice, if a
number is not finite, or if two enclosures of the same number have no common point. `facts/src/orbit.rs` reads the orbits and the
list of words. It stops if a row, a word or an orbit is missing.

## (F1) Bounds for the map: `graph`, `passages`

| Statement | Output | Test |
|---|---|---|
| P(T) ⊂ {−10.5750 ≤ y ≤ −3.0915, \|u\| ≤ 5.1e-8} | `graph` G1 | `(F1) abscissas of P(T)`, `(F1) \|u\| <= 5.1e-8 on P(T)`, `(F1) P(T) is in the interior of T` |
| \|A\| ≤ 2.66 in the cone, 0 < b ≤ 3.05 | `graph` `\|a\|<=`, `b in` | `(F1) \|A\| in the cone`, `(F1) b > 0`, `(F1) b` |
| \|α\|, \|β\| ≤ 7.5e-7 | `graph` `\|U_y\|<=`, `\|U_u\|<=` | `(F1) \|alpha\|, \|beta\|` |
| 1e-17 < det DP ≤ 3.4e-7 | `graph` `log det in` | `(F1) ln det DP, lower bound`, `upper bound` |
| \|∂P/∂c\| ≤ 4.2 | `graph` `\|P_c\|<=` | `(F1) derivative of P with respect to c` |
| second derivatives of Y ≤ 5.08, of U ≤ 2.6e-3 | `graph` `entries` | `(F1) second derivatives of Y`, `of U` |
| \|D²Y(v,v)\| ≤ 1.87 (v^y)² in the cone | `graph` `M2=` | `(F1) \|D^2 Y(v,v)\| in the cone` |
| on Z₁: b ∈ [0.52, 0.66], Y'' ∈ [1.517, 1.676] | `graph` `zone`, `passages` `kappa in` | `(F1) b on Z1`, `(F1) kappa on Z1` |
| on Z₁: \|U''\| ≤ 4.1e-5 Y'' | `passages` `slope at age 1` | `(F1) slope of D^2 P(v,v) + (b,beta) k on Z1` |
| on {y = C}: \|A\| ≤ 6e-5 in the cone | `graph` `on y=C` | `(F1) \|A\| on y = C` |
| for \|y − C\| ≤ 1e-6: Y'' ∈ [1.592, 1.611], b ∈ [0.585, 0.586] | `graph` `for \|y-C\|<=1e-6` | `(F1) kappa for \|y-C\| <= 1e-6`, `(F1) b for \|y-C\| <= 1e-6` |

## (F2) The cone and the curvature: `graph`

| Statement | Output | Test |
|---|---|---|
| if \|A\| ≥ 5.6e-3, the slope of the image is ≤ 2.3e-6 | G2 `slope` | `(F2) slope of an image` |
| and the curvature of the image is ≤ 1.79 | G2 `curvature` | `(F2) curvature of an image` |
| for images in Z₁: slope ≤ 5.7e-8, curvature ≤ 8.8e-5 | `at an arrival in Z1` | `(F2) slope at an arrival in Z1`, `(F2) curvature at an arrival in Z1` |
| outside Z: \|A\| ≥ 0.156 in the cone | G4 `outside the zone` | `(F2) \|A\| outside Z` |
| A has the sign of y − C outside Z | | `(F2) A < 0 on the left of C`, `(F2) A > 0 on the right of C` |

## (F3) Forty pasts: `graph`

| Statement | Output | Test |
|---|---|---|
| the words form a list of 40; the list and the intervals I_W | `words.txt`, G3 | `(F3) there are 40 words` |
| the seven points are at distance ≥ 0.38 from {y = C} | G3 `preimages stay at distance` | `(F3) distance of the preimages to C` |
| P⁷ maps each curve over I_W across Z₁ | `all 97 preimages are complete` | `(F3) word ...: the preimage is complete`, `is inside P(T)`, `a preimage is one interval` |
| \|A\| ≥ 0.5 along the way | `on all preimages` | `(F3) \|A\| along the words` |
| the product of the seven factors τ is ≤ 10^−93.35 | G3 (printed −93.4), `words.txt` | `(F3) log10 of the product of tau` |

## (F4) Growth outside Z: `graph`

| Statement | Output | Test |
|---|---|---|
| no end of Z is at distance < 7e-5 from an end of a cell | `distance between the ends of Z` | `(F4) distance between the ends of Z and of the cells` |
| the two inequalities with 1e-12 | `words.txt.g` (the numbers g_i − 1e-9) | `(F4) ln\|A\| > rate + g_i - g_k - 1e-12`, `(F4) the numbers g_i are finite` |
| g_i ≥ ln 1.7575 | G4 `to the arrival` | `(F4) growth to the arrival` |
| g_i' ≥ ln 0.1358, with the rate 1.1501 | G4 `to any time` | `(F4) growth to any time` |

## (F5) Critical orbits: `lines`, `passages`

| Statement | Output of `passages` | Test |
|---|---|---|
| s_W ∈ I_W | | `(F5) ...: s_W is in the interval I_W` |
| \|y_W − C\| < 1e-11 | `\|y_W - C\| <=` | `(F5) ...: \|y_W - C\|` |
| \|a_j\| ≥ 5.8e-3, \|y(c_j) − C\| ≥ 3.6e-3 | `critical orbits` | `(F5) \|a_j\|`, `(F5) \|y(c_j) - C\|` |
| D_j ≥ 1, and D_j ≥ 3.45 for j ≥ 4 | `D_j >=` | `(F5) D_j >= 1`, `(F5) D_j for j >= 4` |
| \|a_1\| ≥ 1.57; the largest D_j is > 10^78 | `\|a_1\| >=` | `(F5) \|a_1\|`, `(F5) log10 of the largest D_j` |
| \|V_1\|, ..., \|V_4\| ≤ 1e-14, 1e-21, 1e-37, 1e-52 | `\|V_1\| <=` ... `\|V_4\| <=` | `(F5) ...: \|V_1\|` ... `\|V_4\|` |
| det DP ≤ 3.6e-17 on Z₁, and near c₁, c₂, c₃ | `det on the zone` | `(F5) det DP on Z1`, `(F5) det DP near c_1`, `c_2`, `c_3` |

## (F6) Exit ages: `passages`

The program does the computation twice: with κ⁻ = 1.517, κ⁺ = 1.676 and m₁ = 4.1e-5, and with the bounds of the tables
(1.51713, 1.67589, 4.07e-5). The output shows the second result. The growth in (iii) is at least 43.39 in the first case (this is the
number of the article), and at least 43.4 in the second one. The other tests are the same.

| Statement | Output | Test |
|---|---|---|
| 4420 intervals of depths | | `(F6) number of intervals of depths` |
| (i) 2 ≤ j ≤ 431, E_j ≤ 0.085 | G5, `distortion exponent E` | `(F6) exit ages >= 2`, `(F6) exit ages <= 431`, `(F6) exponent E` |
| (ii) displacement at the exit ≥ 5.2e-5 | `exit displacement` | `(F6) displacement at the exit` |
| (iii) growth until the next arrival ≥ 43.39 | `growth up to the next arrival` | `(F6) growth, ...` |
| (iv) Θ ≤ 2.62; the last number ≤ 5.2e4 | `sum of D_i/(\|a_i\| D_j)` | `(F6) sum of D_i/(\|a_i\| D_j)`, `(F6) distortion of a passage` |

## (F7) Edges: `edges`

The program does the computation twice, with Y'' ∈ [1.592, 1.611] and with the bounds of the table. The output shows the second
result.

| Statement | Output | Test |
|---|---|---|
| j ≤ 430, E_j ≤ 0.085 | E1, `exponent E` | `(F7) ages <= 430`, `(F7) exponent E` |
| chains of at most 26 intervals from I to the neighbourhood of p, at distance ≥ 0.0099 from C | E1 | `(F7) ...: no chain`, `(F7) chains of at most 26 intervals`, `(F7) distance 0.0099 to C` |
| the last interval contains y(p) ± 1e-4 (its half-width is 2e-4) | `p ~` | `(F7) the approximate fixed point is correct up to 1e-5` |

## (F8) The start: `edges`

| Statement | Output | Test |
|---|---|---|
| j₀ = 264, D_{j₀} ≥ 10^48.16, y(c_{j₀}) ≈ −7.3552 | S1 `start` | `(F8) j0 = 264`, `(F8) log10 D_j0`, `(F8) y(c_j0)` |
| log₁₀ s₀ ≈ −49.4 | S1 `half-length` | `(F8) log10 s0` |
| the images of (1,0) on the segment have a first coordinate ±D_i e^(±0.04) for i ≤ j₀ | S1 `E=` | `(F8) exponent E at the age j0` |
| at each age j < j₀ the image of the segment stays within ρ\|a_j\| of c_j | | `(F8) displacement before the age j0` |
| at the age j₀ the image covers ±0.05 and is contained in ±0.0581 | S1 `covers`, `extent` | `(F8) the image covers 0.05 on both sides`, `(F8) extent of the image` |
| D_i < 0.4 D_{j₀}, sum < 0.4 | S1 `before j0` | `(F8) D_i / D_j0`, `(F8) sum of D_i/(\|a_i\| D_j0)` |
| intervals with chains on both sides, at distance 0.01 to 0.045 | S1 `chains` | `(F8) no starting segment`, `(F8) chains of at most 26 intervals` |

## (F9) The fixed point: `thin`

| Statement | Output | Test |
|---|---|---|
| there is a fixed point p | T1 | sign change of Y − y in `fixed_point` |
| A ∈ [−2.42, −2.39] for \|y − y(p)\| ≤ 0.01; so p is the only fixed point there | T1 `A in` | `(F9) A near p` |
| −2.41 < λ_u < −2.40, −1.3e-14 < λ_s < 0 | `multipliers` | `(F9) lambda_u`, `(F9) lambda_s` |
| DP⁻¹ maps the cone \|v^y\| ≤ 0.83 \|v^u\| into its interior | `W^s_loc(p)` | `(F9) cone of the stable direction` |

For the last statement the program shows more: DP⁻¹ maps the larger cone \|v^y\| ≤ 0.9 \|v^u\| into \|v^y\| ≤ 0.8247 \|v^u\|.

## (F10) The horseshoe: `thin`, `sep`

| Statement | Output | Test |
|---|---|---|
| the ends of N₀, A₀, B₀, D₀ up to 1e-4 | T2 | `(F10) ends of N0`, ... |
| P maps R(A₀) across R(N₀), and R(B₀), R(D₀) across R(A₀) | T2 `covering relations` | `(F10) covering relations`, `(F10) P maps B0 across A0`, `D0` |
| \|A\| ≥ 2.39, 1.58, 1.21 | `\|A\| >=` | `(F10) \|A\| over A0`, `B0`, `D0` |
| the intervals of τ | `tc=det/\|A\|` | `(F10) tau over A0`, `B0`, `D0` |
| Lipschitz constant of ln τ over A₀ < 8e10 | `Lipschitz constant` | `(F10) Lipschitz constant of ln tau over A0` |
| F ⊂ [3.9e-16, 1.31e-14], constant sign | `separation` | `(F10) distance F`, `(F10) the distance has a constant sign`, `does not vanish` |
| the quotient with the factor 0.995 is ≥ 6.769e-29 | T3 (with the exact correction factor) | `(F10) quotient child/gap` |
| τ(x₁) max F(x₁) ≤ 1.2e-25 | T3 `spread` | `(F10) tau(x1) max F(x1)` |
| τ(x₁)τ(x₂)τ(x₃)F(x₃) ⊂ [5.0e-55, 5.3e-55] for \|y − C\| ≤ 1e-6 | T4 | `(F10) tau(x1) tau(x2) tau(x3) F(x3)` |

## (F11) The speed: `edges`

| Statement | Output | Test |
|---|---|---|
| the sum over −1 ≤ n ≤ 28, with ±1.2e-5 added, is in [−0.6993, −0.6575] | V1 `SPEED` | `(F11) speed` |
| \|π₃₀(0,1)\| ≤ 500 \|π₃₀(1,0)\|, \|π₀(1,0)\| ≤ 1e-7 \|π₀(0,1)\|, y(x₋₁) < C | | assumptions of the statement: `last_form`, `sym(1e-7)` and the choice of the preimage in `speed` |
| sum over 28 < n of 1.3 sup(\|∂_c Y\| + 530 \|∂_c U\|)/D_{n+1} ≤ 2.9e-6 | V1 `tail` | `(F11) terms with n > 28` |
| this sum and 9e-6 are together less than 1.2e-5 | | `(F11) these terms and 9e-6` |
| term n = −1: −0.0024 ± 1.5e-4 | V1 `past term` | `(F11) term n = -1` |

The points x_n, n ≥ 0, are arbitrary points at distance at most 1e-9 from c_n. The program computes how much the factors change on
such a neighbourhood (variable `change` in `speed`). The point x₋₁ is the preimage of x₀ on the left side of C (the word of x₀ is
L⁷); the program finds it near y = −9.02.

## The inequalities of the text: `budget/budget.py`

The proofs in the text derive further constants from the facts by hand, for example ‖DP‖ ≤ 5.72, the constants 3.5e-3, 5.6e-3,
545, 700 and 8.3 of the lemma on passages, the numbers N = 3.8e32 and 6.7e-29, or the interval [−0.71, −0.64] of the speed.
`budget.py` contains each of these inequalities, in the order of the text: 254 entries, with the lemma and the facts that are used.
It computes with intervals of decimal numbers with 60 digits. A bound that is claimed in one entry is used in the later entries.
So the program also checks that the constants fit together.

The facts are typed once, in the table `FACTS`. With the option `log=FILE` the program compares 88 of them with the outputs of
`graph`, `passages`, `edges` and `thin`. The scripts always use this option. The other values in the table are parameters
(Table 1 of the article), assumptions of a statement, or numbers that are tested only inside the four programs, like the rate 1.1501.

| Output | Meaning |
|---|---|
| `budget.txt`, one line per entry | lemma, statement, computed value, bound of the text, source |
| `budget: 254 inequalities, 254 true, 0 false` | all the inequalities hold |
| `log: 88 facts compared, 0 problems` | the facts follow from the outputs of the four programs |
