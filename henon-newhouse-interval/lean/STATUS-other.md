# Status of the Lean formalisation (all sections except Section 5, "Arcs without folds")

Lean 4.37.0, Mathlib v4.37.0. `lake build`, then `bash check_axioms.sh`.

Status: **checked** = the statement of the paper, with its whole internal chain of proof;
**partly checked** = a part, a special case or a step; **checked under a hypothesis** = proved
in Lean with a computed fact, an earlier lemma or a result of another work as an explicit
hypothesis, never as an `axiom`; **not formalised**.

The facts (C1)-(C12) are computed by programs and are always hypotheses. Except in `Sinks.lean` and
`TwoAdic.lean`, which are about the Hénon map itself, the Lean files contain no definition of a
leaf, a fold or a hole: the geometry is represented by real functions (abscissas, stretches, lengths
of vectors), and each hypothesis quotes the sentence of the paper it stands for. All names below are
in the namespace `HenonNewhouse.<file>`. Section 5, Appendix B and the parts (1) and (3) of
Lemma 8.5 (`le:young`) are in the folder `HenonNewhouse/Arcs`; see `ARCS-MODEL.md`.

| Label in the paper | Statement | Lean name | File | Status | Gap |
|---|---|---|---|---|---|
| Lemma 5.7, `le:healthy` | Condition (H1) for vectors at least 20 steps old | `healthy_old`, `past_le_G`, `G_mul_le` | `Growth.lean` | partly checked | Only the count of the stops and the inequalities `8200·5900^⌊k/22⌋ ≤ G_k`, `G_{k-j}·5900^⌊j/22⌋ ≤ G_k`; the decomposition into pieces is a hypothesis |
| Lemma 6.1, `le:growth` | Uniform growth `\|DF^j v\| ≥ C₁⁻¹ e^{ν(j-i)} \|DF^i v\|` | `uniform_growth`, `nu0_pos`, `nu_pos`, `groups` | `Growth.lean` | partly checked | The first bound is proved for every orbit with a decomposition `Decomp` (facts (C2)(2), (C3)(1), (C6)(1), (C8)), cut at every arrival, with constants that depend only on `C` and on a bound for `DF⁻¹`. The curvature bound `κ`, the angle `θ` and the stable manifolds are not formalised |
| Lemmas 6.2, 6.3, `le:band`, `le:edge` | Every arc meets a band; edges | — | — | not formalised | — |
| Lemmas 7.1, 7.2, `le:hole`, `le:tip` | Holes; tips are far | — | — | not formalised | `le:hole` is a hypothesis of `pr:thick` |
| Proposition 8.1, `pr:dist` | Total loss < 1.12 < ln(450/120) | `total_loss_lt`, `last_three_le`, `older_le`, `log_ratio` | `Recursion.lean` | checked under a hypothesis | Hypotheses: `(B_k)` for `k ≤ min(3, M)`, equation (10), the bounds for `L_k` and the lengths, and loss ≤ 80w before the oldest passage |
| Lemma 8.2, `le:between` | `\|D\| ≥ 2.57e-4` between two passages | `between`, `between_numbers` | `Distortion.lean` | checked under a hypothesis | Hypotheses: `\|W'\| ≤ w/5` (from (C3)) and `\|D\| ≥ 0.933 d` (Section 3.5, `ss:folds`); the backward induction in time is not formalised |
| Equation (7), `eq:len` | Lengths at successive passages | `length_ge`, `Recursion.lengths` | `Distortion.lean`, `Recursion.lean` | checked under a hypothesis | Hypothesis: (C8) |
| Lemma 8.3, `le:reg` | Points near `W` are regular | — | — | not formalised | — |
| Section 8.3, `ss:para` | Algebra of parabolas, (a), (b), (c) | `rho_sq_left`, `two_log_le`, `log_le_right`, `log_le_opposite` | `Parabola.lean` | checked | — |
| Lemma 8.4, `le:A`, equation (8), `eq:A` | `A = A₁ + R`, `\|zA₁ - 1\| ≤ 0.3`, `\|R\| ≤ 80` or 96 | `BoundA` | `Distortion.lean` | not formalised | Used as a hypothesis |
| Equation (9), `eq:Lk` | `L_k = ∫ dt/z` | `Lk_eq_integral`, `Lk_le` | `Distortion.lean` | checked | — |
| Lemma 8.6, `le:cases` | Window case and far case | — | — | not formalised | (C9)(2) is used as the hypothesis `Window`, and `z ≥ 1.084e-3` as a hypothesis in the far case |
| Lemma 8.7, `le:Gamma` | The model curve `Γ~` | `D_lt_on_Gamma`, `nine_le`, `no_cut`, `dist_le` | `Distortion.lean` | partly checked | Proved: the length estimates of Step 2 (`7.2e-5`, `6.4e-4`, no cut, because `3.75w ≤ 4.4e-4`) and of Step 3 (`4.9e-5`, `3.5e-4`), the arithmetic of the factor 9 in the remark after (C3), and `\|D\| < 8.4e-4` before the lemma. Hypotheses: `dD/dx ≤ 1.10` on arcs of healthy points and the remark after (C3). Not formalised: Steps 1, 4, 5 and the construction of `Γ~` |
| Lemma 8.8, `le:alpha` | Effect of a step in the window case | `alpha_core`, `alpha_beyond`, `alpha_between`, `alpha_tail` | `Distortion.lean` | checked under a hypothesis | Hypotheses: (C9)(2) and, for the part `s < s_min`, the bound `2.8 s₀ Θ` for the stretch. The three positions of `ê` are three theorems |
| Lemma 8.9, `le:gamma`, (1) | Effect of a step in the far case, `ê` between `c_k` and `W` | `gamma_one` | `Distortion.lean` | checked under a hypothesis | Hypothesis: `eq:A` with `\|R\| ≤ 96` on `Γ~` |
| Lemma 8.9, `le:gamma`, (2) | The same, `W` between `c_k` and `ê`: ≤ 0.0675, ≤ 0.018 | `gamma_beyond`, `gamma_two`, `explicit_le_w`, `explicit_le_short` | `Distortion.lean` | checked under a hypothesis | Hypotheses: lemma `le:A` on `Γ~`, `z ≥ 1.084e-3` at `t = 0`. The explicit integral, which the paper bounds by a program, is bounded here by a proof: `e^{-Φ}` is compared with `1/(1+λt)`, `λ = 1307, 1320, 1300` |
| Table 6, `tab:rec` | Constants `η_k, n_k, R_k, Π_k` | `table_rec`, `n_bounds` | `Recursion.lean` | checked | Exact definitions with `exp`, `log`, `sqrt`; the table is proved to within half a unit of the last digit |
| Proposition 8.10, `pr:rec` | `(A_k)`, `k ≤ min(3, M)`, and `(B_k)`, `1 ≤ k ≤ min(3, M)` | `Distortion.B_window`, `Distortion.loss_far`, `Distortion.A_window`, `Distortion.A_far`, `Distortion.A_opposite`, `log_n_le`, `alphaBound_le`, `Pi_step` | `Distortion.lean`, `Recursion.lean` | partly checked | Each case of the induction step is proved for real numbers. Not formalised: `(A_0)` (lemma `le:tip`), the choice of the points `e`, `e'`, `ĉ`, `ê` on the leaf (lemma `le:reg`), and the induction over the passages |
| Section 8.8, `ss:old`, equation (10), `eq:old` | Older passages: 0.339, 2.97e-5, 0.444 | `Distortion.loss_le`, `Distortion.older_L`, `Distortion.older_len`, `sum_L_le`, `sum_len_le`, `older_le` | `Distortion.lean`, `Recursion.lean` | checked under a hypothesis | Hypotheses: lemma `le:A` and (C8). The values 1.1171 and 1.0228 after the proof are not checked |
| Lemma 9.1, `le:contr`, equation (11), `eq:beta` | `Σ_{j=142}^{n} 0.3^{1-j} \|v_j\| ≤ 0.03` | `beta_step`, `beta_last`, `norm_form`, `norm_form_le`, `beta_bound`, `sum_contracted_le` | `Growth.lean` | checked under a hypothesis | Hypotheses: `Contr` (facts (C2), (C3), (C6), (C8), (C12)), with the orbit cut at every arrival. The case `n = ∞` and the uniqueness of `σ` are not formalised |
| Lemma 9.2, `le:stable` | Stable leaves and strips | — | — | not formalised | Hypothesis of `pr:thick` and `pr:tang` |
| Proposition 9.3, `pr:thick` | Distance between two strips ≥ 140 × width | `thick_of_adjacent`, `ratio_gt`, `length_ratio` | `Tangency.lean` | checked under a hypothesis | Hypotheses: lemma `le:hole`, proposition `pr:dist`, lemma `le:stable` (2) |
| Proposition 9.4, `pr:tang` | There are `φ ∈ C₀`, `s ∈ K₁(S)` such that `F(φ)` is tangent to `g_s` | `exists_M_eq_zero`, `tangent_of_M_eq_zero`, `exists_tangency` | `Tangency.lean` | checked under a hypothesis | Hypotheses: (C1), (C12)(1), (4), (5), lemma `le:stable` (1), proposition `pr:thick`, and "the length of `U` at time 142 is at most 2.74e-5" for every hole |
| Proposition 9.5, `pr:nonhyp` | Non-hyperbolicity | — | — | not formalised | — |
| Proposition 10.1, `pr:open` | An open interval of parameters | — | — | not formalised | — |
| Lemma 10.3, `le:speed` | `Δ''` and speed | — | — | not formalised | — |
| Proposition 10.4, `pr:homo` | Homoclinic tangencies of `p` | — | — | not formalised | Hypothesis of `th:main` (3), (4) |
| Theorem 1.2, `th:main`, (1), (2) | Tangency for all `a ∈ J`; homoclinic tangencies for a dense set | — | — | not formalised | For (1), see `pr:tang` at `a = 7/5` |
| Theorem 1.2, `th:main`, (3) | Parameters with a sink: open and dense | `sink_open_dense`, `persist`, `isOpen_S`, `dense_S` | `Sinks.lean` | checked under a hypothesis | Hypotheses: proposition `pr:homo`, sinks near a tangency (renormalization, a theorem of other authors), `F_a(Q) ⊂ int Q`. The persistence of sinks is proved |
| Theorem 1.2, `th:main`, (4) | Residual set with infinitely many sinks | `residual_infinite` | `Sinks.lean` | checked under a hypothesis | The same hypotheses |
| Lemma 10.5, `le:2adic` | No multiplier of a periodic orbit of `F_{7/5}` is a root of unity, and `λ₁^ℓ λ₂^m ≠ 1` | `no_resonance`, `no_neutral`, `exists_multipliers` | `TwoAdic.lean` | checked | The extension of the 2-adic absolute value to `ℂ` is a valuation with values in an ordered group; only the order of the values is used. The points are in `ℝ²`; `λ₁, λ₂` are the complex roots of the characteristic polynomial of `DF^n(q)`. `no_neutral` is the consequence used for `co:sinks`: no multiplier has modulus 1 |
| Corollaries 1.3, 1.4, 1.5, `co:classical`, `co:srb`, `co:sinks` | Consequences | — | — | not formalised | For `co:sinks`, only `TwoAdic.no_neutral` |
| Lemma A.1, `le:loop` | A simple loop, `C²` except for a corner, of curvature ≤ K surrounds a disc of radius 1/K | `loop_contains_disc` | `Loop.lean` | checked | The region `R` is given by the properties that the Jordan curve theorem provides (compact, boundary = the curve, connected complement), because this theorem is not in Mathlib. Step (4) uses the radical axis of the two circles in place of three common points |
