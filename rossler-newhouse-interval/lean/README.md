# Lean part of the proof

Lean 4.37.0 and Mathlib v4.37.0. To check everything:

```bash
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # only propext, Classical.choice, Quot.sound
```

There is no `sorry`, no `axiom` and no `native_decide`.

## What Lean checks, and what it does not check

Lean does **not** prove the main theorem. The return map `P` of the Rössler system is not defined in Lean. The facts (F1)-(F11)
of the paper are verified by the programs of the paper. In Lean they are hypotheses, and so are the lemmas that are not
formalized. Lean checks a part of the arguments that are done by hand between these facts and the theorem.

The numbers are those of the paper. The comments in the Lean files use the labels of `paper/main.tex`. All names start with
`RosslerNewhouse.`.

| Part of the paper | Proved in Lean | Hypotheses |
|---|---|---|
| Lemma 4.1 (distance of two graphs) | `Distortion.Images.logLip`, `Distortion.Images.logLip_dist` | formula (2); `\|A\| ≥ A₋`; Lipschitz bounds for `ln τ` and `ln \|∂_θ φ_θ\|` |
| Lemma 4.2, comparison of the slopes | `Distortion.strip_recursion`, `Distortion.strip_slope` | one step of Lemma 4.1 for the curves of the family; their distance |
| Lemma 7.1, Step 2 | `Distortion.thin_recursion` | the constant at the start; one step of Lemma 4.1 |
| Lemma 5.4, Steps 2 to 4 | `Distortion.Passages.length_le`, `Distortion.Passages.variation_le`, `Distortion.bootstrap` | factor 43 and bound of the variation between two arrivals (Lemma 4.3, (F4), (F8)) |
| Lemma 5.3 | `Dense.no_free_arc_of_orbits`, `Dense.ends_dense` | growth between arrivals (Lemma 4.3, (F4)); `𝓑_n ∩ 𝓑_{n+4} = ∅` for the bad sets; a point of the bad set is joined to an end of the arc inside this set; ends of holes are in `W^s(p)` |
| Formulas (8), (9), (11) | `StableLeaves.Orbit.omega_e2_eq_sum`, `StableLeaves.omega_le_early`, `StableLeaves.omega_le_late`, `StableLeaves.Orbit.norm_v_le`, `StableLeaves.Orbit.sigma_eq`, `StableLeaves.tail_le` | the bounds (7) of Lemma 6.1 |
| Proposition 6.5 | `Tangency.Model.Holes.thick_left`, `Tangency.Model.Holes.thick_right` | Lemmas 5.2(b), 5.4, 6.4(c) |
| Lemma 8.1 | `Tangency.Model.min_interior`, `Tangency.Model.M_sub_leaf`, `Tangency.Model.M_sub_stable`, `Tangency.Model.M_ends` | Lemmas 7.1, 6.4(a), (b); bounds near the fold ((F1), (F5)), with `\|Δ'(0)\| < 5e-39` |
| Proposition 8.2 | `Tangency.Model.Hyp.exists_tangency` | the hypotheses of the two lines above |
| Lemma 9.4, Steps 4 to 6 | `Renorm.exists_trace_zero`, `Renorm.Passage.renorm` | (14), (13), `0 < det L < 1`, the return map in the coordinates of Step 1 |
| Theorem 1.2, parts (3) and (4) | `Sinks.sink_open_dense`, `Sinks.residual_infinite` | (F1), Proposition 9.3, Lemma 9.4 |

Each hypothesis has a comment in the Lean file with the sentence of the paper that it represents. The files `Gap.lean` and
`Convex.lean` contain the gap lemma and a lemma on convex functions that are used in `Tangency.lean`.

## Examples for the hypotheses

For most lists of hypotheses there is an example that satisfies all of them, so they are not contradictory:
`Tangency.witness_hyp` (in `TangencyWitness.lean`, with two holes), `Distortion.Images.consistent`,
`Distortion.Passages.consistent`, `Dense.freeOrbit_consistent`, `Dense.ends_dense_consistent`, `StableLeaves.consistent`,
`Renorm.cross_consistent`, `Sinks.family_consistent`. These examples say nothing about the Rössler system. The exceptions are:

- `Renorm.Passage`, the hypotheses for Step 6 of Lemma 9.4. An example would need a family with a homoclinic tangency.
- `Dense.FreeArc`, the hypotheses for an open arc that meets no hole. Here an example cannot exist: `Dense.no_free_arc` proves
  that they are contradictory, and this is the first sentence of Lemma 5.3.
- the lemmas that only contain numbers or a recursion for numbers.

## Differences between Lean and the text

- The bound `|Δ'(0)| < 5e-39` in the proof of Lemma 8.1(a) is a hypothesis of Proposition 8.2 in Lean. Its arithmetic
  is a separate lemma, `Tangency.Model.deriv_zero_lt`.
- Theorem 1.2(3), (4) has the conclusion of Lemma 9.4 as a hypothesis. `Renorm.Passage.renorm` proves this
  conclusion for one parameter, from the hypotheses in the table. The two theorems are not joined.
- In Step 4 of Lemma 5.3 the set `γ \ 𝓑_n` is even connected. In Step 1 the growth is written as `1.005^n`.

## Not formalized

Sections 3 and 4 except Lemmas 4.1 and 4.2; Lemmas 5.1, 5.2, 6.1,
6.2, 6.3, 6.4, 9.2; Steps 1 and 3 of Lemma 7.1; Step 1 of Lemma 5.4; Propositions 8.3,
9.1, 9.3; Steps 1 to 3 of Lemma 9.4; parts (1) and (2) of Theorem 1.2; Corollaries 1.3 and
1.4.
