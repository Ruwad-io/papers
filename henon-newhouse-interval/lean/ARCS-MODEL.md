# The arcs of a leaf: model, hypotheses, statements

The modules `HenonNewhouse.Arcs.*` check the logic of Sections 5.5 to 5.10 of the paper: the common
induction on time that proves Lemmas 5.11 to 5.19. They also check parts (1) and (3) of Lemma 8.5
(`le:young`, young tips), which is an argument of the same kind. They do not verify the facts (C1) to
(C12), and they do not mention the Hénon map. The facts, the geometry near a fold, and Lemmas 5.7
(`le:healthy`) and 5.10 (`le:durable`) are hypotheses of an abstract model. Every theorem has the
form: *if the hypotheses `M.Facts` hold for a model `M`, then …* The names `le:…` are the labels of the
LaTeX source.

| module | content |
|---|---|
| `Arcs/Model.lean` | the data `ArcModel P` and all definitions |
| `Arcs/Facts.lean` | the hypotheses `ArcModel.Facts` |
| `Arcs/Basic.lean` | lengths, first bad point of an arc, arcs of healthy points, the walk |
| `Arcs/Healthy.lean` | Lemmas 5.11 (`le:44A`), 5.12 (`le:44B`), 5.13 (`le:tiplen`), 5.14 (`le:extend`) |
| `Arcs/Lines.lean` | statements of Lemmas 5.15 (`le:main`) and 5.16 (`le:line`); Lemma 5.19 (`le:walkbad`) |
| `Arcs/LongHoles.lean` | Step 3 of Section 5.8 |
| `Arcs/Tips.lean` | Steps 1 and 2 of Section 5.8, Section 5.9, the induction |
| `Arcs/ShortArcs.lean` | Lemma 5.17 (`le:46A`) |
| `Arcs/Returns.lean` | Lemma 5.18 (`le:c72`), that is, Appendix B |
| `Arcs/Young.lean` | Lemma 8.5 (`le:young`), parts (1) and (3); part (3) uses Lemma 5.18(2) |
| `Arcs/Witness.lean` | a model that satisfies all hypotheses |

## 1. Data and definitions

`P` is the segment `S⁺`: a complete dense linear order with the order topology, for instance a compact
interval. Its ends are `⊥` and `⊤`. A time is a natural number. A point of `S⁺` is followed in time, so
"the point `c` at time `t`" is the pair `(t, c)`.

| paper | Lean |
|---|---|
| position along the leaf at time `t`; length of an arc | `pos t`, strictly monotone and continuous; `len t u v` |
| the function `D`, the conditions (4) | `D t u`, `near t u` (primitive) |
| healthy, stop, leaves `Z`, half-width `H_i` | `healthy`, `stop`, `leaves`, `H t c` (primitive) |
| the tip is in front of a fold (C5) | `inFront μ c X t` (primitive) |
| distance to the virtual fold | `vdist μ c X t z` (primitive) |
| the shortened half-hole `[0, 0.75H]` of (C7) | `cut μ c X t` (primitive), the end of the arc that is followed |
| Ends 1, 2, 3 of (C7) | `end1`, `end2`, `end3` (primitive) |
| Definition 3.2, fold | `Fold t c`: `Zero t c`, and no zero of `D` on the orbit before |
| Definition 3.3, passage | `Passage t u` |
| "`(c, q)` has no fold until time `t - 1`" | `NoFoldBefore t (uIoo c q)` |
| Definition 5.1, regular until `m`; defect | `Regular m u`, `Defect t u`, with `defect_iff` as the readable form |
| Definition 5.3, true line, extended line | `TrueLine t z c`, `ExtLine t z μ c X`; `WalkEndR` is the condition on the end `c₁` of the walk |
| Definition 5.4, recent | `Recent t u` |
| Definition 5.5, free | `Free m q` |
| Definition 5.6, active | `Active μ c X m` |
| Definition 5.9, durable | `Durable n₀ Γ` |
| half-hole `[c, X*]` of a line of time `μ` | `Hole μ c X`, the arc `uIcc c X` |
| regular, healthy and not recent at time `μ` | `Good μ a b` |
| passages of (C5) | `C5 μ c X t` |
| (C7) can be applied to the line at time `t` | `Follow μ c X t` |
| situation of (C7)(4) | `LongPassage μ c X t` |
| case (iii) of Lemma 5.15 | `EndZone m c q` |
| Lemma 8.5, the point `u` at which the bad points begin | `FirstBad m p z u` |
| conclusion of Lemma 8.5(1) | `YoungTip m q z u μ c X v` |

All these notions, except the primitive ones, are definitions and not hypotheses. The definitions of
regular, defect, line and recent depend on each other. They are solved by recursion on time in
`ArcModel.Defect`, and `ArcModel.defect_iff` states the result in the words of Definition 5.1.

## 2. Hypotheses

All hypotheses are the fields of the structure `ArcModel.Facts`. The docstring of each field quotes the
sentence of the paper.

| hypothesis | sentence of the paper |
|---|---|
| `near_closed` | Section 3.5, conditions (4): closed conditions on functions that are continuous along the leaf |
| `D_continuousAt` | Definition 3.2: "`D` vanishes at `c`" means that `D` changes its sign |
| `geom`, `geom_dir` | Section 3.5: `dD/dx ∈ [-1.10, -0.90]` on an arc of healthy points with `|D| ≤ 1e-3` |
| `near_margin` | (C4)(3): the conditions (4) hold with a margin at the regular healthy points with `|D| ≤ 1e-3` |
| `finite_folds` | after Definition 5.2: "There are finitely many folds before a given time" |
| `H_bounds` | Table 2: `H_i ∈ [3.59e-8, 1.065e-7]`, with (C4)(1) |
| `no_early` | (C12)(2): no passage and no fold at the times 1 to 142 |
| `fold_stop` | Section 5.2, Stops: "A fold is always a stop" |
| `stop_healthy` | Lemma 5.7 |
| `transit` | Section 5.2, Stops, and (C6)(2): a passage at `|D| < 1.5e-4` that is not a stop is in transit |
| `no_early_stop` | (C6)(2): for `1e-11 ≤ d < δ` there is no stop at the steps `≤ 31` |
| `unhealthy` | formula (6): (C6)(5) and (C3) |
| `arrival_late` | (C6)(5): a point with `d ≥ δ` does not arrive at `|D| < 1e-3` before step 22 |
| `short_image` | (C6)(7) |
| `no_return` | (C2)(5), second sentence |
| `c5_dist` | (C5)(1) |
| `c5_point` | (C5)(3), first sentence |
| `c5_end` | (C5)(3), second sentence |
| `c5_young` | (C5)(4), the sentence on the length of the image; its conditions on `|x|` and on the slope by (C4)(3) |
| `cut_mem` | (C7), last paragraph: the arc `[0, 0.75H]` |
| `c7_one`, `c7_one'` | (C7)(1), first and second sentence |
| `c7_two` | (C7)(2), with the bound of (C4)(2) for the curvature |
| `c7_four` | (C7)(4) |
| `c7_six` | (C7)(6) |
| `c7_ends`, `c7_end1`, `c7_end2`, `c7_end3` | (C7), Ends 1 to 3 |
| `durable_healthy`, `durable_long`, `durable_start` | Lemma 5.10 (1), (2), (3) |

Some fields are consequences of the quoted sentences, and not literal copies: `transit`, `unhealthy`,
`c5_point`, `c5_young`, `c7_two`, `c7_six`. Their docstrings and Section 4 below say what is added or left out.
Two fields are not verified by a program: `finite_folds`, for which the text gives a short argument after
Definition 5.2, and `D_continuousAt`, which is a simplification of the model (item 1 of Section 4).

The fact (C5)(4) is used only for Lemmas 5.19 and 8.5(3). The facts (C6)(8), (C7)(3) and (C7)(5) are not used.

The hypotheses are compatible: `ArcModel.witness_facts` proves all of them for a model on `[0, 1]` that has
one fold, at time 143, with its true line. In this model no point returns close to a fold, so most of the
hypotheses on returns are satisfied because their assumptions never hold. The witness shows that the list
is not contradictory. It does not show that the hypotheses are true for the Hénon map; this is the content
of the facts.

## 3. What is proved

| statement | theorem |
|---|---|
| Lemma 5.11 (`le:44A`) | `ArcModel.not_recent_of_arc` |
| Lemma 5.12 (`le:44B`) | `ArcModel.good_of_free` |
| Lemma 5.13 (`le:tiplen`) | `ArcModel.tip_length` |
| Lemma 5.14 (`le:extend`) | `ArcModel.good_of_extLine`, from `ArcModel.good_beyond` |
| Section 5.8, case 1a (the walk reaches `q`) | `ArcModel.onLine_of_reach` |
| Section 5.8, case 1b (`c₁` is not healthy) | `ArcModel.step_one_unhealthy` |
| Section 5.8, case 1d(iii) | `ArcModel.step_one_endZone` |
| Section 5.8, Step 1, all cases | `ArcModel.step_one` |
| Section 5.8, Step 2 | `ArcModel.step_two` |
| Section 5.8, Step 3 | `ArcModel.durable_of_safe`, `ArcModel.durable_of_longPassage` |
| Section 5.9 | `ArcModel.lineLemma_of_mainLemma` |
| Lemmas 5.15 and 5.16, induction | `ArcModel.mainLemma_and_lineLemma` |
| Lemma 5.15 (`le:main`) | `ArcModel.mainLemma` |
| Lemma 5.16 (`le:line`) | `ArcModel.lineLemma` |
| Lemma 5.17 (`le:46A`) | `ArcModel.shortArc` |
| Appendix B, the two remarks on the end zone | `ArcModel.not_regular_fold_of_endZone`, `ArcModel.lt_of_beyond` |
| Appendix B, Step 1 and Step 2 | `ArcModel.regular_of_short`, `ArcModel.healthy_of_short` |
| Lemma 5.18(1) (`le:c72`) | `ArcModel.short_hole` |
| the line of Lemma 5.18 is active until `t` | `ArcModel.follow_of_short` |
| Lemma 5.18(2) (`le:c72`) | `ArcModel.band_far` |
| Lemma 5.19 (`le:walkbad`), `z` did not start at `d < δ` from `c''` | `ArcModel.delta_le_of_unhealthy` |
| Lemma 5.19 (`le:walkbad`), `c₁` is between `c''` and `z` | `ArcModel.beyond_of_unhealthy` |
| Lemma 5.19 (`le:walkbad`), the distance from `c₁` to the tip is less than `1e-7` | `ArcModel.walkEnd_close` |
| Lemma 5.19 (`le:walkbad`), the point `z` is on an extended line | `ArcModel.extLine_of_unhealthy` |
| Lemma 5.19 (`le:walkbad`) for `z = c`, with the order `c''`, `c₁`, `c`, `q` | `ArcModel.step_one_unhealthy` |
| Lemma 8.5 (`le:young`), the point `u` exists | `ArcModel.exists_firstBad` |
| Lemma 8.5(1) (`le:young`) | `ArcModel.young_one` |
| Lemma 8.5(3) (`le:young`) | `ArcModel.young_three` |
| the hypotheses are compatible | `ArcModel.facts_consistent` |

The statements of Lemmas 5.15 and 5.16 are the definitions `ArcModel.MainLemma` and `ArcModel.LineLemma`.

Not formalized: Lemmas 5.7 (`le:healthy`), 5.8 (`le:past`) and 5.10 (`le:durable`), of which 5.7 and 5.10
are hypotheses; Lemma 8.5(2), which says that an image is a graph over the abscissa; and the facts.

## 4. Differences between the model and the text

1. **`D` is continuous in the model.** In the paper `D` can jump by less than `1e-17`, because the reference
   direction is defined by a choice, and a change of sign counts as a zero. The model neglects these jumps.
2. **Healthy points near a fold.** `D`, the conditions (4) and "healthy" are primitive. The model does not
   know the map, the slope or the curvature.
3. **Extended line.** The definition is the one of the text. The end `c₁` of the walk is replaced by a point `w` of
   the walk that is in the half-hole at a distance less than `1e-7` from the tip, see `WalkEndR`. Then `c₁` is `w`,
   or it is between the tip and `w`, because the fold of the older line has a defect.
4. **True line.** The definition requires `|D| < d₀` on the arc, instead of saying that `|D|` decreases. That
   `|D|` decreases is proved, see `ArcModel.Facts.trueLine_abs_le`.
5. **Case (iii).** The structure `Follow` in `EndZone` contains the assertions of Lemma 5.15(iii) on the half-hole:
   it is regular, healthy and not recent at time `m*`, the line is active, and no fold has appeared in it.
6. **Recent points.** Only starts on true lines are considered, as explained after Definition 5.4.
7. **Durable arcs.** The sub-arcs `Γ(t)` are closed arcs. "Its part in `{|D| < 1e-3}` near this point" is an arc
   that contains the point.
8. **Hypothesis of (C6).** The programs assume that the arc from the fold to the starting point is healthy and
   not recent. For regular points this is `Controlled`, and `ArcModel.controlled` deduces it from Lemma 5.11.
   So the common induction is explicit, and `stop_healthy`, `transit` and `unhealthy` are assumed only for
   points that satisfy this condition.
9. **(C7)(2).** The conditions on `dD/dx`, on the curvature and on `|D(z₀)|` are replaced by the reason for which
   they hold: the points between `z₀` and `c'` are regular, healthy and not recent, and the arc from `z₀` to `c'` is
   shorter than `4.5e-4`. Nothing is supposed on the length of the image of the arc between the tip and `z₀`.
10. **Distances to a fold.** The model has only one position function, the length along the leaf. In the paper
    the distance `d` of a point to the fold of its line is measured by the abscissa. So the thresholds `r`, `δ`
    and `H` are compared with a length in the model and with a difference of abscissas in the paper. Where the
    slope is at most `0.171` the two numbers differ by a factor at most `1.015`. This difference is not treated.
11. **Lemma 5.18.** As in the text, the hypotheses on the length and on the folds concern only the part of the arc
    outside the end zone. The hypothesis "`L` is active until `t`" is not needed: `ArcModel.follow_of_short` deduces
    it from the other ones. If the process of (C7) had an end at a time `s < t`, an arc outside the end zone would be
    durable from `s` on, by Step 3 of Section 5.8. But at time `t` this part is short.
12. **Limits of healthy points.** A walk can stop at a limit of healthy points, which may be not healthy itself. In
    (C7)(6) the point `z` can be of this kind. In (C5)(4) the point `v` can be the end of the walk, if this end is at
    a distance exactly `δ` from the fold. The bounds `|x| ≤ 0.0934` and slope at most `0.171` of (C4)(3) hold there by
    continuity. So `c5_young` supposes only that there are regular healthy points as close to `v` as we want.
13. **(C7) in general.** The structure `Follow` requires also that no fold has appeared in the half-hole before
    `t`. So the facts (C7) are assumed in a weaker form than in the paper.
14. **(C4)(3).** The field `near_margin` is assumed at all regular healthy points with `|D| ≤ 1e-3`, recent or not. This
    agrees with the text: Section 4.4 says that (C4)(3) uses only (H2), (H1) for `k ≤ 8` and the last 8 preimages of the point,
    and not the bounds of Lemma 5.8.
15. **Lemma 8.5, free points.** In part (1) the points of `W` are free at the times `< m` only, because at time
    `n` the points of the hole `U` are in the band of a fold. In part (3) they are free until `m`.
16. **Lemma 8.5(3).** The proof is the one of the text: it applies Lemma 5.18(2) to `L''`. That `W` is on the line of
    `c` is used in this form: the points between `W` and `c` are regular until `m`, and at the points of `W` the
    conditions (4) hold and `|D| < 3.3e-4`. In the text `|D| ≤ 1.067 d₀` there.
