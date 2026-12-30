import HenonNewhouse.Arcs.Model

/-!
# The hypotheses of the combinatorial argument

`ArcModel.Facts` collects what the argument of Sections 5.5 to 5.10, and of Lemma 8.5, uses and does
not prove: the facts (C2) to (C7) and (C12) that are verified by computer, the local geometry near a
fold (Section 3.5), and Lemmas 5.7 (`le:healthy`) and 5.10 (`le:durable`). Every field quotes the
sentence of the paper that it translates.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] (M : ArcModel P)

/-- The facts of the paper that the argument uses. -/
structure Facts : Prop where
  -- **Local geometry (Section 3.5)**
  /-- The conditions `|x| ≤ 0.12`, `|m| ≤ 1/4`, `σ ∈ [0.27, 0.46]` are closed conditions on
  functions that are continuous along the leaf. -/
  near_closed : ∀ t, IsClosed {u | M.near t u}
  /-- Definition 3.2: "`D` vanishes at `c`" means that `D` changes its sign at `c`. The model
  treats `D` as a continuous function; the jumps of the reference direction, less than `1e-17`,
  are neglected. -/
  D_continuousAt : ∀ t u, M.near t u → ContinuousAt (M.D t) u
  /-- Section 3.5: "On an arbitrary arc of healthy points […] we only have `dD/dx ∈ [-1.10,
  -0.90]`", for `|D| ≤ 1e-3`. So (proof of Lemma 5.10) "On an arc of healthy points in `{|D| <
  1e-3}` a part on which `|D|` varies by `u` has a length between `u/1.1` and `1.146 u`." -/
  geom : ∀ t u v, (∀ w ∈ uIcc u v, M.healthy t w ∧ M.near t w ∧ |M.D t w| ≤ 1e-3) →
    |M.D t u - M.D t v| ≤ 1.1 * M.len t u v ∧ M.len t u v ≤ 1.146 * |M.D t u - M.D t v|
  /-- The same bound at one point: the derivative of `D` along the leaf is not zero, so there is a
  direction in which `|D|` decreases (Definition 5.2). -/
  geom_dir : ∀ t u, M.healthy t u → M.near t u → |M.D t u| ≤ 1e-3 → M.D t u ≠ 0 →
    (∀ᶠ v in 𝓝 u, u < v → |M.D t v| < |M.D t u|) ∨ (∀ᶠ v in 𝓝 u, v < u → |M.D t v| < |M.D t u|)
  /-- (C4)(3): "At every healthy point of a leaf with `|D| ≤ 1e-3` at which (4) holds, we have
  `σ(E(F(q))) ∈ [0.287, 0.439]`, `|x| ≤ 0.0934` and `|m| ≤ 0.171`. So the conditions (4) hold with
  a margin." Hence they hold in a neighbourhood of the point on the leaf. This fact holds "at all
  healthy points of a leaf" (Section 4.4). Here it is assumed only at the regular ones. -/
  near_margin : ∀ t u, M.Regular t u → M.healthy t u → M.near t u → |M.D t u| ≤ 1e-3 →
    ∀ᶠ v in 𝓝 u, M.near t v
  /-- After Definition 5.2: "There are finitely many folds before a given time." -/
  finite_folds : ∀ t, {c | M.Fold t c}.Finite
  /-- Table 2: `H_i` is in `[3.59e-8, 1.065e-7]`. By Lemma 5.7 and (C4)(1) a regular fold is on a
  line of the list. -/
  H_bounds : ∀ t c, M.Fold t c → M.Regular t c → 3.59e-8 ≤ M.H t c ∧ M.H t c ≤ 1.065e-7
  /-- (C12)(2): "At the times 1 to 142 the image of `S⁺` is in `|x| > 0.12`, so it meets no
  passage and no fold." -/
  no_early : ∀ t u, M.near t u → 143 ≤ t
  -- **Blocks: (C2), (C3), (C6) and Lemma 5.7**
  /-- Section 5.2, "Stops": "A fold is always a stop: the programs refuse every cell on which `D`
  can vanish without a stop." -/
  fold_stop : ∀ t c, M.Regular t c → M.Fold t c → M.stop t c
  /-- Lemma 5.7: "A point that is regular until time `m` is healthy at the start of each block and
  at each stop, up to and including time `m`." -/
  stop_healthy : ∀ t u, M.Controlled t u → M.stop t u → M.healthy t u
  /-- Section 5.2, "Stops", with (C6)(2): a passage with `|D| < 1.5e-4` that is not a stop is in
  transit. "This happens only at the steps `≤ 31`, or at `|D| ≥ 2.79e-4`", and only for a start on
  a line at `d < δ`. -/
  transit : ∀ t u, M.Controlled t u → M.Passage t u → |M.D t u| < 1.5e-4 → ¬ M.stop t u →
    M.Recent t u
  /-- (C6)(2), for a start on a line at `1e-11 ≤ d < δ`: "There is no stop at the steps `≤ 31`,
  and the vector has not grown by the factor `1.3` before step 31" (so the block does not end
  before). -/
  no_early_stop : ∀ μ s z c, M.stop μ z → M.TrueLine μ z c → M.Good μ z c → r ≤ M.len μ z c →
    M.len μ z c < δ → μ < s → s ≤ μ + 31 → ¬ M.stop s z
  /-- Formula (6) of the paper, which is (C6)(5) and (C3): if `z` is regular until `t` and arrives
  at `|D| < 1e-3` at time `t` without being healthy, "`z` started at most 37 steps earlier at `d <
  δ` from the fold of a true line, and `|D(z)| ≥ 2.79e-4` if more than 31 steps have passed since
  then". -/
  unhealthy : ∀ t u, M.Controlled t u → M.near t u → |M.D t u| < 1e-3 → ¬ M.healthy t u →
    ∃ μ c, M.TrueLine μ u c ∧ M.len μ u c < δ ∧ M.BlockFrom μ t u ∧ t ≤ μ + 37 ∧
      (μ + 31 < t → 2.79e-4 ≤ |M.D t u|)
  /-- (C6)(5): "A point with `d ≥ δ` does not arrive at `|D| < 1e-3` before step 22." -/
  arrival_late : ∀ μ s z c, M.stop μ z → M.TrueLine μ z c → M.Good μ z c → δ ≤ M.len μ z c →
    M.len μ z c ≤ 3.01e-4 → μ < s → M.near s z → |M.D s z| < 1e-3 → μ + 22 ≤ s
  /-- (C6)(7): "Let `d ≤ δ`; here `d < 1e-11` and `d = 0` are allowed. The image of the arc
  between the fold and the point at distance `d` is shorter than `2.9e-8` at each of the first 31
  steps." -/
  short_image : ∀ μ s u c, M.Fold μ c → M.Good μ c u → M.len μ c u ≤ δ → μ < s → s ≤ μ + 31 →
    M.len s c u ≤ 2.9e-8
  /-- (C2)(5): "A point of a leaf in the part `|x| ≤ 0.12` of `Z` is at a distance larger than
  `5e-4` from this part at each of the next 7 steps." (All passages are in `Z`.) -/
  no_return : ∀ s t c q, M.Passage s c → M.near t q → |M.D t q| < 1e-3 → s < t → t ≤ s + 7 →
    5e-4 < M.len t c q
  -- **Extended lines: (C5)**
  /-- (C5)(1), and the end of (C7): "A leaf remains at a distance larger than `1.19e-6` from a
  virtual fold." -/
  c5_dist : ∀ t z μ c X, M.ExtLine t z μ c X → 1.19e-6 ≤ M.vdist μ c X t z
  /-- (C5)(3): "At each passage of (C5) there is a point of the line that started at distance at
  most `4.75e-5` from `c` and whose image is at a distance at least `3.6e-4` from the tip." This
  holds as far as the leaf follows the model of the line, that is, on an arc of regular, healthy
  and not recent points. -/
  c5_point : ∀ μ c X t y, M.Hole μ c X → M.C5 μ c X t → (y ∈ uIcc c X ∨ X ∈ uIcc c y) →
    (∀ u ∈ uIcc c y, M.Regular μ u ∧ M.healthy μ u ∧ ¬ M.Recent μ u) → 4.75e-5 ≤ M.len μ c y →
    ∃ p ∈ uIcc c y, 3.6e-4 ≤ M.len t c p
  /-- (C5)(3), for a passage of (C5): "If the step is larger than 31, the image of the arc of the
  points at distance at most `10⁻¹¹` from `c` is shorter than `10⁻⁹`." -/
  c5_end : ∀ μ c X t u, M.Hole μ c X → M.Good μ c X → M.C5 μ c X t → μ + 31 < t → u ∈ uIcc c X →
    M.len μ c u ≤ r → M.len t c u < 1e-9
  /-- (C5)(4): "Suppose that 22 to 37 steps have passed since the start at `c`. Let `v` be the
  point of the half-hole at distance `2e-8` from `c`, and suppose that at `v` we have `|D| ≤
  8.5e-4`, `|x| ≤ 0.0934` and slope at most `0.171`. […] The image of the arc of the points at a
  distance between `1e-11` and `2e-8` from `c` is shorter than `6e-8`." The bounds for `|x|` and
  for the slope are closed conditions. By (C4)(3) they hold at the regular healthy points, and so at
  a limit `v` of such points. The other assertions of (C5)(4), on the tip and on the function `ỹ`,
  are not expressed in the model. -/
  c5_young : ∀ μ c X t v u, M.Hole μ c X → M.Good μ c X → μ + 22 ≤ t → t ≤ μ + 37 →
    v ∈ uIcc c X → M.len μ c v = δ → M.near t v →
    (∃ᶠ w in 𝓝 v, M.Regular t w ∧ M.healthy t w ∧ M.near t w) → |M.D t v| ≤ 8.5e-4 →
    u ∈ uIcc c v → r ≤ M.len μ c u → M.len t u v < 6e-8
  -- **Returns of a tip: (C7)**
  /-- (C7), last paragraph: "Sometimes the program cannot decide whether `c'` is before or beyond
  `X*`. Then it continues with the arc `[0, 0.75H]` instead of the half-hole." -/
  cut_mem : ∀ μ c X t, M.Hole μ c X → M.cut μ c X t ∈ uIcc c X ∧
    0.75 * M.H μ c ≤ M.len μ c (M.cut μ c X t)
  /-- (C7)(1): "A fold in the half-hole is impossible before step 49. […] The first assertion is
  also true for a shorter arc. Suppose only that the points at a distance at most `s` from `c` were
  healthy and not recent at the start. Then there is no fold on this arc before step 49." The bound
  `0.75 H` is the one of the shortened half-hole, see `cut_mem`. -/
  c7_one : ∀ μ c s t, M.Fold μ c → M.Good μ c s → M.len μ c s ≤ 0.75 * M.H μ c → μ < t →
    M.Zero t s → μ + 49 ≤ t
  /-- (C7)(1): "If `ℓ < 1.2e-3`, such a fold `c'` is beyond the image of the point at distance
  `1e-9` from `c`." -/
  c7_one' : ∀ μ c X t s, M.Follow μ c X t → μ < t → M.len t c (M.cut μ c X t) < 1.2e-3 →
    s ∈ uIcc c X → M.Zero t s → 1e-9 ≤ M.len μ c s
  /-- (C7)(2): "Suppose that at least 22 steps have passed, that `c'` is a fold beyond `X*`, that
  `|D(z₀)| ≤ 4.9e-4`, and that `dD/dx ∈ [-1.067, -0.933]` and the curvature is at most `1/4` on
  the leaf between `z₀` and `c'`. Then the band of `c'` is at a distance at least `4000H'` from
  the image of the arc `[0, 1.1e-11]` next to the tip." Here `z₀` is at distance `δ` from `c`
  until step 37, and `r` later. The hypothesis on the derivative is (C4)(2), applied to the line
  of `c'`: the points between `z₀` and `c'` are regular, healthy and not recent, and the arc from
  `z₀` to `c'` is shorter than `4.5e-4`, so `|D(z₀)| ≤ 1.067 * 4.5e-4 < 4.9e-4`, see the end of
  Appendix B. Nothing is supposed on the length of the image of the arc from `c` to `z₀`. -/
  c7_two : ∀ μ c X t c', M.Follow μ c X t → μ + 22 ≤ t → X ∈ uIcc c c' → c' ∉ uIcc c X →
    M.Fold t c' → M.Regular t c' →
    (∀ u ∈ uIcc c c', (if t ≤ μ + 37 then δ else r) < M.len μ c u →
      M.Regular t u ∧ M.healthy t u ∧ ¬ M.Recent t u ∧ M.len t u c' < 4.5e-4) →
    ∀ v ∈ uIcc c X, M.len μ c v ≤ 1.1e-11 → 4000 * M.H t c' ≤ M.len t v c'
  /-- (C7)(4): "Then at least 41 steps have passed since the start. Since the start, the image of
  the arc `[3e-9, H]` has remained at a distance larger than `2e-9` from every fold, and during
  the last 41 steps it has not come closer than `3e-5` to a fold. Suppose moreover that the part
  of the half-hole beyond the point at distance `3e-9` has length at most `4.4e-3`. Then the image
  of the arc `[0, 3e-9]` has length at most `1e-4`, and `|D| ≤ 5e-4` at the point at distance
  `3e-9`." (There the conditions (4) hold.) -/
  c7_four : ∀ μ c X t p, M.Follow μ c X t → μ < t → M.LongPassage μ c X t →
    p ∈ uIcc c (M.cut μ c X t) → M.len μ c p = 3e-9 → M.Safe μ t p (M.cut μ c X t) ∧
      (M.len t p (M.cut μ c X t) ≤ 4.4e-3 →
        M.len t c p ≤ 1e-4 ∧ M.near t p ∧ |M.D t p| ≤ 5e-4)
  /-- (C7)(6): "If `z` is at a passage, with `|x| ≤ 0.0934` and slope at most `0.171`, then the
  tip satisfies (4) and `|D₀| ≤ 3.2e-4`. So if `|D|` decreases from `z` in the direction of the
  tip, then `c'` is in the image of the arc between `c` and `z`, or the tip is in front of a
  fold." The point `z` of this sentence is `y`, a point of a walk that arrives in the half-hole;
  by (C4)(3) the bounds hold at the healthy points, and at their limit `w`. -/
  c7_six : ∀ μ c X t z w y, M.Follow μ c X t → M.WalkToHole μ c X t z w → y ∈ uIcc w z →
    y ∈ uIcc c X → M.TipPoint μ c t y → (∃ s ∈ uIcc c y, M.Zero t s) ∨ M.inFront μ c X t
  /-- (C7): "The process stops at one of the following ends. This takes at least 48 and at most 104
  steps." -/
  c7_ends : ∀ μ c X t, M.Hole μ c X → M.Good μ c X → μ < t → M.EndAt μ c X t → μ + 48 ≤ t
  /-- (C7), End 1: "`c'` is certainly in the half-hole. It is then farther from the tip than the
  point at distance `1.1e-11`." -/
  c7_end1 : ∀ μ c X t, M.Follow μ c X t → μ < t → M.end1 μ c X t →
    ∃ s ∈ uIcc c X, M.Zero t s ∧ 1.1e-11 ≤ M.len μ c s
  /-- (C7), End 2: "The image of one of the arcs `[3e-9, H]`, `[H/2, H]`, `[3e-9, H/2]` has length
  at least `4e-3`. At least 41 steps have passed since the start, and also since the last time at
  which this arc was at a distance less than `3e-5` from a fold. Since the start this arc has
  remained at a distance larger than `2e-9` from every fold." -/
  c7_end2 : ∀ μ c X t, M.Follow μ c X t → μ < t → M.end2 μ c X t →
    ∃ a b, b ∈ uIcc c X ∧ a ∈ uIcc c b ∧ 3e-9 ≤ M.len μ c a ∧ 4e-3 ≤ M.len t a b ∧ M.Safe μ t a b
  /-- (C7), End 3: "The situation of (4) holds with certainty." -/
  c7_end3 : ∀ μ c X t, M.Follow μ c X t → μ < t → M.end3 μ c X t → M.LongPassage μ c X t
  -- **Durable arcs: Lemma 5.10**
  /-- Lemma 5.10(1): "An arc `Γ` of healthy points at which (4) holds at time `n₀`, with `0 < |D| <
  1e-3` and length at least `2.7e-4`, is durable from `n₀` on." -/
  durable_healthy : ∀ n a b, (∀ u ∈ uIoo a b, M.healthy n u ∧ M.near n u ∧ |M.D n u| < 1e-3 ∧
    M.D n u ≠ 0) → 2.7e-4 ≤ M.len n a b → M.Durable n (uIoo a b)
  /-- Lemma 5.10(2): "Let `Γ` be an arc that has length at least `4e-3` at time `n₀` and whose
  points are regular until `n₀`. Suppose that for each of its points the last start at `d < 3e-5`
  from a fold, true or virtual, took place at `d ≥ 1e-9` and at least 41 steps before `n₀`. Then `Γ`
  is durable from `n₀` on." -/
  durable_long : ∀ n a b, (∀ u ∈ uIoo a b, M.Regular n u) → 4e-3 ≤ M.len n a b →
    (∀ u ∈ uIoo a b, ∀ μ ≤ n, ∀ d, M.Start μ u d → d < 3e-5 →
      (∀ μ', μ < μ' → μ' ≤ n → ∀ d', M.Start μ' u d' → 3e-5 ≤ d') → 1e-9 ≤ d ∧ μ + 41 ≤ n) →
    M.Durable n (uIoo a b)
  /-- Lemma 5.10(3): "An arc of `S⁺` that has length at least `2e-3` at time 142 is durable from
  142 on." -/
  durable_start : ∀ a b, 2e-3 ≤ M.len 142 a b → M.Durable 142 (uIoo a b)

end ArcModel

end HenonNewhouse.Arcs
