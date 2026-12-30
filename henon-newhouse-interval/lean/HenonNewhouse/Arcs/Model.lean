import Mathlib

/-!
# An abstract model of the arcs of a leaf (Section 5 of the paper)

The starting segment `S⁺` is a complete dense linear order `P` with its order topology (for
instance a compact interval); `⊥` and `⊤` are its two ends. A point of `S⁺` is followed in time,
and a time is a natural number. The model records, at each time `t`, the position of every point
along the leaf, the function `D`, and the few predicates that the programs of the paper decide.

This file contains only data and definitions. The facts verified by computer, and the lemmas of the
paper that are not proved here, are the hypotheses collected in `HenonNewhouse.Arcs.Facts`.

The definition of a regular point is recursive in time: a point is regular until `m` if it has no
defect at a time `< m`, and the notion of a defect at time `t` uses only the points that are regular
until a time `≤ t`. So every definition below is first written for an arbitrary relation `Reg`,
which stands for "regular until", and the recursion is then solved in `ArcModel.Defect`.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

/-- `δ`: smallest half-width of a band (Table 2). -/
noncomputable def δ : ℝ := 2e-8

/-- `d₀`: distance to a fold below which a passage is counted (Table 2). -/
noncomputable def d₀ : ℝ := 3e-4

/-- `r`: radius of the end zone of a line (Table 2). -/
noncomputable def r : ℝ := 1e-11

/-- The data of the model. `P` is the starting segment `S⁺`. -/
structure ArcModel (P : Type*) [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
    [DenselyOrdered P] where
  /-- position (length) along the leaf at time `t` -/
  pos : ℕ → P → ℝ
  /-- a leaf is an embedded arc: the position is strictly monotone … -/
  pos_strictMono : ∀ t, StrictMono (pos t)
  /-- … and continuous -/
  pos_cont : ∀ t, Continuous (pos t)
  /-- the function `D` of Section 3.5 -/
  D : ℕ → P → ℝ
  /-- the three conditions `|x| ≤ 0.12`, `|m| ≤ 1/4`, `σ(E(F(q))) ∈ [0.27, 0.46]` of Section 3.5 -/
  near : ℕ → P → Prop
  /-- the point is healthy: conditions (H1), (H2), (H3) of Definition 3.5 -/
  healthy : ℕ → P → Prop
  /-- the passage is a stop (Section 3.8, and Section 5.2 for the rules) -/
  stop : ℕ → P → Prop
  /-- the point leaves `Z` (Definition 3.6) -/
  leaves : ℕ → P → Prop
  /-- `H t c`: half-width of the line of the fold `c` of time `t` -/
  H : ℕ → P → ℝ
  /-- `inFront μ c X t`: for the line with fold `c` at time `μ` and the side of `X`, at time `t`
  the tip is *in front of a fold*, see (C5): it satisfies the conditions of `near`, `|D₀| ≤
  3.2e-4`, and `|D|` decreases beyond the tip. Then `D` vanishes on the prolongation, at distance
  `< 3.6e-4` beyond it -/
  inFront : ℕ → P → P → ℕ → Prop
  /-- `vdist μ c X t z`: distance from `z` to this virtual fold, along the prolonged leaf -/
  vdist : ℕ → P → P → ℕ → P → ℝ
  /-- the end of the arc that the program of (C7) follows at time `t`: the point `X*`, or, once the
  program has shortened the half-hole, the point at distance `0.75 H` from the fold -/
  cut : ℕ → P → P → ℕ → P
  /-- End 1 of the process of (C7) -/
  end1 : ℕ → P → P → ℕ → Prop
  /-- End 2 of the process of (C7) -/
  end2 : ℕ → P → P → ℕ → Prop
  /-- End 3 of the process of (C7) -/
  end3 : ℕ → P → P → ℕ → Prop

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] (M : ArcModel P)

/-! ### Lengths, zeros of `D`, folds, passages -/

/-- Length at time `t` of the arc between `u` and `v`. -/
noncomputable def len (t : ℕ) (u v : P) : ℝ := |M.pos t u - M.pos t v|

/-- `D` vanishes at the point, under the conditions of Section 3.5. -/
def Zero (t : ℕ) (u : P) : Prop := M.near t u ∧ M.D t u = 0

/-- A *fold* of time `t` is a zero of `D` that is the first one of its orbit. -/
def Fold (t : ℕ) (c : P) : Prop := M.Zero t c ∧ ∀ s < t, ¬ M.Zero s c

/-- A *passage*: `|D| < d₀`, under the three conditions of `near`. -/
def Passage (t : ℕ) (u : P) : Prop := M.near t u ∧ |M.D t u| < d₀

/-- The set `A` has no fold at a time `< t` ("no fold until time `t - 1`"). -/
def NoFoldBefore (t : ℕ) (A : Set P) : Prop := ∀ u ∈ A, ∀ s < t, ¬ M.Fold s u

/-- The block of `u` that starts at the stop of time `μ` has not ended before time `t`. -/
def BlockFrom (μ t : ℕ) (u : P) : Prop :=
  M.stop μ u ∧ μ < t ∧ ∀ s, μ < s → s < t → ¬ M.stop s u ∧ ¬ M.leaves s u

/-! ### Lines, for an arbitrary notion of regular point -/

section Generic

variable (Reg : ℕ → P → Prop)

/-- At time `t` the point `z` is on a *true line*, the one of the regular fold `c`: the walk from
`z` ends at `c`, so the whole arc is regular, healthy, and contained in the passage. The distance
`d(z)` to the fold is `M.len t z c`. That `|D|` decreases from `z` to `c` is a consequence of the
geometry near a fold, see `Facts.trueLine_abs_le`. -/
def TrueLineR (t : ℕ) (z c : P) : Prop :=
  M.Fold t c ∧ ∀ u ∈ uIcc z c, Reg t u ∧ M.healthy t u ∧ M.Passage t u

/-- A point is *recent* at time `t` if its present block started 1 to 31 steps earlier at a
distance `d < δ` from the fold of a true line (Definition 5.4). -/
def RecentR (t : ℕ) (u : P) : Prop :=
  ∃ μ c, M.TrueLineR Reg μ u c ∧ M.len μ u c < δ ∧ M.BlockFrom μ t u ∧ t ≤ μ + 31

/-- All points of the arc between `a` and `b` are, at time `μ`, regular, healthy and not recent. -/
def GoodR (μ : ℕ) (a b : P) : Prop :=
  ∀ u ∈ uIcc a b, Reg μ u ∧ M.healthy μ u ∧ ¬ M.RecentR Reg μ u

/-- `c` is a regular fold of time `μ`, and `X` is the point `X*` at distance `H` from `c` on one
side. The pair `(c, X)` stands for the line of `c` together with the choice of a side, and `uIcc c
X` is the half-hole `[c, X*]`. -/
def HoleR (μ : ℕ) (c X : P) : Prop := M.Fold μ c ∧ Reg μ c ∧ M.len μ c X = M.H μ c

end Generic

/-- *Passages of (C5)*: the tip is in front of a fold "while the image of the half-hole is shorter
than `1.2e-3`". -/
def C5 (μ : ℕ) (c X : P) (t : ℕ) : Prop :=
  μ < t ∧ M.inFront μ c X t ∧ M.len t c (M.cut μ c X t) < 1.2e-3

section Generic

variable (Reg : ℕ → P → Prop)

/-- At time `t` the walk from `z` reaches the half-hole of `(μ, c, X)` at the point `w`, at a
distance less than `1e-7` from the tip along the leaf: the points between `z` and `w` are regular
and healthy, with `|D|` at most `|D(z)|`. The end `c₁` of the walk of Definition 5.2 is `w`, or it
is between the tip and `w`, because `c` has a defect at time `μ`. So it is as close to the tip. -/
def WalkEndR (t : ℕ) (z c X : P) (w : P) : Prop :=
  w ∈ uIcc c X ∧ w ∈ uIcc c z ∧ M.len t c w < 1e-7 ∧
    ∀ u ∈ uIcc w z, u ≠ w → Reg t u ∧ M.healthy t u ∧ M.near t u ∧ |M.D t u| ≤ |M.D t z|

/-- At time `t` the point `z` is on the *extended line* of the older line `L = (μ, c, X)`
(Definition 5.3): "The end `c₁` of the walk is in the half-hole of `L`, at a distance less than
`10⁻⁷` from the tip of `L` along the leaf. The number `D` vanishes only beyond this tip, and the
passage is one of the passages of (C5). At the date of `L` the points of the arc of `L` from its
fold to `z` are regular, healthy and not recent." -/
def ExtLineR (t : ℕ) (z : P) (μ : ℕ) (c X : P) : Prop :=
  M.HoleR Reg μ c X ∧ M.C5 μ c X t ∧ (z ∈ uIcc c X ∨ X ∈ uIcc c z) ∧ M.GoodR Reg μ c z ∧
    M.Passage t z ∧ M.healthy t z ∧ (∀ u ∈ uIcc c z, ¬ M.Zero t u) ∧ ∃ w, M.WalkEndR Reg t z c X w

/-- The point is on a line, true or extended. -/
def OnLineR (t : ℕ) (z : P) : Prop :=
  (∃ c, M.TrueLineR Reg t z c) ∨ ∃ μ c X, M.ExtLineR Reg t z μ c X

/-- Time `t` is a *defect* of `u`: (a) the passage is a stop with `|D| < 1.5e-4` and the point is
on no line, or (b) the point is on a true line at a distance less than `r` from its fold. -/
def DefectR (t : ℕ) (u : P) : Prop :=
  M.Passage t u ∧ ((M.stop t u ∧ |M.D t u| < 1.5e-4 ∧ ¬ M.OnLineR Reg t u) ∨
    ∃ c, M.TrueLineR Reg t u c ∧ M.len t u c < r)

end Generic

/-! ### Regular points -/

/-- Time `t` is a defect of `u`. The relation "regular until `s`" that is used for the points of
the leaf at time `t` is "no defect at a time `< s`"; only defects at times `< t` occur. The
readable form of this definition is `ArcModel.defect_iff`. -/
def Defect (t : ℕ) (u : P) : Prop :=
  M.DefectR (fun s v => ∀ s' < s, ∀ _ : s' < t, ¬ Defect s' v) t u
termination_by t

/-- `u` is *regular until time `m`*: it has no defect at a time `< m`. -/
def Regular (m : ℕ) (u : P) : Prop := ∀ t < m, ¬ M.Defect t u

/-- On a true line. -/
abbrev TrueLine := M.TrueLineR M.Regular
/-- Recent points. -/
abbrev Recent := M.RecentR M.Regular
/-- Regular, healthy and not recent arcs. -/
abbrev Good := M.GoodR M.Regular
/-- A line with a side, and its half-hole. -/
abbrev Hole := M.HoleR M.Regular
/-- On an extended line. -/
abbrev ExtLine := M.ExtLineR M.Regular
/-- On a line. -/
abbrev OnLine := M.OnLineR M.Regular

section Congr

variable {M} {R R' : ℕ → P → Prop}

theorem trueLineR_congr {t : ℕ} (h : R t = R' t) : M.TrueLineR R t = M.TrueLineR R' t := by
  funext z c; simp only [TrueLineR, h]

theorem recentR_congr {t : ℕ} (h : ∀ s < t, R s = R' s) : M.RecentR R t = M.RecentR R' t := by
  funext u
  refine propext ⟨?_, ?_⟩
  · rintro ⟨μ, c, h1, h2, h3, h4⟩
    exact ⟨μ, c, by rwa [← trueLineR_congr (h μ h3.2.1)], h2, h3, h4⟩
  · rintro ⟨μ, c, h1, h2, h3, h4⟩
    exact ⟨μ, c, by rwa [trueLineR_congr (h μ h3.2.1)], h2, h3, h4⟩

theorem goodR_congr {t : ℕ} (h : ∀ s ≤ t, R s = R' s) : M.GoodR R t = M.GoodR R' t := by
  funext a b
  simp only [GoodR, h t le_rfl, recentR_congr (M := M) fun s hs => h s hs.le]

theorem extLineR_congr {t : ℕ} (h : ∀ s ≤ t, R s = R' s) : M.ExtLineR R t = M.ExtLineR R' t := by
  funext z μ c X
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, h2, h3, ?_, ?_⟩
    · simpa only [HoleR, h μ h2.1.le] using h1
    · rwa [← goodR_congr (M := M) fun s hs => h s (hs.trans h2.1.le)]
    · simpa only [WalkEndR, h t le_rfl] using h5
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, h2, h3, ?_, ?_⟩
    · simpa only [HoleR, h μ h2.1.le] using h1
    · rwa [goodR_congr (M := M) fun s hs => h s (hs.trans h2.1.le)]
    · simpa only [WalkEndR, h t le_rfl] using h5

theorem defectR_congr {t : ℕ} (h : ∀ s ≤ t, R s = R' s) : M.DefectR R t = M.DefectR R' t := by
  funext u
  simp only [DefectR, OnLineR, trueLineR_congr (M := M) (h t le_rfl), extLineR_congr (M := M) h]

end Congr

/-- The recursion is solved: a defect is a defect in the sense of Definition 5.1, for the relation
"regular until". -/
theorem defect_iff (t : ℕ) (u : P) : M.Defect t u ↔ M.DefectR M.Regular t u := by
  rw [Defect]
  refine iff_of_eq (congrFun (defectR_congr fun s hs => ?_) u)
  funext v
  exact propext ⟨fun h s' hs' => h s' hs' (hs'.trans_le hs), fun h s' hs' _ => h s' hs'⟩

/-! ### Free points, active lines, durable arcs -/

/-- `q` is *free until time `m`*: at no time `≤ m` is it at a distance less than `H` from a true
(regular) fold of its leaf. -/
def Free (m : ℕ) (q : P) : Prop :=
  ∀ t ≤ m, ∀ c, M.Fold t c → M.Regular t c → M.H t c ≤ M.len t q c

/-- `q` is, at time 142, at distance at least `4e-3` from the ends of `S⁺`. -/
def Central (q : P) : Prop := 4e-3 ≤ M.len 142 ⊥ q ∧ 4e-3 ≤ M.len 142 q ⊤

/-- One of the ends of the process of (C7) occurs at time `t`. -/
def EndAt (μ : ℕ) (c X : P) (t : ℕ) : Prop := M.end1 μ c X t ∨ M.end2 μ c X t ∨ M.end3 μ c X t

/-- The line is *active until `m`*: the process of (C7) meets none of its ends at a time `< m`. -/
def Active (μ : ℕ) (c X : P) (m : ℕ) : Prop := ∀ t, μ < t → t < m → ¬ M.EndAt μ c X t

/-- No fold has appeared in the half-hole between the date `μ` of the line and `m` (excluded). -/
def HoleFree (μ : ℕ) (c X : P) (m : ℕ) : Prop :=
  ∀ t, μ < t → t < m → ∀ u ∈ uIcc c X, ¬ M.Fold t u

/-- The situation in which the facts (C7) are applied at time `t`: the half-hole is regular,
healthy and not recent at the date of the line, the line is active until `t`, and no fold has
appeared in the half-hole before `t`. -/
structure Follow (μ : ℕ) (c X : P) (t : ℕ) : Prop where
  hole : M.Hole μ c X
  good : M.Good μ c X
  active : M.Active μ c X t
  free : M.HoleFree μ c X t

/-- Definition 5.9: the arc `Γ` is *durable from time `n₀` on*. The sub-arcs `Γ(t)`, `t > n₀`, are
the closed arcs `[a t, b t]`. For every `t > n₀` for which `Γ(t)` has no fold until time `t - 1`:
if `Γ(t)` is contained in `{|D| < 10⁻³}`, it has length at least `4.5e-4` and its points are
healthy; and if it contains a point `u` with `|D| < d₀`, then `u` is in an arc of healthy points
of `Γ(t) ∩ {|D| < 10⁻³}` of length at least `4.5e-4`. -/
def Durable (n₀ : ℕ) (Γ : Set P) : Prop :=
  ∃ a b : ℕ → P, (∀ t, n₀ < t → a t ≤ b t ∧ Icc (a t) (b t) ⊆ Γ) ∧
    (∀ s t, n₀ < s → s ≤ t → Icc (a t) (b t) ⊆ Icc (a s) (b s)) ∧
    ∀ t, n₀ < t → M.NoFoldBefore t (Icc (a t) (b t)) →
      ((∀ u ∈ Icc (a t) (b t), M.near t u ∧ |M.D t u| < 1e-3) →
        4.5e-4 ≤ M.len t (a t) (b t) ∧ ∀ u ∈ Icc (a t) (b t), M.healthy t u) ∧
      ∀ u ∈ Icc (a t) (b t), M.Passage t u → ∃ a' b', u ∈ Icc a' b' ∧
        Icc a' b' ⊆ Icc (a t) (b t) ∧ 4.5e-4 ≤ M.len t a' b' ∧
        ∀ v ∈ Icc a' b', M.near t v ∧ |M.D t v| < 1e-3 ∧ M.healthy t v

/-! ### Starts of blocks -/

/-- At time `s` the point `u` is on a line, true or extended, at distance `d` from its fold. -/
def AtDist (s : ℕ) (u : P) (d : ℝ) : Prop :=
  (∃ c, M.TrueLine s u c ∧ d = M.len s u c) ∨
    ∃ μ c X, M.ExtLine s u μ c X ∧ d = M.vdist μ c X s u

/-- A block of `u` starts at time `s` at distance `d` from the fold of a line. -/
def Start (s : ℕ) (u : P) (d : ℝ) : Prop := M.stop s u ∧ M.AtDist s u d

/-- `u` is regular until `t` and, at each earlier start from a true line, the arc from `u` to the
fold contains no recent point. This is what the model of (C4)(2), and hence (C6), assumes. By
Lemma 5.11 every regular point has this property, see `ArcModel.controlled`. -/
def Controlled (t : ℕ) (u : P) : Prop :=
  M.Regular t u ∧ ∀ μ < t, ∀ c, M.stop μ u → M.TrueLine μ u c → ∀ v ∈ uIcc u c, ¬ M.Recent μ v

/-- The two possible guarantees of (C7) for an arc `[a, b]` of the half-hole of a line of time
`μ`: at least 41 steps have passed at time `t`; since the start, the arc has remained at distance
larger than `2e-9` from every fold; and it has not come closer than `3e-5` to a fold during the
last 41 steps. -/
def Safe (μ t : ℕ) (a b : P) : Prop :=
  μ + 41 ≤ t ∧ ∀ u ∈ uIcc a b, ∀ s d, μ < s → s ≤ t → M.AtDist s u d →
    2e-9 < d ∧ (d < 3e-5 → s + 41 ≤ t)

/-- The situation of (C7)(4): "Suppose that the tip is in front of a fold, or that `c'` is in the
image of the arc `[0, 1e-9]`, and that `ℓ ≥ 1.2e-3`." -/
def LongPassage (μ : ℕ) (c X : P) (t : ℕ) : Prop :=
  1.2e-3 ≤ M.len t c (M.cut μ c X t) ∧
    (M.inFront μ c X t ∨ ∃ s ∈ uIcc c X, M.Zero t s ∧ M.len μ c s ≤ 1e-9)

/-- The points `z` of (C7)(6), as in the table before (C7)(1): their distance from `c` is `δ` if 22
to 31 steps have passed, "any distance in `[r, δ]`" if 32 to 37 steps have passed, and `r` if 38 or
more steps have passed. -/
def TipPoint (μ : ℕ) (c : P) (t : ℕ) (y : P) : Prop :=
  (μ + 22 ≤ t ∧ t ≤ μ + 31 ∧ M.len μ c y = δ) ∨
    (μ + 32 ≤ t ∧ t ≤ μ + 37 ∧ r ≤ M.len μ c y ∧ M.len μ c y ≤ δ) ∨
    (μ + 38 ≤ t ∧ M.len μ c y = r)

/-- At time `t` we walk from `z` towards the tip of the line `(μ, c, X)`, that is, `|D|` decreases
from `z` in the direction of `c`; the points met before `w` are healthy and `D` does not vanish
there; and `w` is in the half-hole. -/
structure WalkToHole (μ : ℕ) (c X : P) (t : ℕ) (z w : P) : Prop where
  passage : M.Passage t z
  healthy : M.healthy t z
  side : z ∈ uIcc c X ∨ X ∈ uIcc c z
  mem_hole : w ∈ uIcc c X
  mem : w ∈ uIcc c z
  arc : ∀ u ∈ uIcc w z, M.near t u ∧ |M.D t u| ≤ |M.D t z| ∧
    (u ≠ w → M.healthy t u ∧ M.D t u ≠ 0)
  decr : ∀ᶠ v in 𝓝 z, v ∈ uIcc c z → v ≠ z → |M.D t v| < |M.D t z|

end ArcModel

end HenonNewhouse.Arcs
