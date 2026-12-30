import HenonNewhouse.Arcs.Returns

/-!
# Lemma 8.5 (`le:young`), parts (1) and (3): young tips

Let `W` be an arc of points that are free at the times `< m`, and let `Λ ⊇ W` be an arc of points
that are regular until `m` and that has one end in common with `W`. A point of `Λ` is bad if it is
recent or not healthy at time `m`. The point `u` of `Λ` at which the bad points begin started 22 to
37 steps earlier very close to the fold `c''` of a true line, and the arc is on its way to the tip
of this line (part (1)). If `W` is between `u` and a fold `c` of time `m`, then `u` is at distance
at least `1.4e-4` from `c` (part (3), from Lemma 5.18(2)).

In the model `W` is the arc `uIcc p q`, and `Λ` is the arc `uIcc p z`, with `q` between `p` and `z`.
So `p` is the common end, and `q` is the end of `W` on the side of `u`. In part (1) `W` is free at
the times `< m` only: at time `m = n` the points of the hole `U ⊆ W` are in the band of a fold. In
part (3) `W` is on one side of a fold of time `m`, so `m < n`, and `W` is free until `m`.

Part (2) of the lemma says that the image of `Λ` is a graph over the abscissa. It is not expressed
in the model.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

/-- "We call a point of `Λ` bad if it is recent or not healthy at time `m`. Suppose that there are
bad points. We go along `Λ`, starting from `W`, and let `u` be the end of the part without bad
points. So `u` is bad, or there are bad points as close to `u` as we want." Here `Λ = uIcc p z`, and
we start from `p`. -/
def FirstBad (M : ArcModel P) (m : ℕ) (p z u : P) : Prop :=
  u ∈ uIcc p z ∧ (∀ w ∈ uIcc p u, w ≠ u → M.healthy m w ∧ ¬ M.Recent m w) ∧
    ∃ᶠ w in 𝓝 u, w ∈ uIcc u z ∧ ¬ (M.healthy m w ∧ ¬ M.Recent m w)

/-- If there are bad points, there is a point `u` at which they begin. -/
theorem exists_firstBad {m : ℕ} {p z u₀ : P} (h : u₀ ∈ uIcc p z)
    (hb : ¬ (M.healthy m u₀ ∧ ¬ M.Recent m u₀)) : ∃ u, M.FirstBad m p z u := by
  rcases first_bad (fun u => M.healthy m u ∧ ¬ M.Recent m u) p z with h' | ⟨u, h1, h2, h3⟩
  · exact absurd (h' u₀ h) hb
  · exact ⟨u, h1, h2, h3⟩

/-- A first bad point satisfies the definition. -/
theorem firstBad_of_first {m : ℕ} {p z u : P} (h : u ∈ uIcc p z)
    (hb : ¬ (M.healthy m u ∧ ¬ M.Recent m u))
    (h1 : ∀ w ∈ uIcc p u, w ≠ u → M.healthy m w ∧ ¬ M.Recent m w) : M.FirstBad m p z u :=
  ⟨h, h1, frequently_iff.2 fun hN => ⟨u, mem_of_mem_nhds hN, left_mem_uIcc, hb⟩⟩

/-- The conclusion of Lemma 8.5(1) (`le:young`): `(μ, c, X)` is the line of the young tip, `u` is
the point of `Λ` at which the bad points begin, `v` is the point at distance `δ` from the fold, `q`
is the end of `W` on the side of `u`, and `z` is the other end of `Λ`. -/
structure YoungTip (M : ArcModel P) (m : ℕ) (q z u : P) (μ : ℕ) (c X v : P) : Prop where
  /-- `(c, X)` is the half-hole of a true line of time `μ`, on the side of `q` -/
  hole : M.Hole μ c X
  /-- the half-hole is healthy and not recent, "so (C5) and (C7) apply" -/
  follow : M.Follow μ c X m
  /-- "The point `u` started 22 to 37 steps earlier" -/
  steps : μ + 22 ≤ m ∧ m ≤ μ + 37
  /-- the start of `u` is a stop on the true line of `c` -/
  start : M.stop μ u ∧ M.TrueLine μ u c
  /-- "at a distance between `r` and `δ`, from the fold `c''` of a true line" -/
  dist : r ≤ M.len μ c u ∧ M.len μ c u ≤ δ
  /-- if `u` itself is bad, it is still in the same block, and `d < δ` -/
  block : ¬ (M.healthy m u ∧ ¬ M.Recent m u) → M.BlockFrom μ m u ∧ M.len μ c u < δ
  /-- "It is between `c''` and `W`" -/
  between : u ∈ uIcc c q ∧ u ≠ q
  /-- "the points of `Λ` beyond `u` are between `c''` and `u`", and `c''` is not in `Λ` -/
  beyond : z ∈ uIcc c u ∧ z ≠ c
  /-- "The point `v` at distance `δ` from `c''` is between `u` and `W`, where `v = u` is possible"
  -/
  point : v ∈ uIcc u q ∧ M.len μ c v = δ
  /-- `X''*` is between `v` and `q` -/
  star : X ∈ uIcc v q
  /-- "(C5)(4) applies to it": `v` is healthy at time `m`, with `|D(v)| ≤ 8.4e-4` -/
  healthy : M.near m v ∧ M.healthy m v ∧ |M.D m v| ≤ 8.4e-4

variable (F : M.Facts)

include F in
/-- A point that is free at the times `< m` is not recent at time `m`, and it is healthy if it is
at `|D| < 1e-3`. -/
theorem good_of_free_before {m : ℕ} {q : P} (hq : ∀ s < m, M.Free s q) (hr : M.Regular m q)
    (hn : M.near m q) (hd : |M.D m q| < 1e-3) : M.healthy m q ∧ ¬ M.Recent m q := by
  have hδ : δ = 2e-8 := rfl
  constructor
  · by_contra h
    obtain ⟨μ, c, hL, hl, hB, -⟩ := F.unhealthy m q (controlled F hr) hn hd h
    have := (hq μ hB.2.1).le_len F le_rfl hL
    linarith
  · rintro ⟨μ, c, hL, hl, hB, -⟩
    have := (hq μ hB.2.1).le_len F le_rfl hL
    linarith

include F in
/-- The point at which the bad points of `Λ` begin is not in `W`. So we can start from the
end `q` of `W`. At time `m = n`, or if `W` is at a passage, the points of `W` are at `|D| < 1e-3`.
-/
theorem FirstBad.beyond {m : ℕ} {p q z u : P} (hW : ∀ w ∈ uIcc p q, ∀ s < m, M.Free s w)
    (hWD : ∀ w ∈ uIcc p q, M.near m w ∧ |M.D m w| < 1e-3) (hq : q ∈ uIcc p z)
    (hreg : ∀ w ∈ uIcc p z, M.Regular m w) (hu : M.FirstBad m p z u) : M.FirstBad m q z u := by
  obtain ⟨h1, h2, h3⟩ := hu
  have hgood : ∀ w ∈ uIcc p q, M.healthy m w ∧ ¬ M.Recent m w := fun w hw =>
    good_of_free_before F (hW w hw) (hreg w (by btw)) (hWD w hw).1 (hWD w hw).2
  have huq : u ∈ uIcc q z := by
    by_contra h
    have hu : u ∈ uIcc p q := by btw
    have hne : u ≠ q := by rintro rfl; exact h left_mem_uIcc
    -- the points close to `u` are in `W`
    have hev : ∀ᶠ w in 𝓝 u, M.len m u w < M.len m u q :=
      (M.continuous_len m u).continuousAt.eventually_lt continuousAt_const
        (by rw [len_self]; exact len_pos hne)
    obtain ⟨w, ⟨hw, hb⟩, hl⟩ := (h3.and_eventually hev).exists
    have h4 : q ∉ uIcc u w := fun h5 => by
      have : M.len m u q ≤ M.len m u w := len_mono left_mem_uIcc h5
      linarith
    exact hb (hgood w (by btw))
  exact ⟨huq, fun w hw => h2 w (by btw), h3⟩

include F in
/-- **Lemma 8.5(1) (`le:young`)**, starting from the end `q` of `W`. Only the freeness of `q` is
used. -/
theorem youngTip_of_firstBad {m : ℕ} {q z u : P} (hq : ∀ s < m, M.Free s q)
    (hreg : ∀ w ∈ uIcc q z, M.Regular m w) (hu : M.FirstBad m q z u)
    (hD : ∀ w ∈ uIcc q u, M.near m w ∧ |M.D m w| ≤ 8.4e-4) :
    ∃ μ c X v, M.YoungTip m q z u μ c X v := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  obtain ⟨huz, hgood, hfr⟩ := hu
  obtain ⟨hnu, hDu⟩ := hD u right_mem_uIcc
  -- a bad point `w`: the point `u` itself, or a point close to `u`
  obtain ⟨w, hwz, hbad, hnw, hDw, hlim, hwu⟩ : ∃ w ∈ uIcc u z,
      ¬ (M.healthy m w ∧ ¬ M.Recent m w) ∧ M.near m w ∧ |M.D m w| < 1e-3 ∧
      (∀ s < m, ∀ c, M.Fold s c → M.len s c w < δ → M.len s c u ≤ δ) ∧
      (¬ (M.healthy m u ∧ ¬ M.Recent m u) → w = u) := by
    by_cases hb : M.healthy m u ∧ ¬ M.Recent m u
    · have e1 := F.near_margin m u (hreg u huz) hb.1 hnu (by linarith)
      have e2 := eventually_abs_lt F (B := 1e-3) hnu (by linarith)
      obtain ⟨w, ⟨hw, hb'⟩, h1, h2, h3⟩ :=
        (hfr.and_eventually (e1.and (e2.and (eventually_fold_dist F m u δ)))).exists
      exact ⟨w, hw, hb', h1, h2, h3, fun h => absurd hb h⟩
    · exact ⟨u, left_mem_uIcc, hb, hnu, by linarith, fun s _ c _ h => h.le, fun _ => rfl⟩
  have hwR : M.Regular m w := hreg w (by btw)
  -- the start of the present block of `w`
  obtain ⟨μ, c, hL, hd, hB, h37⟩ : ∃ μ c, M.TrueLine μ w c ∧ M.len μ w c < δ ∧
      M.BlockFrom μ m w ∧ m ≤ μ + 37 := by
    by_cases hh : M.healthy m w
    · have hrec : M.Recent m w := by by_contra h; exact hbad ⟨hh, h⟩
      obtain ⟨μ, c, h1, h2, h3, h4⟩ := hrec
      exact ⟨μ, c, h1, h2, h3, by omega⟩
    · obtain ⟨μ, c, h1, h2, h3, h4, -⟩ := F.unhealthy m w (controlled F hwR) hnw hDw hh
      exact ⟨μ, c, h1, h2, h3, h4⟩
  have hμ : μ < m := hB.2.1
  have hrw : r ≤ M.len μ w c := hwR.r_le hL hμ
  have hrc := (hL.2 c right_mem_uIcc).1
  have hH := F.H_bounds μ c hL.1 hrc
  -- `c` is not on the arc from `q` to `z`, because its points are regular until `m`
  have hc : c ∉ uIcc q z := fun h => not_regular_of_trueLine hL hμ (hreg c h)
  -- it is not beyond `q`, because `q` is free
  have hqH := (hq μ hμ).le_len F le_rfl hL
  have hqw : q ∉ uIcc w c := fun h => by
    have : M.len μ q c ≤ M.len μ w c := len_mono h right_mem_uIcc
    linarith
  have hwq : w ∈ uIcc c q := by btw using huz hwz hc hqw
  have hzw : z ∈ uIcc c w := by btw using huz hwz hc hqw
  have huc : u ∈ uIcc c q := by btw using huz hwz hc hqw
  have huw : u ∈ uIcc w q := by btw using huz hwz
  have hlu : M.len μ c u ≤ δ := hlim μ hμ c hL.1 (by rwa [len_comm])
  have huq : u ≠ q := by
    rintro rfl
    rw [len_comm] at hqH
    linarith
  -- the half-hole on the side of `q`, and (C5), (C7) for it
  obtain ⟨X, hX, hLX⟩ := exists_hole (hq μ hμ) le_rfl hL.1 hrc (by linarith)
  have hwX : w ∈ uIcc c X := by
    refine mem_of_len_le (M := M) (t := μ) hX hwq ?_
    rw [hLX.2.2, len_comm]; linarith
  have huX : u ∈ uIcc c X := by
    refine mem_of_len_le (M := M) (t := μ) hX huc ?_
    rw [hLX.2.2]; linarith
  have hregX : ∀ y ∈ uIcc w X, M.Regular m y := fun y hy =>
    hreg y (by btw using hy hwX hX huz hwz hwq huc)
  have h8 : μ + 7 < m := by
    by_contra h
    have := F.no_return μ m w w (hL.2 w left_mem_uIcc).2.2 hnw hDw hμ (not_lt.1 h)
    rw [len_self] at this
    linarith
  have hgX : M.Good μ c X := by
    refine good_of_free F (hq (m - 1) (by omega)) (by omega) hLX hX
      ((noFoldBefore_of_regular F fun y hy =>
        hreg y (by btw using hy hwX hX huz hwz hwq huc)).mono (Nat.sub_le m 1) Subset.rfl)
      (Or.inl right_mem_uIcc) fun y hy => ?_
    by_cases h : y ∈ uIcc w X
    · exact (hregX y h).mono hμ.le
    · exact (hL.2 y (by btw using hy h hwX)).1
  have hF : M.Follow μ c X m := follow_of_early F hLX hgX (by rwa [len_comm])
    (fun y hy _ _ hs => not_fold_of_regular F (hregX y hy) hs) (by omega)
  -- the point `v`
  obtain ⟨v, hv, hvl⟩ := exists_len (M := M) (t := μ) (c := c) (q := X) (h := δ)
    (by linarith) (by rw [hLX.2.2]; linarith)
  have hvq : v ∈ uIcc c q := by btw using hv hX
  have huv : u ∈ uIcc c v := mem_of_len_le (M := M) (t := μ) hvq huc (by rw [hvl]; exact hlu)
  have hvu : v ∈ uIcc u q := by btw using huv hvq
  have hvh : M.healthy m v := by
    by_cases h : v = u
    · by_contra hh
      have h1 : w = u := hwu fun h2 => hh (h ▸ h2.1)
      rw [len_comm, h1, ← h, hvl] at hd
      exact lt_irrefl _ hd
    · exact (hgood v (by btw using hvu) h).1
  obtain ⟨hnv, hDv⟩ := hD v (by btw using hvu)
  have h22 : μ + 22 ≤ m := by
    have h1 : M.len μ v c = δ := by rw [len_comm]; exact hvl
    exact F.arrival_late μ m v c (hF.stop F hv) (hF.trueLine F hv)
      (hgX.sub hv left_mem_uIcc) h1.ge (by rw [h1]; linarith) hμ hnv (by linarith)
  refine ⟨μ, c, X, v, hLX, hF, ⟨h22, h37⟩, ⟨hF.stop F huX, hF.trueLine F huX⟩, ⟨?_, hlu⟩,
    fun h => ?_, ⟨huc, huq⟩, ⟨by btw using huz hzw hwz huc hwq hc, ?_⟩, ⟨hvu, hvl⟩,
    by btw using hv hX hvq, hnv, hvh, hDv⟩
  · rw [len_comm] at hrw
    exact hrw.trans (len_mono left_mem_uIcc (by btw using huw hwq))
  · have h1 := hwu h
    rw [← h1]
    exact ⟨hB, by rwa [len_comm]⟩
  · rintro rfl
    exact hc right_mem_uIcc

include F in
/-- **Lemma 8.5(1) (`le:young`).** Let `W = uIcc p q` be an arc of points that are free at the
times `< m`, and at `|D| < 1e-3` at time `m`. Let `Λ = uIcc p z` be an arc that contains `W`,
whose points are regular until `m`. Let `u` be the point of `Λ` at which the bad points
begin, starting from `W`, and suppose that `|D| ≤ 8.4e-4` between `W` and `u`. Then
`u` belongs to a young tip: see `ArcModel.YoungTip` for the list of assertions. -/
theorem young_one {m : ℕ} {p q z u : P} (hW : ∀ w ∈ uIcc p q, ∀ s < m, M.Free s w)
    (hWD : ∀ w ∈ uIcc p q, M.near m w ∧ |M.D m w| < 1e-3) (hq : q ∈ uIcc p z)
    (hreg : ∀ w ∈ uIcc p z, M.Regular m w) (hu : M.FirstBad m p z u)
    (hD : ∀ w ∈ uIcc q u, M.near m w ∧ |M.D m w| ≤ 8.4e-4) :
    ∃ μ c X v, M.YoungTip m q z u μ c X v :=
  youngTip_of_firstBad F (hW q right_mem_uIcc) (fun w hw => hreg w (by btw))
    (hu.beyond F hW hWD hq hreg) hD

include F in
/-- "By (C5)(4) the part of the half-hole between the end zone and `u` is shorter than `6e-8`." The
point `e` is the end of the end zone. -/
theorem YoungTip.end_close {m : ℕ} {q z u : P} {μ : ℕ} {c X v : P}
    (hT : M.YoungTip m q z u μ c X v) (hvR : M.Regular m v) :
    ∃ e ∈ uIcc c u, M.len μ c e = r ∧ M.len m e u < 6e-8 := by
  have hr : r = 1e-11 := rfl
  obtain ⟨huc, -⟩ := hT.between
  obtain ⟨hvu, hvl⟩ := hT.point
  have hXs := hT.star
  obtain ⟨hnv, hvh, hDv⟩ := hT.healthy
  obtain ⟨e, he, hel⟩ := exists_len (M := M) (t := μ) (c := c) (q := u) (h := r)
    (by norm_num [hr]) hT.dist.1
  have huv : u ∈ uIcc c v := by btw using huc hvu
  have hvX : v ∈ uIcc c X := by btw using huc hvu hXs
  have hev : e ∈ uIcc c v := by btw using he huv
  have h1 : M.len m e v < 6e-8 := F.c5_young μ c X m v e hT.hole hT.follow.good hT.steps.1
    hT.steps.2 hvX hvl hnv (frequently_self ⟨hvR, hvh, hnv⟩) (by linarith) hev hel.ge
  exact ⟨e, he, hel, (len_mono left_mem_uIcc (by btw using he huv)).trans_lt h1⟩

include F in
/-- **Lemma 8.5(3) (`le:young`).** Suppose that `W` is between `u` and a true fold `c'` of time
`m`, on the line of `c'`, and that the distance from `u` to `c'` is at most `4e-4`. Then this
distance is at least `1.4e-4`.

"We apply Lemma 5.18(2) (`le:c72`) at time `m` to `L''`, `q` and `c' = c`." That `W` is on the line
of `c'` is used in the following form: the points between the end `q` of `W` and `c'` are regular
until `m`, and `|D(q)| ≤ 1.067 d₀ < 3.3e-4`. -/
theorem YoungTip.far {m : ℕ} {q z u : P} {μ : ℕ} {c X v c' : P} (hC : M.Central q)
    (hq : M.Free m q) (hreg : ∀ w ∈ uIcc q z, M.Regular m w) (hqn : M.near m q)
    (hDq : |M.D m q| < 3.3e-4) (hT : M.YoungTip m q z u μ c X v) (hc' : M.Fold m c')
    (hline : ∀ w ∈ uIcc q c', M.Regular m w) (hqc : q ∈ uIcc u c')
    (hl : M.len m u c' ≤ 4e-4) : 1.4e-4 ≤ M.len m u c' := by
  have hr : r = 1e-11 := rfl
  have hH' := F.H_bounds m c' hc' (hline c' right_mem_uIcc)
  have hqh := hq.healthy F (hreg q left_mem_uIcc) hqn (by linarith)
  have hμ : μ < m := by have := hT.steps; omega
  obtain ⟨huc, huq⟩ := hT.between
  obtain ⟨hvu, hvl⟩ := hT.point
  have hXs := hT.star
  have hzu := hT.beyond.1
  have hvz : ∀ w ∈ uIcc v q, w ∈ uIcc q z := fun w hw => by btw using hw hvu huc hzu
  obtain ⟨e, he, hel, heu⟩ := hT.end_close F (hreg v (hvz v left_mem_uIcc))
  have hX : X ∈ uIcc c q := by btw using hXs hvu huc
  have hqc' : q ∈ uIcc c c' := by btw using hqc huc huq
  have huc' : u ∈ uIcc e c' := by btw using he huc hqc huq
  have hec' : e ∈ uIcc c c' := by btw using he huc hqc huq
  -- "by (C7)(1) no point of the half-hole has been a fold since `μ`"
  have hnf : ∀ w ∈ uIcc c q, r ≤ M.len μ c w → ∀ s < m, ¬ M.Fold s w := by
    intro w hw hwr s hs hf
    by_cases h : w ∈ uIcc c X
    · have hg := hT.follow.good w h
      rcases lt_trichotomy s μ with h1 | rfl | h1
      · exact not_fold_of_regular F hg.1 h1 hf
      · have h2 := trueLine_unique F (trueLine_self hf hg.1 hg.2.1) (hT.follow.trueLine F h)
        rw [h2, len_self] at hwr
        norm_num [hr] at hwr
      · exact hT.follow.free s h1 hs w h hf
    · exact not_fold_of_regular F (hreg w (hvz w (by btw using hw h hX hXs))) hs hf
  -- "the arc from `c''` to `c` without the end zone is shorter than `4e-4 + 6e-8 < 4.5e-4`"
  have hlen : ∀ w ∈ uIcc c c', r ≤ M.len μ c w → M.len m w c' < 4.5e-4 := fun w hw hwr => by
    have h1 : e ∈ uIcc c w := mem_of_len_le (M := M) (t := μ) hw hec' (by rw [hel]; exact hwr)
    have h2 : M.len m w c' ≤ M.len m e c' := len_mono (by btw using h1 hw) right_mem_uIcc
    rw [len_add huc'] at h2
    linarith
  have h1 := band_far F hC hq hqh hqn hDq hT.hole hT.follow.good hμ hX hnf hc' hqc' hline hlen e
    (by btw using he huc hvu hXs) (by rw [hel]; norm_num [hr])
  rw [len_add huc'] at h1
  linarith

include F in
/-- **Lemma 8.5(3) (`le:young`)**, with all hypotheses of the lemma: `W = uIcc p q` is free until
`m`, `Λ = uIcc p z`, and `W` is between `u` and the fold `c'` of time `m`. -/
theorem young_three {m : ℕ} {p q z u c' : P} (hC : M.Central q) (hW : ∀ w ∈ uIcc p q, M.Free m w)
    (hWD : ∀ w ∈ uIcc p q, M.near m w ∧ |M.D m w| < 3.3e-4) (hq : q ∈ uIcc p z)
    (hreg : ∀ w ∈ uIcc p z, M.Regular m w) (hu : M.FirstBad m p z u)
    (hD : ∀ w ∈ uIcc q u, M.near m w ∧ |M.D m w| ≤ 8.4e-4) (hc' : M.Fold m c')
    (hline : ∀ w ∈ uIcc q c', M.Regular m w) (hqc : q ∈ uIcc u c')
    (hl : M.len m u c' ≤ 4e-4) : 1.4e-4 ≤ M.len m u c' := by
  obtain ⟨μ, c, X, v, hT⟩ := young_one F (fun w hw s hs => (hW w hw).mono hs.le)
    (fun w hw => ⟨(hWD w hw).1, by linarith [(hWD w hw).2]⟩) hq hreg hu hD
  exact hT.far F hC (hW q right_mem_uIcc) (fun w hw => hreg w (by btw))
    (hWD q right_mem_uIcc).1 (hWD q right_mem_uIcc).2 hc' hline hqc hl

end ArcModel

end HenonNewhouse.Arcs
