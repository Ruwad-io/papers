import HenonNewhouse.Arcs.Basic

/-!
# Lemmas 5.11 (`le:44A`), 5.12 (`le:44B`), 5.13 (`le:tiplen`) and 5.14 (`le:extend`)

* `ArcModel.not_recent_of_arc`: an arc of healthy regular points that ends at a regular fold
  and starts at a stop or at a free point contains no recent point.
* `ArcModel.controlled`: consequently every regular point satisfies the hypothesis of (C6).
* `ArcModel.good_of_free`: a half-hole, or an arc in front of a tip, consists of healthy points
  that are not recent.
* `ArcModel.good_beyond`, `ArcModel.good_of_extLine`: the same conclusion for an arc that goes
  *beyond* the free point `q` (Lemma 5.14). Step 1 needs it when the walk reaches `q` (case 1a).
* `ArcModel.tip_length`: the distance to the tip, if the walk ends very close to it.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

theorem Regular.mono {s t : ℕ} {u : P} (h : M.Regular t u) (hst : s ≤ t) : M.Regular s u :=
  fun s' hs' => h s' (hs'.trans_le hst)

theorem Free.mono {s t : ℕ} {q : P} (h : M.Free t q) (hst : s ≤ t) : M.Free s q :=
  fun s' hs' => h s' (hs'.trans hst)

theorem NoFoldBefore.mono {s t : ℕ} {A B : Set P} (h : M.NoFoldBefore t A) (hst : s ≤ t)
    (hBA : B ⊆ A) : M.NoFoldBefore s B := fun u hu s' hs' => h u (hBA hu) s' (hs'.trans_le hst)

theorem TrueLineR.sub {R : ℕ → P → Prop} {t : ℕ} {z c u : P} (h : M.TrueLineR R t z c)
    (hu : u ∈ uIcc z c) : M.TrueLineR R t u c := ⟨h.1, fun v hv => h.2 v (by btw)⟩

theorem GoodR.sub {R : ℕ → P → Prop} {t : ℕ} {a b a' b' : P} (h : M.GoodR R t a b)
    (ha : a' ∈ uIcc a b) (hb : b' ∈ uIcc a b) : M.GoodR R t a' b' := fun v hv => h v (by btw)

theorem TrueLineR.fine {R : ℕ → P → Prop} {t : ℕ} {z c : P} (h : M.TrueLineR R t z c) :
    M.Fine t z c := fun u hu =>
  ⟨(h.2 u hu).2.1, (h.2 u hu).2.2.1, (h.2 u hu).2.2.2.le.trans (by norm_num [d₀])⟩

/-- A regular fold has a defect at its own time. -/
theorem not_regular_of_trueLine {s t : ℕ} {z c : P} (h : M.TrueLine s z c) (hst : s < t) :
    ¬ M.Regular t c := fun hc => hc s hst <| (M.defect_iff s c).2
  ⟨(h.2 c right_mem_uIcc).2.2, Or.inr ⟨c, h.sub right_mem_uIcc, by rw [len_self]; norm_num [r]⟩⟩

/-- A regular point is never on a true line at a distance less than `r` from the fold. -/
theorem Regular.r_le {s t : ℕ} {z c : P} (hz : M.Regular t z) (h : M.TrueLine s z c) (hst : s < t) :
    r ≤ M.len s z c := by
  by_contra h'
  exact hz s hst <| (M.defect_iff s z).2
    ⟨(h.2 z left_mem_uIcc).2.2, Or.inr ⟨c, h, not_le.1 h'⟩⟩

variable (F : M.Facts)

include F in
/-- Along a true line `|D|` is at most `1.1` times the distance to the fold. -/
theorem abs_le_of_trueLine {t : ℕ} {z c : P} (h : M.TrueLine t z c) :
    |M.D t z| ≤ 1.1 * M.len t z c := by
  have h1 := (F.geom t z c h.fine).1
  rwa [h.1.1.2, sub_zero] at h1

include F in
/-- The definition of a true line agrees with the walk of Definition 5.2: along the arc, `|D|`
decreases from `z` to the fold. -/
theorem Facts.trueLine_abs_le {t : ℕ} {z c u : P} (h : M.TrueLine t z c) (hu : u ∈ uIcc z c) :
    |M.D t u| ≤ |M.D t z| := by
  by_contra hlt
  rw [not_le] at hlt
  have hcont := h.fine.continuousOn F
  have h0 : M.D t c = 0 := h.1.1.2
  have hc : ∀ v ∈ uIcc z c, M.D t v = 0 → v = c := fun v hv hv0 =>
    (h.fine.mono hv right_mem_uIcc).eq_of_D_eq F (hv0.trans h0.symm)
  have hu0 : M.D t u ≠ 0 := fun h' => by
    rw [h', abs_zero] at hlt
    exact absurd hlt (not_lt.2 (abs_nonneg _))
  have hzu : z ≠ u := by rintro rfl; exact lt_irrefl _ hlt
  by_cases hs : ∀ v ∈ uIcc z u, M.D t v ≠ 0
  · -- `D(z)` lies between `D(c) = 0` and `D(u)`
    have hsign := (h.fine.mono left_mem_uIcc hu).sign F hs
    have hmem : M.D t z ∈ uIcc (M.D t u) (M.D t c) := by
      rw [h0, mem_uIcc]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [abs_of_pos h3, abs_of_pos h4] at hlt; exact Or.inr ⟨h3.le, hlt.le⟩
      · rw [abs_of_neg h3, abs_of_neg h4] at hlt; exact Or.inl ⟨by linarith, h3.le⟩
    obtain ⟨v, hv, hv'⟩ := intermediate_value_uIcc
      (hcont.mono fun w hw => (by btw : w ∈ uIcc z c)) hmem
    have := (h.fine.mono left_mem_uIcc (by btw : v ∈ uIcc z c)).eq_of_D_eq F hv'.symm
    subst this
    exact hzu (by btw)
  · push Not at hs
    obtain ⟨v, hv, hv0⟩ := hs
    have := hc v (by btw) hv0
    subst this
    exact hu0 (by rw [show u = v by btw]; exact h0)

include F in
/-- An arc of regular healthy points of length at most `2.6e-4` that starts at a fold is contained
in the passage. -/
theorem fold_arc {t : ℕ} {c v : P} (hc : M.Zero t c)
    (hh : ∀ u ∈ uIcc c v, u ≠ v → M.Regular t u ∧ M.healthy t u)
    (hl : M.len t c v ≤ 2.6e-4) : ∀ u ∈ uIcc c v, M.near t u ∧ |M.D t u| ≤ 1.1 * M.len t c u := by
  have h := arc_near F (t := t) (z := c) (v := v) hc.1 (fun u hu huv _ _ => hh u hu huv)
    (by rw [hc.2, abs_zero]; linarith)
  simpa [hc.2] using h

include F in
/-- The points of a good arc that starts at a regular fold are on the true line of this fold. -/
theorem trueLine_of_good {t : ℕ} {c v : P} (hc : M.Fold t c) (h : M.Good t c v)
    (hl : M.len t c v ≤ 2.6e-4) : M.TrueLine t v c := by
  refine ⟨hc, fun u hu => ?_⟩
  rw [uIcc_comm] at hu
  obtain ⟨h1, h2⟩ := fold_arc F hc.1 (fun w hw _ => ⟨(h w hw).1, (h w hw).2.1⟩) hl u hu
  refine ⟨(h u hu).1, (h u hu).2.1, h1, h2.trans_lt ?_⟩
  have : M.len t c u ≤ M.len t c v := len_mono left_mem_uIcc hu
  norm_num [d₀]; linarith

include F in
/-- **Lemma 5.11 (`le:44A`).** At time `t` consider an arc of points that are healthy and regular
until `t`, from a point `z` to a regular fold `c`. If `z` is at a stop, or free until `t`, the arc
contains no recent point. -/
theorem not_recent_of_arc : ∀ (t : ℕ) (z c : P), M.Fold t c →
    (∀ u ∈ uIcc z c, M.Regular t u ∧ M.healthy t u) → (M.stop t z ∨ M.Free t z) →
    ∀ u ∈ uIcc z c, ¬ M.Recent t u := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  rintro z c hc harc hz w hw ⟨μ, c'', hL, hd, hB, ht⟩
  have hμ : μ < t := hB.2.1
  have hδ : δ = 2e-8 := rfl
  -- at the start, `w` is at a stop, so the arc from `w` to `c''` contains no recent point
  have hnr : ∀ u ∈ uIcc w c'', ¬ M.Recent μ u :=
    IH μ hμ w c'' hL.1 (fun u hu => ⟨(hL.2 u hu).1, (hL.2 u hu).2.1⟩) (Or.inl hB.1)
  have hbd := F.H_bounds μ c'' hL.1 (hL.2 c'' right_mem_uIcc).1
  -- `c''` is not on the arc, ends included
  have h1 : c'' ∉ uIcc z c := fun h => not_regular_of_trueLine hL hμ (harc c'' h).1
  -- `c''` is not beyond `c`
  have h2 : c ∉ uIcc w c'' := fun h => by
    have hg : M.Good μ c'' c := fun u hu =>
      ⟨(hL.2 u (by btw)).1, (hL.2 u (by btw)).2.1, hnr u (by btw)⟩
    have hl : M.len μ c'' c ≤ M.len μ w c'' := len_mono right_mem_uIcc h
    have := F.c7_one μ c'' c t hL.1 hg (by linarith) hμ hc.1
    omega
  -- so `c''` is beyond `z`
  have h3 : z ∈ uIcc w c'' := by btw
  have hLz : M.TrueLine μ z c'' := hL.sub h3
  have hdz : M.len μ z c'' < δ := (len_mono h3 right_mem_uIcc).trans_lt hd
  rcases hz with hz | hz
  · -- `z` is at a stop at time `μ` too
    have hzR : M.Regular t z := (harc z left_mem_uIcc).1
    have hst : M.stop μ z := by
      by_contra hns
      refine hnr z h3 (F.transit μ z ⟨hzR.mono hμ.le, fun ν hν c₁ hs hL₁ => ?_⟩
        (hLz.2 z left_mem_uIcc).2.2 ?_ hns)
      · exact IH ν (hν.trans hμ) z c₁ hL₁.1 (fun u hu => ⟨(hL₁.2 u hu).1, (hL₁.2 u hu).2.1⟩)
          (Or.inl hs)
      · have := abs_le_of_trueLine F hLz
        linarith
    exact F.no_early_stop μ t z c'' hst hLz
      (fun u hu => ⟨(hLz.2 u hu).1, (hLz.2 u hu).2.1, hnr u (by btw)⟩)
      (hzR.r_le hLz hμ) hdz hμ ht hz
  · have := hz μ hμ.le c'' hL.1 (hL.2 c'' right_mem_uIcc).1
    linarith

include F in
/-- Every regular point satisfies the hypothesis of (C4)(2) and (C6) at each of its starts. -/
theorem controlled {t : ℕ} {u : P} (h : M.Regular t u) : M.Controlled t u :=
  ⟨h, fun μ _ c hs hL => not_recent_of_arc F μ u c hL.1
    (fun v hv => ⟨(hL.2 v hv).1, (hL.2 v hv).2.1⟩) (Or.inl hs)⟩

include F in
theorem good_of_stop {t : ℕ} {z c : P} (h : M.TrueLine t z c) (hz : M.stop t z) :
    M.Good t z c := fun u hu => ⟨(h.2 u hu).1, (h.2 u hu).2.1,
  not_recent_of_arc F t z c h.1 (fun v hv => ⟨(h.2 v hv).1, (h.2 v hv).2.1⟩) (Or.inl hz) u hu⟩

include F in
/-- A regular fold is healthy: it is a stop. -/
theorem healthy_of_fold {t : ℕ} {c : P} (hc : M.Fold t c) (hr : M.Regular t c) : M.healthy t c :=
  F.stop_healthy t c (controlled F hr) (F.fold_stop t c hr hc)

theorem trueLine_self {t : ℕ} {c : P} (hc : M.Fold t c) (hr : M.Regular t c)
    (hh : M.healthy t c) : M.TrueLine t c c := by
  refine ⟨hc, fun u hu => ?_⟩
  rw [uIcc_self, mem_singleton_iff] at hu
  subst hu
  exact ⟨hr, hh, hc.1.1, by rw [hc.1.2, abs_zero]; norm_num [d₀]⟩

include F in
/-- "A point that is regular until `t` has not been a regular fold before `t`" (start of the
proof of Lemmas 5.15 (`le:main`) and 5.16 (`le:line`)). -/
theorem not_fold_of_regular {s t : ℕ} {u : P} (h : M.Regular t u) (hst : s < t) : ¬ M.Fold s u :=
  fun hf => not_regular_of_trueLine
    (trueLine_self hf (h.mono hst.le) (healthy_of_fold F hf (h.mono hst.le))) hst h

include F in
theorem not_zero_of_regular {s t : ℕ} {u : P} (h : M.Regular t u) (hst : s < t) :
    ¬ M.Zero s u := by
  classical
  intro hz
  have hex : ∃ s', M.Zero s' u := ⟨s, hz⟩
  have hle : Nat.find hex ≤ s := Nat.find_min' hex hz
  exact not_fold_of_regular F h (hle.trans_lt hst)
    ⟨Nat.find_spec hex, fun s' hs' => Nat.find_min hex hs'⟩

include F in
/-- A zero of `D` that is regular is a fold. -/
theorem fold_of_zero {t : ℕ} {u : P} (h : M.Regular t u) (hz : M.Zero t u) : M.Fold t u :=
  ⟨hz, fun _ hs => not_zero_of_regular F h hs⟩

include F in
theorem noFoldBefore_of_regular {t : ℕ} {A : Set P} (h : ∀ u ∈ A, M.Regular t u) :
    M.NoFoldBefore t A := fun u hu _ hs => not_fold_of_regular F (h u hu) hs

include F in
/-- A closed condition on the distance to an earlier fold passes to the limit: if points `w` as
close to `i` as we want are at distance less than `ρ` from folds of times `< t`, so is `i`, up to
equality. -/
theorem eventually_fold_dist (t : ℕ) (i : P) (ρ : ℝ) :
    ∀ᶠ w in 𝓝 i, ∀ s < t, ∀ c, M.Fold s c → M.len s c w < ρ → M.len s c i ≤ ρ := by
  have h : ∀ s ∈ Finset.range t, ∀ᶠ w in 𝓝 i, ∀ c ∈ {c | M.Fold s c}, M.len s c w < ρ →
      M.len s c i ≤ ρ := fun s _ => by
    refine (eventually_all_finite (F.finite_folds s)).2 fun c _ => ?_
    by_cases hc : M.len s c i ≤ ρ
    · exact Eventually.of_forall fun _ _ => hc
    · filter_upwards [continuousAt_const.eventually_lt (M.continuous_len s c).continuousAt
        (not_le.1 hc)] with w hw hw'
      exact absurd hw' (not_lt.2 (le_of_lt hw))
  filter_upwards [(Finset.eventually_all _).2 h] with w hw s hs c hc
  exact hw s (Finset.mem_range.2 hs) c hc

include F in
/-- **The first bad point in front of a fold.** Let `(μ, cL, X)` be a line, and let `e` be a point
in its half-hole, or beyond, provided that at time `t` the passage is one of the passages of (C5)
and `e` is at distance less than `3.59e-4` from the tip. Suppose that the arc from `cL` to `e` is
regular until `μ`, but contains a point that is not healthy or is recent. Then the first such
points `w` started, at most 31 steps earlier, at a distance less than `δ` from a true fold `c''`
that is beyond `e`. -/
theorem bad_start {t μ : ℕ} {cL X e : P} (hL : M.Hole μ cL X)
    (hside : e ∈ uIcc cL X ∨ (X ∈ uIcc cL e ∧ M.C5 μ cL X t ∧ M.len t cL e < 3.59e-4))
    (hreg : ∀ u ∈ uIcc cL e, M.Regular μ u) (hbad : ¬ M.Good μ cL e) :
    ∃ i ∈ uIcc cL e, (∀ u ∈ uIcc cL i, u ≠ i → M.healthy μ u ∧ ¬ M.Recent μ u) ∧
      M.len μ cL i ≤ 4.75e-5 ∧
      ∃ᶠ w in 𝓝 i, w ∈ uIcc i e ∧ ∃ ν c'', M.stop ν w ∧ M.TrueLine ν w c'' ∧ M.len ν w c'' < δ ∧
        ν < μ ∧ μ ≤ ν + 31 ∧ e ∈ uIcc cL c'' ∧ e ≠ c'' ∧ cL ∉ uIcc w c'' := by
  have hδ : δ = 2e-8 := rfl
  have hHL := F.H_bounds μ cL hL.1 hL.2.1
  rcases first_bad (fun u => M.healthy μ u ∧ ¬ M.Recent μ u) cL e with h | ⟨i, hi, h1, h2⟩
  · exact absurd (fun u hu => ⟨hreg u hu, h u hu⟩) hbad
  have hli : M.len μ cL i ≤ 4.75e-5 := by
    rcases hside with he | ⟨he, hC, hl⟩
    · have : M.len μ cL i ≤ M.len μ cL X := len_mono left_mem_uIcc (by btw)
      rw [hL.2.2] at this
      linarith
    · -- otherwise the model of the line would hold up to the point of (C5)(3)
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy, hy'⟩ := exists_len (M := M) (t := μ) (c := cL) (q := i) (by norm_num) hlt.le
      have hyi : y ≠ i := by rintro rfl; linarith
      obtain ⟨p, hp, hp'⟩ := F.c5_point μ cL X t y hL hC (by btw)
        (fun u hu => ⟨hreg u (by btw), h1 u (by btw) (by btw)⟩) hy'.ge
      have : M.len t cL p ≤ M.len t cL e := len_mono left_mem_uIcc (by btw)
      linarith
  refine ⟨i, hi, h1, hli, ?_⟩
  have harc := fold_arc F hL.1.1 (fun u hu hui => ⟨hreg u (by btw), (h1 u hu hui).1⟩)
    (hli.trans (by norm_num))
  obtain ⟨hni, hDi⟩ := harc i right_mem_uIcc
  have hDi' : |M.D μ i| < 6e-5 := by linarith
  -- the bad points close to `i` are near the fold
  have key : ∃ᶠ w in 𝓝 i, w ∈ uIcc i e ∧ ¬ (M.healthy μ w ∧ ¬ M.Recent μ w) ∧ M.near μ w ∧
      |M.D μ w| < 6e-5 := by
    by_cases hhi : M.healthy μ i
    · have e1 := F.near_margin μ i (hreg i hi) hhi hni (by linarith)
      have e2 := eventually_abs_lt F hni hDi'
      exact (h2.and_eventually (e1.and e2)).mono fun w hw => ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
    · exact frequently_iff.2 fun {N} hN =>
        ⟨i, mem_of_mem_nhds hN, left_mem_uIcc, fun h => hhi h.1, hni, hDi'⟩
  refine key.mono fun w hw => ⟨hw.1, ?_⟩
  obtain ⟨hwe, hb, hnw, hDw⟩ := hw
  have hwR : M.Regular μ w := hreg w (by btw)
  -- the start of the present block of `w`
  obtain ⟨ν, c'', hL'', hd, hB, hle⟩ : ∃ ν c'', M.TrueLine ν w c'' ∧ M.len ν w c'' < δ ∧
      M.BlockFrom ν μ w ∧ μ ≤ ν + 31 := by
    by_cases hh : M.healthy μ w
    · have : M.Recent μ w := by_contra fun h => hb ⟨hh, h⟩
      exact this
    · obtain ⟨ν, c'', h3, h4, h5, _, h7⟩ := F.unhealthy μ w (controlled F hwR) hnw
        (hDw.trans (by norm_num)) hh
      refine ⟨ν, c'', h3, h4, h5, ?_⟩
      by_contra h8
      have := h7 (not_le.1 h8)
      linarith
  have hν : ν < μ := hB.2.1
  refine ⟨ν, c'', hB.1, hL'', hd, hν, hle, ?_⟩
  have hH'' := F.H_bounds ν c'' hL''.1 (hL''.2 c'' right_mem_uIcc).1
  -- `c''` is not between `cL` and `e`, ends included
  have h3 : c'' ∉ uIcc cL e := fun h => not_regular_of_trueLine hL'' hν (hreg c'' h)
  -- `c''` is not beyond `cL`
  have h4 : cL ∉ uIcc w c'' := fun h => by
    have hg : M.Good ν c'' cL := (good_of_stop F hL'' hB.1).sub right_mem_uIcc h
    have hl : M.len ν c'' cL ≤ M.len ν w c'' := len_mono right_mem_uIcc h
    have := F.c7_one ν c'' cL μ hL''.1 hg (by linarith) hν hL.1.1
    omega
  exact ⟨by btw, fun h => h3 (h ▸ right_mem_uIcc), h4⟩

include F in
/-- **Lemma 5.12 (`le:44B`).** Let `q` be free until `t`, and let `(μ, cL, X)` be a true line of
time `μ < t`. Let `e` be a point between `cL` and `q` such that `(e, q)` has no fold at a time `<
t`. Suppose that `e` is in the half-hole; or that at time `t` it is at a passage of (C5) in front
of the tip, at a distance less than `3.59e-4` from this tip along the leaf. If the points of the
arc from `cL` to `e` are regular until `μ`, then at time `μ` they are healthy and none of them is
recent. -/
theorem good_of_free {t μ : ℕ} {q cL X e : P} (hq : M.Free t q) (hμ : μ < t) (hL : M.Hole μ cL X)
    (he : e ∈ uIcc cL q) (hnf : M.NoFoldBefore t (uIoo e q))
    (hside : e ∈ uIcc cL X ∨ (X ∈ uIcc cL e ∧ M.C5 μ cL X t ∧ M.len t cL e < 3.59e-4))
    (hreg : ∀ u ∈ uIcc cL e, M.Regular μ u) : M.Good μ cL e := by
  by_contra hbad
  have hδ : δ = 2e-8 := rfl
  obtain ⟨i, hi, -, -, hfr⟩ := bad_start F hL hside hreg hbad
  obtain ⟨w, hw, ν, c'', hs, hL'', hd, hν, -, hew, hec, hcw⟩ := hfr.exists
  have hH'' := F.H_bounds ν c'' hL''.1 (hL''.2 c'' right_mem_uIcc).1
  -- `c''` is not between `e` and `q`
  have h1 : c'' ∉ uIoo e q := fun h => hnf c'' h ν (hν.trans hμ) hL''.1
  -- so `q` is between `w` and `c''`, and is not free
  have h2 : q ∈ uIcc w c'' := by btw
  have h3 := hq ν (hν.trans hμ).le c'' hL''.1 (hL''.2 c'' right_mem_uIcc).1
  have h4 : M.len ν q c'' ≤ M.len ν w c'' := len_mono h2 right_mem_uIcc
  linarith

/-- The point `X*` of a line on the side of a free point `q`: `q` is beyond it. -/
theorem exists_hole {t μ : ℕ} {q c : P} (hq : M.Free t q) (hμ : μ ≤ t) (hc : M.Fold μ c)
    (hr : M.Regular μ c) (hH : 0 ≤ M.H μ c) : ∃ X ∈ uIcc c q, M.Hole μ c X := by
  have h := hq μ hμ c hc hr
  rw [len_comm] at h
  obtain ⟨X, hX, hX'⟩ := exists_len hH h
  exact ⟨X, hX, hc, hr, hX'⟩

include F in
/-- The points of a half-hole that satisfies `Good` are on the true line of its fold. -/
theorem Follow.trueLine {μ t : ℕ} {c X u : P} (h : M.Follow μ c X t) (hu : u ∈ uIcc c X) :
    M.TrueLine μ u c := by
  have hH := F.H_bounds μ c h.hole.1 h.hole.2.1
  refine trueLine_of_good F h.hole.1 (h.good.sub left_mem_uIcc hu) ?_
  have : M.len μ c u ≤ M.len μ c X := len_mono left_mem_uIcc hu
  rw [h.hole.2.2] at this
  linarith

include F in
/-- The points of a half-hole that satisfies `Good` are at a stop at the date of the line. -/
theorem Follow.stop {μ t : ℕ} {c X u : P} (h : M.Follow μ c X t) (hu : u ∈ uIcc c X) :
    M.stop μ u := by
  by_contra hns
  have hH := F.H_bounds μ c h.hole.1 h.hole.2.1
  have hL := h.trueLine F hu
  have hl : M.len μ u c ≤ M.len μ c X := len_mono hu left_mem_uIcc
  rw [h.hole.2.2] at hl
  have := abs_le_of_trueLine F hL
  exact (h.good u hu).2.2 (F.transit μ u (controlled F (h.good u hu).1)
    (hL.2 u left_mem_uIcc).2.2 (by linarith) hns)

include F in
/-- "The process of (C7) […] has no end before step 48, and no fold appears in the half-hole before
step 49": a half-hole can be followed until `t ≤ μ + 48` if no fold appears beyond a point `y` with
`d(y) < δ`. -/
theorem follow_of_early {μ t : ℕ} {c X y : P} (hL : M.Hole μ c X) (hg : M.Good μ c X)
    (hd : M.len μ c y < δ) (hnf : ∀ u ∈ uIcc y X, u ≠ y → ∀ s < t, ¬ M.Fold s u)
    (ht : t ≤ μ + 48) : M.Follow μ c X t := by
  have hδ : δ = 2e-8 := rfl
  have hH := F.H_bounds μ c hL.1 hL.2.1
  refine ⟨hL, hg, fun s hs hst hE => ?_, fun s hs hst u hu hf => ?_⟩
  · have := F.c7_ends μ c X s hL hg hs hE
    omega
  · by_cases h : u ∈ uIcc y X ∧ u ≠ y
    · exact hnf u h.1 h.2 s hst hf
    · have h' : u ∈ uIcc c y := by btw
      have hl : M.len μ c u ≤ M.len μ c y := len_mono left_mem_uIcc h'
      have := F.c7_one μ c u s hL.1 (hg.sub left_mem_uIcc hu) (by linarith) hs hf.1
      omega

include F in
/-- **The main step of Lemma 5.14 (`le:extend`).** Let `q` be free until `t` and in front of the
tip of `(μ, cL, X)` at a passage of (C5), and let `z` be a point *beyond* `q`, at a distance less
than `3.59e-4` from the tip, such that the arc from `cL` to `z` is regular until `μ`. Then this arc
is healthy at time `μ` and contains no recent point.

In the proof of Lemma 5.12, a fold `c''` beyond `e` is excluded because `q` would not be free.
Here `c''` can be beyond `z`, and then `q` is not between `w` and `c''`. This case is excluded by
(C7)(2): the tip of `c''` would be, less than 32 steps after its start, at a distance less than
`5.1e-5` from the fold `cL`. The hypothesis of (C7)(2) on the arc from `z₀` to `cL` is satisfied,
because the first bad point `i` started at distance at most `δ` from `c''`. -/
theorem good_beyond {t μ : ℕ} {q cL X z : P} (hq : M.Free t q) (hμ : μ < t) (hL : M.Hole μ cL X)
    (hC : M.C5 μ cL X t) (hXq : X ∈ uIcc cL q) (hqz : q ∈ uIcc cL z)
    (hreg : ∀ u ∈ uIcc cL z, M.Regular μ u) (hl : M.len t cL z < 3.59e-4) : M.Good μ cL z := by
  by_contra hbad
  have hδ : δ = 2e-8 := rfl
  have hHL := F.H_bounds μ cL hL.1 hL.2.1
  obtain ⟨i, hi, hgi, hli, hfr⟩ := bad_start F hL (Or.inr ⟨by btw, hC, hl⟩) hreg hbad
  obtain ⟨w, ⟨hw, ν, c'', hs, hL'', hd, hν, hle, hzw, hzc, hcw⟩, hclose, hlim⟩ :=
    (hfr.and_eventually ((M.eventually_len_lt μ i (ε := 1e-8) (by norm_num)).and
      (eventually_fold_dist F μ i δ))).exists
  have hr'' := (hL''.2 c'' right_mem_uIcc).1
  have hH'' := F.H_bounds ν c'' hL''.1 hr''
  have hqH := hq ν (hν.trans hμ).le c'' hL''.1 hr''
  -- `q` is between `cL` and `w`
  have hqw : q ∉ uIcc w c'' := fun h => by
    have h4 : M.len ν q c'' ≤ M.len ν w c'' := len_mono h right_mem_uIcc
    linarith
  have hqL : q ≠ cL := by
    rintro rfl
    have : X = q := by btw
    have h5 := hL.2.2
    rw [this, len_self] at h5
    linarith
  -- the half-hole of `c''` on the side of `q`
  obtain ⟨X'', hX'', hL₂⟩ := exists_hole hq (hν.trans hμ).le hL''.1 hr'' (by linarith)
  have hgw := good_of_stop F hL'' hs
  have hwX : w ∈ uIcc c'' X'' := by
    refine mem_of_len_le (M := M) (t := ν) hX'' (by btw) ?_
    rw [hL₂.2.2, len_comm]; linarith
  have hregX : ∀ u ∈ uIcc w X'', M.Regular μ u := fun u hu => hreg u (by btw)
  have hg₂ : M.Good ν c'' X'' := by
    refine good_of_free F (hq.mono hμ.le) hν hL₂ hX''
      (noFoldBefore_of_regular F fun u hu => hreg u (by btw)) (Or.inl right_mem_uIcc) fun u hu => ?_
    by_cases h : u ∈ uIcc w X''
    · exact (hregX u h).mono hν.le
    · exact (hgw u (by btw)).1
  have hF : M.Follow ν c'' X'' μ := follow_of_early F hL₂ hg₂ (by rwa [len_comm])
    (fun u hu _ _ hs' => not_fold_of_regular F (hregX u hu) hs') (by omega)
  -- the points between `z₀` and `cL` are before the first bad point
  have hiδ : M.len ν c'' i ≤ δ := hlim ν hν c'' hL''.1 (by rwa [len_comm])
  have hic : i ∈ uIcc c'' cL := by btw
  have hqc : q ∈ uIcc c'' cL := by btw
  have hiX : i ∈ uIcc c'' X'' ∧ i ≠ X'' := by
    refine ⟨mem_of_len_le (M := M) (t := ν) hX'' ?_ (by rw [hL₂.2.2]; linarith), fun h => ?_⟩
    · by_contra h6
      have h7 : q ∈ uIcc c'' i := by btw using h6 hqc hic
      have h8 : M.len ν c'' q ≤ M.len ν c'' i := len_mono left_mem_uIcc h7
      rw [len_comm] at hqH
      linarith
    · rw [h, hL₂.2.2] at hiδ
      linarith
  have hgood : ∀ u ∈ uIcc c'' cL, δ < M.len ν c'' u →
      M.Regular μ u ∧ M.healthy μ u ∧ ¬ M.Recent μ u := fun u hu hu' => by
    have h1 : u ∉ uIcc c'' i := fun h => by
      have : M.len ν c'' u ≤ M.len ν c'' i := len_mono left_mem_uIcc h
      linarith
    have h2 : u ∈ uIcc cL i ∧ u ≠ i := by btw using hu h1 hic
    exact ⟨hreg u (by btw), hgi u h2.1 h2.2⟩
  -- the point `X''` is at a passage, so at least 22 steps have passed
  have h22 : ν + 22 ≤ μ := by
    have h1 : X'' ∈ uIcc cL i := by btw
    obtain ⟨h2, h3⟩ := fold_arc F hL.1.1 (fun u hu hui => ⟨hreg u (by btw), (hgi u hu hui).1⟩)
      (hli.trans (by norm_num)) X'' h1
    have h4 : M.len μ cL X'' ≤ M.len μ cL i := len_mono left_mem_uIcc h1
    have h5 : M.len ν X'' c'' = M.H ν c'' := by rw [len_comm]; exact hL₂.2.2
    exact F.arrival_late ν μ X'' c'' (hF.stop F right_mem_uIcc) (hF.trueLine F right_mem_uIcc)
      (hg₂.sub right_mem_uIcc left_mem_uIcc) (by rw [h5]; linarith) (by rw [h5]; linarith) hν h2
      (by linarith)
  -- the distance between the tip of `c''` and `cL`
  have hshort := F.short_image ν μ w c'' hL''.1 (hg₂.sub left_mem_uIcc hwX)
    (by rw [len_comm]; exact hd.le) hν hle
  have hdist : M.len μ c'' cL ≤ 5.1e-5 := by
    have h5 : w ∈ uIcc c'' cL := by btw
    have h6 : i ∈ uIcc cL w := by btw
    rw [len_add h5, len_comm μ w cL, len_add h6]
    have h7 := hclose μ le_rfl
    linarith
  have hlen : ∀ u ∈ uIcc c'' cL, M.len μ u cL < 4.5e-4 := fun u hu => by
    have : M.len μ u cL ≤ M.len μ c'' cL := len_mono hu right_mem_uIcc
    linarith
  have h9 := F.c7_two ν c'' X'' μ cL hF h22 (by btw) (by btw) hL.1 hL.2.1
    (by
      rw [ite_eq_left (by omega)]
      exact fun u hu h => ⟨(hgood u hu h).1, (hgood u hu h).2.1, (hgood u hu h).2.2, hlen u hu⟩)
    c'' left_mem_uIcc (by rw [len_self]; norm_num)
  linarith

include F in
/-- **Lemma 5.14 (`le:extend`).** Let `q` be free until `t`, and at time `t` on an extended line.
Let `(μ, cL, X)` be the older line. Let `z` be a point such that `q` is between `cL` and `z`.
Suppose that the points between `q` and `z`, `z` included, are regular until `t`, and that at time
`t` the distance from `z` to the tip of the older line along the leaf is less than `3.59e-4`. Then
the points between `cL` and `z` are at time `μ` regular, healthy and not recent. -/
theorem good_of_extLine {t μ : ℕ} {q cL X z : P} (hq : M.Free t q) (hE : M.ExtLine t q μ cL X)
    (hqz : q ∈ uIcc cL z) (hreg : ∀ u ∈ uIcc q z, M.Regular t u) (hl : M.len t cL z < 3.59e-4) :
    M.Good μ cL z := by
  obtain ⟨hL, hC, hside, hg, -⟩ := hE
  have hμ : μ < t := hC.1
  have hH := F.H_bounds μ cL hL.1 hL.2.1
  have hqH := hq μ hμ.le cL hL.1 hL.2.1
  -- as `q` is free, it is beyond the point `X` of the older line, or equal to it
  have hXq : X ∈ uIcc cL q := by
    rcases hside with h | h
    · have h1 : X = q := by
        by_contra h2
        have h3 := len_add (M := M) (t := μ) h
        have h4 := len_pos (M := M) (t := μ) (Ne.symm h2)
        rw [hL.2.2, len_comm μ cL q] at h3
        linarith
      rw [h1]; exact right_mem_uIcc
    · exact h
  refine good_beyond F hq hμ hL hC hXq hqz (fun u hu => ?_) hl
  by_cases h : u ∈ uIcc cL q
  · exact (hg u h).1
  · exact (hreg u (by btw)).mono hμ.le

include F in
/-- **Lemma 5.13 (`le:tiplen`).** If the walk from `z` ends at the point `w` of the half-hole, at a
distance less than `1e-7` from the tip `c` along the leaf, then `z` is at a distance less than
`3.5e-4` from the tip: "The walk has length at most `1.146 |D(z)|`". -/
theorem tip_length {μ t : ℕ} {c X z w : P} (hW : M.WalkToHole μ c X t z w)
    (hw : M.len t c w < 1e-7) : M.len t c z < 3.5e-4 := by
  have hd : |M.D t z| < 3e-4 := hW.passage.2
  have hl : M.len t z w ≤ 1.146 * |M.D t z| := by
    refine len_limit (by positivity) fun u hu huw => ?_
    refine Fine.len_le F (fun v hv => ?_) (fun v hv => ?_) (hW.arc u (by btw)).2.1
    · have h3 := hW.arc v (by btw)
      exact ⟨(h3.2.2 (by btw)).1, h3.1, by linarith [h3.2.1]⟩
    · exact ((hW.arc v (by btw)).2.2 (by btw)).2
  rw [len_add hW.mem, len_comm t w z]
  linarith

include F in
/-- The part of a half-hole at distance at most `r` from the fold is close to the tip at a passage
of (C5): this is (C6)(7) until step 31, and (C5)(3) later. -/
theorem endZone_close {μ t : ℕ} {c X i : P} (hL : M.Hole μ c X) (hg : M.Good μ c X)
    (hC : M.C5 μ c X t) (hi : i ∈ uIcc c X) (hir : M.len μ c i ≤ r) : M.len t c i < 1e-7 := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  by_cases h : t ≤ μ + 31
  · have := F.short_image μ t i c hL.1 (hg.sub left_mem_uIcc hi) (by linarith) hC.1 h
    linarith
  · have := F.c5_end μ c X t i hL hg hC (not_le.1 h) hi hir
    linarith

end ArcModel

end HenonNewhouse.Arcs
