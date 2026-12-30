import HenonNewhouse.Arcs.LongHoles

/-!
# The main lemma and the lemma on lines: Lemmas 5.15 (`le:main`) and 5.16 (`le:line`)

The two lemmas are proved together by induction on time. `ArcModel.step_one` and `ArcModel.step_two`
are the steps of the same number in Section 5.8 (Step 3 is the file `LongHoles`), and
`ArcModel.lineLemma_of_mainLemma` is Section 5.9. The result is `ArcModel.mainLemma_and_lineLemma`.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

omit [DenselyOrdered P] in
/-- Near `c`, the points on the side of `q` are between `c` and `q`. -/
theorem eventually_side {a c q : P} (hq : q ≠ c) (h : q ∈ uIcc a c) :
    ∀ᶠ v in 𝓝 c, v ∈ uIcc a c → v ∈ uIcc c q := by
  rcases lt_or_gt_of_ne hq with h1 | h1
  · filter_upwards [Ioi_mem_nhds h1] with v hv hv'
    simp only [mem_Ioi] at hv
    btw
  · filter_upwards [Iio_mem_nhds h1] with v hv hv'
    simp only [mem_Iio] at hv
    btw

/-- The direction of a walk: `|D|` decreases at `z` on the side of `e`, hence on the side of `a`,
if `a` and `e` are on the same side of `z`. -/
theorem decr_of_side {t : ℕ} {z a e y : P}
    (h : ∀ᶠ v in 𝓝 z, v ∈ uIcc z e → v ≠ z → |M.D t v| < |M.D t z|) (hy : y ≠ z)
    (hya : y ∈ uIcc a z) (hye : y ∈ uIcc z e) :
    ∀ᶠ v in 𝓝 z, v ∈ uIcc a z → v ≠ z → |M.D t v| < |M.D t z| := by
  filter_upwards [h, eventually_side hy hya] with v h1 h2 h3 h4
  exact h1 (by have := h2 h3; btw) h4

variable (F : M.Facts)

include F in
/-- "`c₁` is a regular fold": the walk ends at a regular healthy zero of `D`, and `z` is on its
true line. -/
theorem trueLine_of_walk {t : ℕ} {z c : P} (hp : M.Passage t z) (h0 : M.D t c = 0)
    (hr : M.Regular t c) (hh : M.healthy t c) (hn : M.near t c)
    (hw : ∀ u ∈ uIcc z c, u ≠ c → M.WalkPoint t z u) : M.TrueLine t z c := by
  refine ⟨fold_of_zero F hr ⟨hn, h0⟩, fun u hu => ?_⟩
  by_cases h : u = c
  · subst h; exact ⟨hr, hh, hn, by rw [h0, abs_zero]; norm_num [d₀]⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hw u hu h
    exact ⟨h1, h2, h3, h4.trans_lt hp.2⟩

include F in
/-- **Step 1, case 1a: the walk reaches `q`.** The walk from `c` reaches the free point `q`, which
is on a line by Lemma 5.16. Then `c` is on the same line. If the line is an extended one, this is
Lemma 5.14 (`le:extend`) with `z = c`. -/
theorem onLine_of_reach {t : ℕ} {q c i e : P} (hq : M.Free t q) (hqR : M.Regular t q)
    (h46 : (∃ c', M.TrueLine t q c') ∨ ∃ μ c' X, M.ExtLine t q μ c' X)
    (hz : M.healthy t c) (hp : M.Passage t c)
    (hwalk : ∀ u ∈ uIcc c i, u ≠ i → M.WalkPoint t c u)
    (hdecr : ∀ᶠ v in 𝓝 c, v ∈ uIcc c e → v ≠ c → |M.D t v| < |M.D t c|)
    (hi : i ∈ uIcc c e) (hni : M.near t i) (hDi : |M.D t i| ≤ |M.D t c|)
    (hqi : q ∈ uIcc c i) : M.OnLine t c := by
  by_cases hqc : q = c
  · subst hqc; exact h46
  have hd3 : |M.D t c| < 3e-4 := hp.2
  have hqn : M.near t q ∧ |M.D t q| ≤ |M.D t c| := by
    by_cases h : q = i
    · subst h; exact ⟨hni, hDi⟩
    · exact ⟨(hwalk q hqi h).2.2.1, (hwalk q hqi h).2.2.2.1⟩
  have hqh := hq.healthy F hqR hqn.1 (by linarith [hqn.2])
  have hpt : ∀ u ∈ uIcc c q,
      M.Regular t u ∧ M.healthy t u ∧ M.near t u ∧ |M.D t u| ≤ |M.D t c| := by
    intro u hu
    by_cases h : u = q
    · subst h; exact ⟨hqR, hqh, hqn⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := hwalk u (by btw) (by btw)
      exact ⟨h1, h2, h3, h4⟩
  rcases h46 with ⟨c', hL⟩ | ⟨μ, c', X, hE⟩
  · -- a true line
    refine Or.inl ⟨c', hL.1, fun u hu => ?_⟩
    by_cases h : u ∈ uIcc q c'
    · exact hL.2 u h
    · obtain ⟨h1, h2, h3, h4⟩ := hpt u (by btw)
      exact ⟨h1, h2, h3, h4.trans_lt hp.2⟩
  · -- an extended line
    have hE' := hE
    obtain ⟨hHole, hC5, hside, hgood, -, -, h0, w, hwX, hwq, hwt, hwalkq⟩ := hE'
    have hμ := hC5.1
    have hH := F.H_bounds μ c' hHole.1 hHole.2.1
    have hqH := hq μ hμ.le c' hHole.1 hHole.2.1
    have hXq : X ∈ uIcc c' q := by
      rcases hside with h | h
      · have h1 : X = q := by
          by_contra h2
          have h3 := len_add (M := M) (t := μ) h
          have h4 := len_pos (M := M) (t := μ) (Ne.symm h2)
          rw [hHole.2.2, len_comm μ c' q] at h3
          linarith
        rw [h1]; exact right_mem_uIcc
      · exact h
    refine Or.inr ⟨μ, c', X, ?_⟩
    by_cases hcq : c ∈ uIcc c' q
    · -- `c` is on the arc between the fold of the line and `q`
      refine ⟨hHole, hC5, by btw using hcq hside hXq, hgood.sub left_mem_uIcc hcq, hp, hz,
        fun u hu => h0 u (by btw using hu hcq), ?_⟩
      by_cases hcw : c ∈ uIcc c' w
      · -- `c` itself is at a distance less than `1e-7` from the tip
        refine ⟨c, by btw using hcw hwX, right_mem_uIcc,
          (len_mono left_mem_uIcc hcw).trans_lt hwt, fun u hu hu' => ?_⟩
        rw [uIcc_self, mem_singleton_iff] at hu
        exact absurd hu hu'
      · refine ⟨w, hwX, by btw using hcw hcq hwq, hwt, fun u hu hu' => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hwalkq u (by btw using hu hcw hcq hwq) hu'
        exact ⟨h1, h2, h3, h4.trans hqn.2⟩
    · -- `c` is beyond `q`
      have hc'n : c' ∉ uIcc c q := fun h => not_fold_of_regular F (hpt c' h).1 hμ hHole.1
      have hqc' : q ∈ uIcc c' c := by btw using hcq hc'n
      have hwc' : w ∈ uIcc c' c := by btw using hwq hqc'
      have harc : ∀ u ∈ uIcc w c, u ≠ w → M.Regular t u ∧ M.healthy t u ∧ M.near t u ∧
          |M.D t u| ≤ |M.D t c| := fun u hu huw => by
        by_cases h : u ∈ uIcc c q
        · exact hpt u h
        · obtain ⟨h1, h2, h3, h4⟩ := hwalkq u (by btw using hu h hwq hqc') huw
          exact ⟨h1, h2, h3, h4.trans hqn.2⟩
      have hzero : ∀ u ∈ uIcc c' c, ¬ M.Zero t u := fun u hu => by
        by_cases h : u ∈ uIcc c' q
        · exact h0 u h
        · exact fun h' => (hwalk u (by btw) (by btw)).2.2.2.2 h'.2
      have hnw : M.near t w := near_limit F hp.1 fun u hu hu' =>
        (harc u (by rwa [uIcc_comm]) hu').2.2.1
      have hDw : |M.D t w| ≤ |M.D t c| := abs_limit F hnw le_rfl fun u hu hu' =>
        (harc u (by rwa [uIcc_comm]) hu').2.2.2
      have hW : M.WalkToHole μ c' X t c w := by
        refine ⟨hp, hz, Or.inr (by btw using hXq hqc'), hwX, hwc', fun u hu => ?_, ?_⟩
        · by_cases h : u = w
          · subst h; exact ⟨hnw, hDw, fun h => absurd rfl h⟩
          · obtain ⟨-, h2, h3, h4⟩ := harc u hu h
            exact ⟨h3, h4, fun _ => ⟨h2, fun h5 =>
              hzero u (by btw using hu hwc') ⟨h3, h5⟩⟩⟩
        · exact decr_of_side hdecr hqc hqc' (by btw)
      have htip := tip_length F hW hwt
      have hgc : M.Good μ c' c :=
        good_of_extLine F hq hE hqc' (fun u hu => (hpt u (by btw)).1) (by linarith)
      exact ⟨hHole, hC5, Or.inr (by btw using hXq hqc'), hgc, hp, hz, hzero, w, hwX, hwc', hwt,
        harc⟩

include F in
/-- **Step 2.** At time `μ < m` the point `c`, which is regular until `μ`, is in the end zone of a
true line. Then `(c, q)` contains a durable arc, or case (iii) holds. -/
theorem step_two {m μ : ℕ} {q c c' : P} (IH45 : ∀ s < m, M.MainLemma s)
    (IH46 : ∀ s < m, M.LineLemma s)
    (hC : M.Central q) (hq : M.Free m q) (hnf : M.NoFoldBefore m (uIoo c q)) (hμ : μ < m)
    (hc : M.Regular μ c) (hL : M.TrueLine μ c c') (hl : M.len μ c c' < r) :
    (∃ n₀ < m, M.Durable n₀ (uIoo c q)) ∨ M.EndZone m c q := by
  have hr : r = 1e-11 := rfl
  have hr' := (hL.2 c' right_mem_uIcc).1
  have hH := F.H_bounds μ c' hL.1 hr'
  have hqR := hq.regular F hC IH46
  -- `q` is on the same side of the fold as `c`, beyond `X`
  have hqc : q ∉ uIcc c c' := fun h => by
    have h1 := hq.le_len F hμ.le hL
    have h2 : M.len μ q c' ≤ M.len μ c c' := len_mono h right_mem_uIcc
    linarith
  have hc'q : c ∈ uIcc c' q := by
    have h1 : c' ∉ uIoo c q := fun h => hnf c' h μ hμ hL.1
    btw
  obtain ⟨X, hXq, hHole⟩ := exists_hole hq hμ.le hL.1 hr' (by linarith)
  have hcX : c ∈ uIcc c' X :=
    mem_of_len_le (M := M) (t := μ) hXq hc'q (by rw [hHole.2.2, len_comm]; linarith)
  by_cases hD : M.Durable μ (uIoo c q)
  · exact Or.inl ⟨μ, hμ, hD⟩
  have hreg : ∀ u ∈ uIcc c' X, M.Regular μ u := fun u hu => by
    by_cases h : u ∈ uIcc c c'
    · exact (hL.2 u h).1
    · exact (regular_or_durable F (IH45 μ hμ) hC (hq.mono hμ.le) hc (hnf.mono hμ.le Subset.rfl)
        (by btw)).resolve_right hD
  have hgood : M.Good μ c' X := good_of_free F hq hμ hHole hXq
    (hnf.mono le_rfl fun u hu => by btw) (Or.inl right_mem_uIcc) hreg
  -- the first time at which the line stops being active, or a fold appears in the half-hole
  classical
  by_cases hex : ∃ s, μ < s ∧ s < m ∧ (M.EndAt μ c' X s ∨ ∃ u ∈ uIcc c' X, M.Fold s u)
  swap
  · refine Or.inr ⟨μ, c', X, hμ, ⟨hHole, hgood, fun s h1 h2 h3 => hex ⟨s, h1, h2, Or.inl h3⟩,
      fun s h1 h2 u hu h3 => hex ⟨s, h1, h2, Or.inr ⟨u, hu, h3⟩⟩⟩, hXq, hcX, by rwa [len_comm]⟩
  left
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin := fun s => Nat.find_min hex (m := s)
  set t := Nat.find hex with ht
  have hF : M.Follow μ c' X t := ⟨hHole, hgood,
    fun s h4 h5 h6 => hmin s h5 ⟨h4, h5.trans h2, Or.inl h6⟩,
    fun s h4 h5 u hu h6 => hmin s h5 ⟨h4, h5.trans h2, Or.inr ⟨u, hu, h6⟩⟩⟩
  have hqt := hq.mono h2.le
  have hnft := hnf.mono h2.le Subset.rfl
  refine ⟨t, h2, ?_⟩
  -- a zero of `D` in the half-hole at time `t` is between the fold and `c`
  have hzone : ∀ u ∈ uIcc c' X, M.Zero t u → u ∈ uIcc c' c := fun u hu hz => by
    by_contra h
    by_cases huq : u = q
    · subst huq
      have hf := fold_of_zero F (hqR.mono h2.le) hz
      have h4 := hq t h2.le u hf (hqR.mono h2.le)
      have h5 := F.H_bounds t u hf (hqR.mono h2.le)
      rw [len_self] at h4
      linarith
    · obtain ⟨s, hs, hf⟩ := exists_fold_of_zero hz
      exact hnf u (by btw) s (hs.trans_lt h2) hf
  have hlong : M.LongPassage μ c' X t → M.Durable t (uIoo c q) := fun h =>
    durable_of_longPassage F (IH45 t h2) hC hqt hF h1 hXq hc'q hnft h (c₁ := c) right_mem_uIcc
      (by rw [len_comm]; linarith) (by rw [len_self]; norm_num) (Or.inl rfl)
  rcases h3 with (h3 | h3 | h3) | ⟨u, hu, h3⟩
  · -- End 1
    exfalso
    obtain ⟨s, hs, hz, hls⟩ := F.c7_end1 μ c' X t hF h1 h3
    have h4 : M.len μ c' s ≤ M.len μ c' c := len_mono left_mem_uIcc (hzone s hs hz)
    rw [len_comm μ c' c] at h4
    linarith
  · -- End 2
    obtain ⟨a, b, hb, ha, hda, hlab, hS⟩ := F.c7_end2 μ c' X t hF h1 h3
    refine durable_of_safe F (IH45 t h2) hC hqt hF h1 hXq hnft ha hb hda hS ?_ hlab
    exact mem_of_len_le (M := M) (t := μ) (q := X) (by btw) hcX (by rw [len_comm]; linarith)
  · -- End 3
    exact hlong (F.c7_end3 μ c' X t hF h1 h3)
  · -- a fold appears in the half-hole: it is in the end zone
    have h4 : M.len μ c' u ≤ M.len μ c' c := len_mono left_mem_uIcc (hzone u hu h3.1)
    rw [len_comm μ c' c] at h4
    refine hlong ⟨?_, Or.inr ⟨u, hu, h3.1, by linarith⟩⟩
    by_contra h5
    have := F.c7_one' μ c' X t u hF h1 (not_le.1 h5) hu h3.1
    linarith

include F in
/-- Case (iii) at the point `w` where the walk from `z` stops: the walk arrives in the half-hole,
at the point `i`. -/
theorem walkToHole_of_endZone {t μ : ℕ} {q z i w c' X : P} (hF : M.Follow μ c' X t)
    (hXq : X ∈ uIcc c' q) (hwX : w ∈ uIcc c' X) (hir : M.len μ c' i ≤ r) (hz : M.healthy t z)
    (hp : M.Passage t z) (hwalk : ∀ u ∈ uIcc z i, u ≠ i → M.WalkPoint t z u) (hni : M.near t i)
    (hDi : |M.D t i| ≤ |M.D t z|)
    (hdecr : ∀ᶠ v in 𝓝 z, v ∈ uIcc c' z → v ≠ z → |M.D t v| < |M.D t z|)
    (hiw : i ∈ uIcc z w) (hzq : z ∈ uIcc w q) : M.WalkToHole μ c' X t z i := by
  have hr : r = 1e-11 := rfl
  have hH := F.H_bounds μ c' hF.hole.1 hF.hole.2.1
  have hiX : i ∈ uIcc c' X := mem_of_len_le (M := M) (t := μ) hXq (by btw)
    (by rw [hF.hole.2.2]; linarith)
  refine ⟨hp, hz, by btw, hiX, by btw, fun u hu => ?_, hdecr⟩
  by_cases hui : u = i
  · subst hui; exact ⟨hni, hDi, fun h => absurd rfl h⟩
  · have h1 := hwalk u (by btw) hui
    exact ⟨h1.2.2.1, h1.2.2.2.1, fun _ => ⟨h1.2.1, h1.2.2.2.2⟩⟩

include F in
/-- **Step 1, case 1d(iii).** The walk from `c` arrives in the end zone of an older line `(μ, c',
X)`. If the image of the half-hole is long, `(c, q)` contains a durable arc by Step 3. Otherwise
`c` is on an extended line. -/
theorem step_one_endZone {t μ : ℕ} {q c i w c' X : P} (IH : M.MainLemma t)
    (hC : M.Central q) (hq : M.Free t q) (hnft : M.NoFoldBefore t (uIoo c q))
    (hc : M.Regular t c) (hp : M.Passage t c) (hs : M.stop t c) (hD : |M.D t c| < 1.5e-4)
    (hno : ¬ M.OnLine t c) (hch : M.healthy t c)
    (hwalk : ∀ u ∈ uIcc c i, u ≠ i → M.WalkPoint t c u) (hni : M.near t i)
    (hDi : |M.D t i| ≤ |M.D t c|) (hF : M.Follow μ c' X t) (hμ : μ < t) (hX : X ∈ uIcc c' q)
    (hwX : w ∈ uIcc c' X) (hir : M.len μ c' i ≤ r)
    (hdecr : ∀ᶠ v in 𝓝 c, v ∈ uIcc c' c → v ≠ c → |M.D t v| < |M.D t c|)
    (hiw : i ∈ uIcc c w) (hcwq : c ∈ uIcc w q) (hcwl : M.len t w c < 1.73e-4) :
    M.Durable t (uIoo c q) := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hDc := abs_nonneg (M.D t c)
  have hcq' : c ∈ uIcc c' q := by btw using hX hwX hcwq
  have hW := walkToHole_of_endZone F hF hX hwX hir hch hp hwalk hni hDi hdecr hiw hcwq
  have hih := hW.mem_hole
  have hzz := zero_or_inFront F hF hμ hW (by linarith) (fun _ => hir) hc (Or.inl hs)
  have h1n : ∀ s ∈ uIcc c' i, M.len μ c' s ≤ 1e-11 := fun s hs' => by
    have : M.len μ c' s ≤ M.len μ c' i := len_mono left_mem_uIcc hs'
    linarith
  by_cases hlong : 1.2e-3 ≤ M.len t c' (M.cut μ c' X t)
  · refine durable_of_longPassage F IH hC hq hF hμ hX hcq' hnft
      ⟨hlong, ?_⟩ (c₁ := i) (by btw using hih hwX hiw hcwq hX) (by linarith) ?_
      (Or.inr ⟨hc, hch, hp.1, by linarith⟩)
    · rcases hzz with ⟨s, hs', hz⟩ | h
      · exact Or.inr ⟨s, by btw using hs' hih, hz, by linarith [h1n s hs']⟩
      · exact Or.inl h
    · have : M.len t i c ≤ M.len t w c := len_mono (by rwa [uIcc_comm]) right_mem_uIcc
      linarith
  · have hn0 : ∀ s ∈ uIcc c' i, ¬ M.Zero t s := fun s hs' hz => by
      have h2 := F.c7_one' μ c' X t s hF hμ (not_le.1 hlong) (by btw using hs' hih) hz
      linarith [h1n s hs']
    have hfront := hzz.resolve_left fun ⟨s, hs', hz⟩ => hn0 s hs' hz
    have hC5 : M.C5 μ c' X t := ⟨hμ, hfront, not_le.1 hlong⟩
    exact absurd (Or.inr ⟨μ, c', X, extLine_of_walk F hq hF hC5 hW
      (endZone_close F hF.hole hF.good hC5 hih hir) hcq' hnft
      (fun u hu hui => (hwalk u (by rwa [uIcc_comm]) hui).1) hn0⟩) hno

include F in
/-- **Step 1, case 1b**, a point that is not healthy: Lemma 5.19(2) (`le:walkbad`). The walk from
`c` does not reach `q`, and it stops at `i`. The point `w` close to `i` is regular and not
healthy. Then `(c, q)` contains a durable arc, because `c` is on no extended line. -/
theorem step_one_unhealthy {t : ℕ} {q c i w : P} (IH : ∀ s ≤ t, M.MainLemma s)
    (hC : M.Central q) (hq : M.Free t q) (hnft : M.NoFoldBefore t (uIoo c q))
    (hc : M.Regular t c) (hp : M.Passage t c) (hs : M.stop t c) (hD : |M.D t c| < 1.5e-4)
    (hno : ¬ M.OnLine t c) (hqR : M.Regular t q) (hch : M.healthy t c)
    (hwalk : ∀ u ∈ uIcc c i, u ≠ i → M.WalkPoint t c u) (hni : M.near t i)
    (hDi : |M.D t i| ≤ |M.D t c|)
    (hdecr : ∀ a, w ∈ uIcc a c → ∀ᶠ v in 𝓝 c, v ∈ uIcc a c → v ≠ c → |M.D t v| < |M.D t c|)
    (hiw : i ∈ uIcc c w) (hreg : ∀ u ∈ uIcc c w, M.Regular t u) (hwh : ¬ M.healthy t w)
    (hwn : M.near t w) (hDw : |M.D t w| ≤ |M.D t c|)
    (hlim : ∀ μ < t, ∀ c', M.Fold μ c' → M.len μ c' w < δ → M.len μ c' i ≤ δ)
    (hqcw : q ∉ uIcc c w) (hwc : w ≠ c) : M.Durable t (uIoo c q) := by
  have hδ : δ = 2e-8 := rfl
  by_contra hdur
  obtain ⟨μ, c'', hL, hd, hB, h37, h31⟩ := F.unhealthy t w (controlled F (hreg w right_mem_uIcc))
    hwn (by linarith) hwh
  have hμ := hB.2.1
  have hcδ := delta_le_of_unhealthy F (c'' := c'') hc hμ h31 hDw (Or.inl ⟨hs, hD⟩)
  have hw'' := beyond_of_unhealthy F hreg hB hL hd hcδ
  have hqf := hq.le_len F hμ.le hL
  have hq'' : q ∉ uIcc w c'' := fun h => by
    have : M.len μ q c'' ≤ M.len μ w c'' := len_mono h right_mem_uIcc
    linarith
  have hc''n : c'' ∉ uIoo c q := fun h => hnft c'' h μ hμ hL.1
  have hcq'' : c ∈ uIcc c'' q := by btw using hw'' hq'' hqcw hc''n hwc
  have hiδ := hlim μ hμ c'' hL.1 (by rwa [len_comm])
  obtain ⟨X, hE⟩ := extLine_of_unhealthy F hq hch hp (Or.inl hs) hwalk hni hDi (hdecr c'' hw'')
    hiw hreg hL hd hiδ hμ h37 hw'' hcδ hcq'' hnft hqR
    fun u hu _ => (regular_or_durable F (IH μ hμ.le) hC (hq.mono hμ.le) (hc.mono hμ.le)
      (hnft.mono hμ.le Subset.rfl) hu).resolve_right fun h => hdur (h.mono hμ.le Subset.rfl)
  exact hno (Or.inr ⟨μ, c'', X, hE⟩)

include F in
/-- **Step 1.** At time `t < m` the point `c`, which is regular until `t`, is at a stop with
`|D| < 1.5e-4` and is on no line. Then `(c, q)` contains a durable arc. -/
theorem step_one {t : ℕ} {q c : P} (IH45 : ∀ s ≤ t, M.MainLemma s) (IH46 : ∀ s ≤ t, M.LineLemma s)
    (hC : M.Central q) (hq : M.Free t q) (hnf : M.NoFoldBefore (t + 1) (uIoo c q))
    (hc : M.Regular t c) (hp : M.Passage t c) (hs : M.stop t c) (hD : |M.D t c| < 1.5e-4)
    (hno : ¬ M.OnLine t c) : M.Durable t (uIoo c q) := by
  by_cases hdur : M.Durable t (uIoo c q)
  · exact hdur
  exfalso
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hqR := hq.regular F hC fun s hs => IH46 s hs.le
  have hnft := hnf.mono (Nat.le_succ t) Subset.rfl
  have h143 := F.no_early t c hp.1
  have h46 : M.Passage t q → (∃ c', M.TrueLine t q c') ∨ ∃ μ c' X, M.ExtLine t q μ c' X :=
    fun h => (IH46 t le_rfl q hC hq h).imp (fun ⟨c', h, _⟩ => ⟨c', h⟩)
      fun ⟨μ, c', X, h, _⟩ => ⟨μ, c', X, h⟩
  have hch := F.stop_healthy t c (controlled F hc) hs
  have h0 : M.D t c ≠ 0 := fun h => by
    have hf := fold_of_zero F hc ⟨hp.1, h⟩
    exact hno (Or.inl ⟨c, trueLine_self hf hc hch⟩)
  have hDc := abs_nonneg (M.D t c)
  obtain ⟨e, he, hdecr, hres⟩ := walk F hch hp h0
  -- a point of `[c, q)` without fold until `t` is not a zero of `D` at time `t`
  rcases hres with ⟨c₁, -, h1, h2, h3, h4, h5⟩ | ⟨hall, hlen⟩ | ⟨i, hi, hwalk, hni, hDi, hli, hfr⟩
  · -- the walk ends at a regular fold
    exact hno (Or.inl ⟨c₁, trueLine_of_walk F hp h1 h2 h3 h4 h5⟩)
  · -- the walk reaches an end of `S⁺`
    by_cases hqe : q ∈ uIcc c e
    · have h1 := hall q hqe
      have h2 := hall e right_mem_uIcc
      exact hno (onLine_of_reach F hq hqR (h46 ⟨h1.2.2.1, h1.2.2.2.1.trans_lt hp.2⟩) hch hp
        (i := e) (fun u hu _ => hall u hu) hdecr right_mem_uIcc h2.2.2.1 h2.2.2.2.1 hqe)
    · have hceq : c ∈ uIcc e q := by
        rcases he with rfl | rfl
        · rw [uIcc_of_ge bot_le] at hqe
          rw [uIcc_of_le bot_le]
          exact ⟨bot_le, by by_contra h; exact hqe ⟨bot_le, (not_le.1 h).le⟩⟩
        · rw [uIcc_of_le le_top] at hqe
          rw [uIcc_of_ge le_top]
          exact ⟨by by_contra h; exact hqe ⟨(not_le.1 h).le, le_top⟩, le_top⟩
      have h142 : 4e-3 ≤ M.len 142 e q := by
        rcases he with rfl | rfl
        · exact hC.1
        · rw [len_comm]; exact hC.2
      rw [len_add hceq] at h142
      by_cases h2 : 2e-3 ≤ M.len 142 c q
      · exact hdur ((F.durable_start c q h2).mono (by omega) Subset.rfl)
      · refine (F.durable_start e c (by linarith)).not_short (t := t) (by omega)
          (noFoldBefore_of_regular F fun u hu => (hall u (by btw)).1)
          (fun u hu => ?_) fun u hu v hv => ?_
        · have h3 := hall u (by btw)
          exact ⟨h3.2.2.1, by linarith [h3.2.2.2.1]⟩
        · have : M.len t u v ≤ M.len t c e := len_mono (by btw) (by btw)
          linarith
  -- the walk stops at `i`, close to a point `w` that is not regular or not healthy
  obtain ⟨w, hw, hQ, hwi, hlim, hnfw, hqw, hbad⟩ := exists_stop_point F
    (Q := fun u => M.near t u ∧ |M.D t u| ≤ |M.D t c|) q (ε := 1e-11) (by norm_num) hi
    (fun u hu hui => (hwalk u hu hui).1)
    (hfr.mono fun w h => ⟨h.1, h.2.1, fun u hu => ⟨(h.2.2 u hu).1, (h.2.2 u hu).2.1⟩⟩)
  by_cases hqi : q ∈ uIcc c i
  · -- the walk reaches `q`
    have hpq : M.Passage t q := by
      by_cases h : q = i
      · subst h; exact ⟨hni, hDi.trans_lt hp.2⟩
      · have h1 := hwalk q hqi h
        exact ⟨h1.2.2.1, h1.2.2.2.1.trans_lt hp.2⟩
    exact hno (onLine_of_reach F hq hqR (h46 hpq) hch hp hwalk hdecr hi hni hDi hqi)
  have hqcw : q ∉ uIcc c w := fun h => by
    by_cases h1 : q ∈ uIcc i w
    · exact hqi (by rw [hqw h1]; exact right_mem_uIcc)
    · btw
  have hiw : i ∈ uIcc c w := by btw
  obtain ⟨hwn, hDw⟩ := hQ w right_mem_uIcc
  have hcwl : M.len t w c < 1.73e-4 := by
    rw [len_comm, len_add hiw]
    have := hwi t le_rfl
    linarith
  have harc : ∀ u ∈ uIcc c w, M.near t u ∧ |M.D t u| ≤ |M.D t c| := fun u hu => by
    by_cases h : u ∈ uIcc i w
    · exact hQ u h
    · have h1 := hwalk u (by btw) (by btw)
      exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  by_cases hwc : w = c
  · -- `c` itself is regular and healthy
    subst hwc
    rcases hbad with h | h
    · exact h hc
    · exact h.1 hch
  have hdecr' : ∀ a, w ∈ uIcc a c →
      ∀ᶠ v in 𝓝 c, v ∈ uIcc a c → v ≠ c → |M.D t v| < |M.D t c| := fun a ha =>
    decr_of_side hdecr hwc ha (by btw)
  rcases hbad with hwR | ⟨hwh, hreg⟩
  · by_cases hside : w ∈ uIcc c q
    · -- `w` is not regular and is between `c` and `q`
      rcases IH45 t le_rfl q w hC hq (hnft.mono le_rfl fun u hu => by btw) with h | ⟨n, hn, h⟩ |
        ⟨μ, c', X, hμ, hF, hX, hwX, hl⟩
      · exact hwR h
      · exact hdur (h.mono hn.le fun u hu => by btw)
      · have h1 : c' ∉ uIoo c q := fun h => hnft c' h μ hμ hF.hole.1
        have h2 : c ∈ uIcc c' w := by btw
        have h3 := hc.r_le (hF.trueLine F (by btw : c ∈ uIcc c' X)) hμ
        have h4 : M.len μ c' c ≤ M.len μ c' w := len_mono left_mem_uIcc h2
        rw [len_comm] at h3
        linarith
    · -- `w` is not regular and is on the other side of `c`
      have hcwq : c ∈ uIcc w q := by btw
      have hnfwq : M.NoFoldBefore t (uIoo w q) := fun u hu => by
        by_cases h1 : u = c
        · subst h1; exact fun s hs => not_fold_of_regular F hc hs
        · by_cases h2 : u ∈ uIoo c w
          · exact hnfw u h2
          · exact hnft u (by btw)
      rcases IH45 t le_rfl q w hC hq hnfwq with h | ⟨n, hn, h⟩ | ⟨μ, c', X, hμ, hF, hX, hwX, hl⟩
      · exact hwR h
      · -- case (ii)
        obtain ⟨a, b, h1, h2, h3⟩ := h
        obtain ⟨hab, hsub⟩ := h1 t hn
        obtain ⟨h4, h5⟩ := h3 t hn (hnfwq.mono le_rfl hsub)
        have ha := hsub (left_mem_Icc.2 hab)
        have hb := hsub (right_mem_Icc.2 hab)
        by_cases hcab : c ∈ Icc (a t) (b t)
        · -- `Γ(t)` contains `c`: a part of length at least `2.7e-4` remains on the side of `q`
          obtain ⟨a', b', hc', hs', hl', hg⟩ := h5 c hcab hp
          have hab' : a' ≤ b' := hc'.1.trans hc'.2
          have key : ∀ x y, x ∈ Icc a' b' → y ∈ Icc a' b' → c ∈ uIcc x y → x ∈ uIcc w c →
              y ∈ uIcc c q → 4.5e-4 ≤ M.len t x y → False := fun x y hx hy hcxy hxw hyq hxy => by
            have h6 : M.len t x c ≤ M.len t w c := len_mono hxw right_mem_uIcc
            rw [len_add hcxy] at hxy
            have hyab := hsub (hs' hy)
            refine hdur ((F.durable_healthy t c y (fun u hu => ?_) (by linarith)).mono le_rfl
              fun u hu => by btw)
            have h7 : u ∈ Icc a' b' := by
              simp only [mem_Icc] at *; btw
            obtain ⟨h8, h9, h10⟩ := hg u h7
            refine ⟨h10, h8, h9, fun h11 => ?_⟩
            obtain ⟨s, hs, hf⟩ := exists_fold_of_zero (M := M) ⟨h8, h11⟩
            exact hnf u (by btw) s (Nat.lt_succ_of_le hs) hf
          have ha' := hsub (hs' (left_mem_Icc.2 hab'))
          have hb' := hsub (hs' (right_mem_Icc.2 hab'))
          have hcI : c ∈ uIcc a' b' := by rw [uIcc_of_le hab']; exact hc'
          rcases lt_or_gt_of_ne hwc with h6 | h6
          · exact key a' b' (left_mem_Icc.2 hab') (right_mem_Icc.2 hab') hcI
              (by simp only [mem_Icc] at hc'; btw) (by simp only [mem_Icc] at hc'; btw) hl'
          · exact key b' a' (right_mem_Icc.2 hab') (left_mem_Icc.2 hab') (by rwa [uIcc_comm])
              (by simp only [mem_Icc] at hc'; btw) (by simp only [mem_Icc] at hc'; btw)
              (by rwa [len_comm])
        · by_cases hin : Icc (a t) (b t) ⊆ uIoo c q
          · -- `Γ(t)` is contained in `(c, q)`
            exact hdur ⟨a, b, fun s hs => ⟨(h1 s (hn.trans hs)).1,
              (h2 t s hn hs.le).trans hin⟩, fun s s' hs hss' => h2 s s' (hn.trans hs) hss',
              fun s hs => h3 s (hn.trans hs)⟩
          · -- `Γ(t)` is contained in the arc between `w` and `c`, which is too short
            have hin' : ∀ u ∈ Icc (a t) (b t), u ∈ uIcc c w := by
              rw [not_subset] at hin
              obtain ⟨v, hv, hv'⟩ := hin
              intro u hu
              have h6 := hsub hv
              have h7 := hsub hu
              simp only [mem_Icc] at *
              btw
            have h6 := (h4 fun u hu => ⟨(harc u (hin' u hu)).1,
              by linarith [(harc u (hin' u hu)).2]⟩).1
            have h7 : M.len t (a t) (b t) ≤ M.len t w c :=
              len_mono (by rw [uIcc_comm]; exact hin' _ (left_mem_Icc.2 hab))
                (by rw [uIcc_comm]; exact hin' _ (right_mem_Icc.2 hab))
            linarith
      · -- case (iii)
        exact hdur (step_one_endZone F (IH45 t le_rfl) hC hq hnft hc hp hs hD hno hch hwalk hni
          hDi hF hμ hX hwX ((hlim μ hμ c' hF.hole.1).1 hl) (hdecr' c' (by btw using hX hwX hcwq))
          hiw hcwq hcwl)
  · -- `w` is regular but not healthy
    exact hdur (step_one_unhealthy F IH45 hC hq hnft hc hp hs hD hno hqR hch hwalk
      hni hDi hdecr' hiw hreg hwh hwn hDw (fun μ hμ c' hc' => (hlim μ hμ c' hc').2) hqcw hwc)

include F in
/-- **Lemma 5.16 (`le:line`) at time `m`** (Section 5.9), from Lemma 5.15 at the times `≤ m`. -/
theorem lineLemma_of_mainLemma {m : ℕ} (IH45 : ∀ s ≤ m, M.MainLemma s)
    (IH46 : ∀ s < m, M.LineLemma s) : M.LineLemma m := by
  intro q hC hq hp
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hqR := hq.regular F hC IH46
  have hDq : |M.D m q| < 3e-4 := hp.2
  have hDq0 := abs_nonneg (M.D m q)
  have hqh := hq.healthy F hqR hp.1 (by linarith)
  have h143 := F.no_early m q hp.1
  have hempty : M.NoFoldBefore m (uIoo q q) := fun u hu => by btw
  have hext : ∀ μ c X, M.ExtLine m q μ c X → (∃ c, M.TrueLine m q c ∧ M.H m c ≤ M.len m q c) ∨
      ∃ μ c X, M.ExtLine m q μ c X ∧ 1.19e-6 ≤ M.vdist μ c X m q := fun μ c X h =>
    Or.inr ⟨μ, c, X, h, F.c5_dist m q μ c X h⟩
  have h0 : M.D m q ≠ 0 := fun h => by
    have h1 := hq.le_len F le_rfl (trueLine_self (fold_of_zero F hqR ⟨hp.1, h⟩) hqR hqh)
    rw [len_self] at h1
    linarith
  obtain ⟨e, he, hdecr, hres⟩ := walk F hqh hp h0
  rcases hres with ⟨c₁, -, h1, h2, h3, h4, h5⟩ | ⟨hall, hlen⟩ | ⟨i, hi, hwalk, hni, hDi, hli, hfr⟩
  · -- `c₁` is a regular fold
    have hL := trueLine_of_walk F hp h1 h2 h3 h4 h5
    exact Or.inl ⟨c₁, hL, hq m le_rfl c₁ hL.1 h2⟩
  · -- `c₁` is an end of `S⁺`
    exfalso
    have h142 : 2e-3 ≤ M.len 142 q e := by
      rcases he with rfl | rfl
      · rw [len_comm]; linarith [hC.1]
      · linarith [hC.2]
    refine (F.durable_start q e h142).not_short (t := m) (by omega)
      (noFoldBefore_of_regular F fun u hu => (hall u (by btw)).1) (fun u hu => ?_)
      fun u hu v hv => ?_
    · have h3 := hall u (by btw)
      exact ⟨h3.2.2.1, by linarith [h3.2.2.2.1]⟩
    · have : M.len m u v ≤ M.len m q e := len_mono (by btw) (by btw)
      linarith
  obtain ⟨w, hw, hQ, hwi, hlim, hnfw, -, hbad⟩ := exists_stop_point F
    (Q := fun u => M.near m u ∧ |M.D m u| ≤ |M.D m q|) q (ε := 1e-11) (by norm_num) hi
    (fun u hu hui => (hwalk u hu hui).1)
    (hfr.mono fun w h => ⟨h.1, h.2.1, fun u hu => ⟨(h.2.2 u hu).1, (h.2.2 u hu).2.1⟩⟩)
  have hiw : i ∈ uIcc q w := by btw
  obtain ⟨hwn, hDw⟩ := hQ w right_mem_uIcc
  have hcwl : M.len m w q < 3.44e-4 := by
    rw [len_comm, len_add hiw]
    have := hwi m le_rfl
    linarith
  have harc : ∀ u ∈ uIcc q w, M.near m u ∧ |M.D m u| ≤ |M.D m q| := fun u hu => by
    by_cases h : u ∈ uIcc i w
    · exact hQ u h
    · have h1 := hwalk u (by btw) (by btw)
      exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  have hwq : w ≠ q := by
    rintro rfl
    rcases hbad with h | h
    · exact h hqR
    · exact h.1 hqh
  have hdecr' : ∀ a, w ∈ uIcc a q →
      ∀ᶠ v in 𝓝 q, v ∈ uIcc a q → v ≠ q → |M.D m v| < |M.D m q| := fun a ha =>
    decr_of_side hdecr hwq ha (by btw)
  rcases hbad with hwR | ⟨hwh, hreg⟩
  · -- `c₁` is not regular
    rcases IH45 m le_rfl q w hC hq (hnfw.mono le_rfl fun u hu => by btw) with h | ⟨n, hn, h⟩ |
      ⟨μ, c', X, hμ, hF, hX, hwX, hl⟩
    · exact absurd h hwR
    · exfalso
      refine h.not_short hn (hnfw.mono le_rfl fun u hu => by btw) (fun u hu => ?_)
        fun u hu v hv => ?_
      · obtain ⟨h1, h2⟩ := harc u (by btw)
        exact ⟨h1, by linarith⟩
      · have : M.len m u v ≤ M.len m w q := len_mono (by btw) (by btw)
        linarith
    · have hH := F.H_bounds μ c' hF.hole.1 hF.hole.2.1
      have hir := (hlim μ hμ c' hF.hole.1).1 hl
      have hW := walkToHole_of_endZone F hF hX hwX hir hqh hp hwalk hni hDi (hdecr' c' (by btw)) hiw
        right_mem_uIcc
      have hzz := zero_or_inFront F hF hμ hW (by linarith) (fun _ => hir) hqR (Or.inr hq)
      have h1n : ∀ s ∈ uIcc c' i, M.len μ c' s ≤ 1e-11 := fun s hs' => by
        have : M.len μ c' s ≤ M.len μ c' i := len_mono left_mem_uIcc hs'
        linarith
      -- the half-hole is short: otherwise the part `[0, 3e-9]` would be shorter than `1e-4`
      have hlb : M.len m c' (M.cut μ c' X m) < 1.2e-3 := by
        by_contra hlong
        obtain ⟨hb1, hb2⟩ := F.cut_mem μ c' X m hF.hole
        have hLP : M.LongPassage μ c' X m := by
          refine ⟨not_lt.1 hlong, ?_⟩
          rcases hzz with ⟨s, hs', hz⟩ | h
          · exact Or.inr ⟨s, by have := hW.mem_hole; btw, hz, by linarith [h1n s hs']⟩
          · exact Or.inl h
        set b := M.cut μ c' X m with hb
        obtain ⟨p, hp1, hp2⟩ := exists_len (M := M) (t := μ) (c := c') (q := b) (h := 3e-9)
          (by norm_num) (by linarith)
        have hwb : w ∈ uIcc c' b := mem_of_len_le (M := M) (t := μ) (q := X) hb1 hwX (by linarith)
        have hwp : w ∈ uIcc c' p := mem_of_len_le (M := M) (t := μ) (q := b) hp1 hwb (by linarith)
        have hpb : M.len m p b ≤ M.len m w q := len_mono (by btw) (by btw)
        have h5 := ((F.c7_four μ c' X m p hF hμ hLP hp1 hp2).2 (by linarith)).1
        rw [len_add hp1] at hlong
        linarith
      have hn0 : ∀ s ∈ uIcc c' i, ¬ M.Zero m s := fun s hs' hz => by
        have h2 := F.c7_one' μ c' X m s hF hμ hlb (by have := hW.mem_hole; btw) hz
        linarith [h1n s hs']
      have hfront := hzz.resolve_left fun ⟨s, hs', hz⟩ => hn0 s hs' hz
      have hC5 : M.C5 μ c' X m := ⟨hμ, hfront, hlb⟩
      exact hext μ c' X (extLine_of_walk F hq hF hC5 hW
        (endZone_close F hF.hole hF.good hC5 hW.mem_hole hir) right_mem_uIcc hempty
        (fun u hu hui => (hwalk u (by btw) hui).1) hn0)
  · -- `c₁` is regular but not healthy
    obtain ⟨μ, c'', hL, hd, hB, h37, h31⟩ := F.unhealthy m w (controlled F (hreg w right_mem_uIcc))
      hwn (by linarith) hwh
    have hμ := hB.2.1
    have hqδ := delta_le_of_unhealthy F (c'' := c'') hqR hμ h31 hDw (Or.inr hq)
    have hw'' := beyond_of_unhealthy F hreg hB hL hd hqδ
    have hiδ := (hlim μ hμ c'' hL.1).2 (by rwa [len_comm])
    obtain ⟨X, hE⟩ := extLine_of_unhealthy F hq hqh hp (Or.inr hq) hwalk hni hDi (hdecr' c'' hw'')
      hiw hreg hL hd hiδ hμ h37 hw'' hqδ right_mem_uIcc hempty hqR fun u hu _ => by
        rw [uIcc_self, mem_singleton_iff] at hu
        rw [hu]; exact hqR.mono hμ.le
    exact hext μ c'' X hE

include F in
/-- **Lemmas 5.15 (`le:main`) and 5.16 (`le:line`)**, proved together by induction on time. -/
theorem mainLemma_and_lineLemma (m : ℕ) : M.MainLemma m ∧ M.LineLemma m := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  have h45 : M.MainLemma m := by
    intro q c hC hq hnf
    by_cases hreg : M.Regular m c
    · exact Or.inl hreg
    right
    -- the first defect of `c`
    classical
    have hex : ∃ t, t < m ∧ M.Defect t c := by
      unfold Regular at hreg
      push Not at hreg
      exact hreg
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have hmin := fun s => Nat.find_min hex (m := s)
    set t := Nat.find hex
    have hc : M.Regular t c := fun s hs hd => hmin s hs ⟨hs.trans h1, hd⟩
    obtain ⟨hp, ⟨hs, hD, hno⟩ | ⟨c', hL, hl⟩⟩ := (M.defect_iff t c).1 h2
    · exact Or.inl ⟨t, h1, step_one F (fun s hs => (IH s (hs.trans_lt h1)).1)
        (fun s hs => (IH s (hs.trans_lt h1)).2) hC (hq.mono h1.le) (hnf.mono h1 Subset.rfl)
        hc hp hs hD hno⟩
    · exact step_two F (fun s hs => (IH s hs).1) (fun s hs => (IH s hs).2) hC hq hnf h1 hc hL hl
  refine ⟨h45, lineLemma_of_mainLemma F (fun s hs => ?_) fun s hs => (IH s hs).2⟩
  rcases hs.lt_or_eq with h | h
  · exact (IH s h).1
  · subst h; exact h45

include F in
/-- **Lemma 5.15 (`le:main`), the main lemma.** -/
theorem mainLemma (m : ℕ) : M.MainLemma m := (mainLemma_and_lineLemma F m).1

include F in
/-- **Lemma 5.16 (`le:line`).** -/
theorem lineLemma (m : ℕ) : M.LineLemma m := (mainLemma_and_lineLemma F m).2

end ArcModel

end HenonNewhouse.Arcs
