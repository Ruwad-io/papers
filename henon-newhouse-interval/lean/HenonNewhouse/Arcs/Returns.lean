import HenonNewhouse.Arcs.ShortArcs

/-!
# Lemma 5.18 (`le:c72`): when (C7)(2) can be used

A free point `q` is close to the tip of an older line at time `t`. The length of the image of the
end zone is not known. Then the leaf between the point `z₀` of the half-hole and `q` consists of
regular and healthy points that are not recent, and the band of a fold beyond `q` is far from the
end zone of the line. The proof is the one of Appendix B.

The paper assumes that the line is active until `t`. This follows from the other hypotheses, see
`ArcModel.follow_of_short`. So it is not a hypothesis of the theorems below.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

variable (F : M.Facts)

include F in
/-- **First remark of Appendix B**: "No point `c₂ ≠ c_L` of the end zone of `L` is ever a regular
fold." -/
theorem not_regular_fold_of_endZone {μ ν : ℕ} {c X c₂ : P} (hL : M.Hole μ c X)
    (hg : M.Good μ c X) (h : c₂ ∈ uIcc c X) (hne : c₂ ≠ c) (hl : M.len μ c c₂ < r)
    (hf : M.Fold ν c₂) : ¬ M.Regular ν c₂ := by
  intro hR
  have hr : r = 1e-11 := rfl
  have hL₂ : M.TrueLine μ c₂ c :=
    trueLine_of_good F hL.1 (hg.sub left_mem_uIcc h) (by linarith)
  have h1 : ¬ ν < μ := fun h' => not_fold_of_regular F (hg c₂ h).1 h' hf
  have h2 : ¬ μ < ν := fun h' => by
    have := hR.r_le hL₂ h'
    rw [len_comm] at this
    linarith
  obtain rfl : ν = μ := by omega
  exact hne (trueLine_unique F (trueLine_self hf hR (hg c₂ h).2.1) hL₂)

include F in
/-- **Second remark of Appendix B.** Let the fold `c` of time `μ` (`c_L` and `m_L` in the paper) be on
a true line of time `ν`, whose fold `c₂` is another point. Then `ν < μ`. The case `ν > μ` is excluded
because `c` has a defect at time `μ`, and the case `ν = μ` because there would again be two zeros of
`D` on an arc of healthy points at a passage. -/
theorem lt_of_beyond {μ ν : ℕ} {c c₂ : P} (hc : M.Fold μ c) (h : M.TrueLine ν c c₂)
    (hne : c ≠ c₂) : ν < μ := by
  obtain ⟨hR, hh, -⟩ := h.2 c left_mem_uIcc
  have h1 : ¬ μ < ν := fun h' => not_fold_of_regular F hR h' hc
  by_contra h2
  obtain rfl : ν = μ := by omega
  exact hne (trueLine_unique F (trueLine_self hc hR hh) h)

include F in
/-- **Step 1 of Appendix B**: "every point `u` between the end zone of `L` and `q` is regular until
`t`." Only the length of the arc from `u` to `q` is used. -/
theorem regular_of_short {t μ : ℕ} {q c X u : P} (hC : M.Central q) (hq : M.Free t q)
    (hqh : M.healthy t q) (hqn : M.near t q) (hDq : |M.D t q| < 3.3e-4) (hL : M.Hole μ c X)
    (hg : M.Good μ c X) (hX : X ∈ uIcc c q) (hu : u ∈ uIcc c q)
    (hur : r ≤ M.len μ c u) (hl : M.len t u q < 4.5e-4)
    (hnf : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → ∀ s < t, ¬ M.Fold s u) : M.Regular t u := by
  have hr : r = 1e-11 := rfl
  have hH := F.H_bounds μ c hL.1 hL.2.1
  have hnfu : M.NoFoldBefore t (uIoo u q) := fun v hv =>
    hnf v (by btw using hv hu) (hur.trans (len_mono left_mem_uIcc (by btw using hv hu)))
  rcases shortArc F hC hq hqh hqn hDq hnfu hl with h | ⟨μ', c', X', hμ', hF', hX', huX', hl'⟩
  · exact h
  exfalso
  -- the fold `c'` is not at `q` or beyond `q`, because `q` is free
  have hqL := hq.le_len F hμ'.le (hF'.trueLine F left_mem_uIcc)
  have h2 : q ∉ uIcc c' u := fun h => by
    have : M.len μ' c' q ≤ M.len μ' c' u := len_mono left_mem_uIcc h
    rw [len_comm] at this
    linarith
  by_cases h3 : c' ∈ uIcc c q
  · by_cases h4 : r ≤ M.len μ c c'
    · -- outside the end zone of `L` there is no fold
      exact hnf c' h3 h4 μ' hμ' hF'.hole.1
    · by_cases h5 : c' = c
      · -- `u` is not in the end zone of `L`
        subst h5
        have h6 : ¬ μ' < μ := fun h => hL.1.2 μ' h hF'.hole.1.1
        have h7 : ¬ μ < μ' := fun h => hF'.hole.1.2 μ h hL.1.1
        obtain rfl : μ' = μ := by omega
        linarith
      · exact not_regular_fold_of_endZone F hL hg
          (mem_of_len_le (M := M) (t := μ) hX h3 (by rw [hL.2.2]; linarith)) h5 (not_le.1 h4)
          hF'.hole.1 hF'.hole.2.1
  · -- `c` is between `c'` and `u`, so it has a defect before `μ`
    have h4 : c ∈ uIcc c' u := by btw using h2 h3 hu
    have h5 : c ∈ uIcc c' X' := by btw using h4 huX'
    have h6 : c ≠ c' := by rintro rfl; exact h3 left_mem_uIcc
    have h7 := lt_of_beyond F hL.1 (hF'.trueLine F h5) h6
    have h8 := hL.2.1.r_le (hF'.trueLine F h5) h7
    have h9 : M.len μ' c' c ≤ M.len μ' c' u := len_mono left_mem_uIcc h4
    rw [len_comm] at h8
    linarith

include F in
/-- **Step 2 of Appendix B**: "the points between `z₀` and `q`, or `c'`, are healthy and not
recent." Here `q'` is the free point `q`, or a fold of time `t` beyond `q`. -/
theorem healthy_of_short {t μ : ℕ} {q' c X u₀ : P} (hL : M.Hole μ c X) (hg : M.Good μ c X)
    (hμ : μ < t) (hX : X ∈ uIcc c q') (hq' : M.Free t q' ∨ M.Zero t q') (hqn : M.near t q')
    (hDq : |M.D t q'| < 3.3e-4) (hreg : ∀ u ∈ uIcc c q', r ≤ M.len μ c u → M.Regular t u)
    (hu₀ : u₀ ∈ uIcc c q') (hz : (if t ≤ μ + 37 then δ else r) ≤ M.len μ c u₀)
    (hl : M.len t u₀ q' < 4.5e-4) :
    M.healthy t u₀ ∧ ¬ M.Recent t u₀ ∧ M.near t u₀ ∧ |M.D t u₀| < 1e-3 := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hH := F.H_bounds μ c hL.1 hL.2.1
  have hrz : r ≤ M.len μ c u₀ := by
    refine le_trans ?_ hz
    split_ifs <;> norm_num [hδ, hr]
  have hreg' : ∀ w ∈ uIcc u₀ q', M.Regular t w := fun w hw =>
    hreg w (by btw using hw hu₀) (hrz.trans (len_mono left_mem_uIcc (by btw using hw hu₀)))
  -- a point `w` between `u₀` and `q'` cannot come from the end zone of another line
  have key : ∀ w ∈ uIcc u₀ q', M.near t w → |M.D t w| < 1e-3 →
      M.healthy t w ∧ ¬ M.Recent t w := by
    intro w hw hwn hwD
    have hwc : w ∈ uIcc c q' := by btw using hw hu₀
    have hu₀w : M.len μ c u₀ ≤ M.len μ c w := len_mono left_mem_uIcc (by btw using hw hu₀)
    have hwR := hreg' w hw
    by_contra hbad
    obtain ⟨ν, c'', hL'', hd, hB, h37⟩ : ∃ ν c'', M.TrueLine ν w c'' ∧ M.len ν w c'' < δ ∧
        M.BlockFrom ν t w ∧ t ≤ ν + 37 := by
      by_cases hh : M.healthy t w
      · have hrec : M.Recent t w := by by_contra h; exact hbad ⟨hh, h⟩
        obtain ⟨ν, c'', h1, h2, h3, h4⟩ := hrec
        exact ⟨ν, c'', h1, h2, h3, by omega⟩
      · obtain ⟨ν, c'', h1, h2, h3, h4, -⟩ := F.unhealthy t w (controlled F hwR) hwn hwD hh
        exact ⟨ν, c'', h1, h2, h3, h4⟩
    have hν := hB.2.1
    have hr'' := (hL''.2 c'' right_mem_uIcc).1
    have hgw := good_of_stop F hL'' hB.1
    have hH'' := F.H_bounds ν c'' hL''.1 hr''
    -- a point of the arc from `w` to `c''` is not a zero of `D` at a time in `(ν, ν + 49)`
    have hzero : ∀ v ∈ uIcc w c'', ∀ s, ν < s → M.Zero s v → ν + 49 ≤ s := fun v hv s hs hzv => by
      refine F.c7_one ν c'' v s hL''.1 (hgw.sub right_mem_uIcc hv) ?_ hs hzv
      have : M.len ν c'' v ≤ M.len ν w c'' := len_mono right_mem_uIcc hv
      linarith
    by_cases hA : c ∈ uIcc w c''
    · by_cases h3 : c = c''
      · -- `c''` is `c`: then `w` started at a distance less than `δ`
        subst h3
        have h6 : ¬ ν < μ := fun h => hL.1.2 ν h hL''.1.1
        have h7 : ¬ μ < ν := fun h => hL''.1.2 μ h hL.1.1
        obtain rfl : ν = μ := by omega
        rw [ite_eq_left h37] at hz
        rw [len_comm] at hd
        linarith
      · -- `c''` is beyond `c`
        have h2 := lt_of_beyond F hL.1 (hL''.sub hA) h3
        have := hzero c hA μ h2 hL.1.1
        omega
    · by_cases hB' : q' ∈ uIcc w c''
      · -- `c''` is `q'`, or beyond `q'`
        rcases hq' with hf | hz'
        · have h1 := hf.le_len F hν.le hL''
          have h2 : M.len ν q' c'' ≤ M.len ν w c'' := len_mono hB' right_mem_uIcc
          linarith
        · have := hzero q' hB' t hν hz'
          omega
      · -- `c''` is between `c` and `q'`
        have h1 : c'' ∈ uIcc c q' ∧ c'' ≠ c := by btw using hA hB' hwc
        by_cases h2 : r ≤ M.len μ c c''
        · exact not_fold_of_regular F (hreg c'' h1.1 h2) hν hL''.1
        · exact not_regular_fold_of_endZone F hL hg
            (mem_of_len_le (M := M) (t := μ) hX h1.1 (by rw [hL.2.2]; linarith)) h1.2
            (not_le.1 h2) hL''.1 hr''
  suffices h : M.near t u₀ ∧ |M.D t u₀| < 1e-3 by
    obtain ⟨h1, h2⟩ := key u₀ left_mem_uIcc h.1 h.2
    exact ⟨h1, h2, h⟩
  rw [len_comm] at hl
  have harc := arc_near F (t := t) (z := q') (v := u₀) hqn
    (fun u hu _ hn hD => by
      rw [uIcc_comm] at hu
      exact ⟨hreg' u hu, (key u hu hn hD).1⟩)
    (by linarith) u₀ right_mem_uIcc
  exact ⟨harc.1, by linarith [harc.2]⟩

include F in
/-- **Lemma 5.18(1) (`le:c72`).** Let `L = (μ, c, X)` be a line whose half-hole is regular, healthy
and not recent at time `μ`. Let `q` be free until `t`, and healthy with `|D(q)| < 3.3e-4` at time
`t`, and let `X` be between `c` and `q`. "Let `Λ` be the part of the arc from `c_L` to `q` outside
the end zone of `L`. Suppose that the image of `Λ` at time `t` is shorter than `4.5e-4`, and that no
point of `Λ` is a fold at a time `< t`." Then "the points between `z₀` and `q` are regular, healthy
and not recent, with `|D| < 1e-3`. At least 22 steps have passed since `m_L`." -/
theorem short_hole {t μ : ℕ} {q c X : P} (hC : M.Central q) (hq : M.Free t q)
    (hqh : M.healthy t q) (hqn : M.near t q) (hDq : |M.D t q| < 3.3e-4) (hL : M.Hole μ c X)
    (hg : M.Good μ c X) (hμ : μ < t) (hX : X ∈ uIcc c q)
    (hl : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → M.len t u q < 4.5e-4)
    (hnf : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → ∀ s < t, ¬ M.Fold s u) :
    (∀ u ∈ uIcc c q, (if t ≤ μ + 37 then δ else r) ≤ M.len μ c u →
      M.Regular t u ∧ M.healthy t u ∧ ¬ M.Recent t u ∧ M.near t u ∧ |M.D t u| < 1e-3) ∧
    μ + 22 ≤ t := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hH := F.H_bounds μ c hL.1 hL.2.1
  have hreg : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → M.Regular t u := fun u hu hur =>
    regular_of_short F hC hq hqh hqn hDq hL hg hX hu hur (hl u hu hur) hnf
  have h1 : ∀ u ∈ uIcc c q, (if t ≤ μ + 37 then δ else r) ≤ M.len μ c u →
      M.Regular t u ∧ M.healthy t u ∧ ¬ M.Recent t u ∧ M.near t u ∧ |M.D t u| < 1e-3 := by
    intro u hu hz
    have hur : r ≤ M.len μ c u := by
      refine le_trans ?_ hz
      split_ifs <;> norm_num [hδ, hr]
    exact ⟨hreg u hu hur, healthy_of_short F hL hg hμ hX (Or.inl hq) hqn hDq hreg hu hz
      (hl u hu hur)⟩
  refine ⟨h1, ?_⟩
  have hXl : M.len μ X c = M.H μ c := by rw [len_comm]; exact hL.2.2
  obtain ⟨-, -, -, h2, h3⟩ := h1 X hX (by rw [hL.2.2]; split_ifs <;> linarith)
  have hF : M.Follow μ c X (μ + 1) :=
    ⟨hL, hg, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
  exact F.arrival_late μ t X c (hF.stop F right_mem_uIcc) (hF.trueLine F right_mem_uIcc)
    (hg.sub right_mem_uIcc left_mem_uIcc) (by rw [hXl]; linarith) (by rw [hXl]; linarith) hμ h2 h3

include F in
/-- **The line of Lemma 5.18 (`le:c72`) is active until `t`**, and no fold has appeared in its
half-hole. Otherwise consider the first time `s` at which the process of (C7) ends or a fold appears
in the half-hole. This fold is in the end zone, so in all cases Step 3 of the proof of Lemma 5.15
(`le:main`) gives an arc outside the end zone that is durable from `s` on, with `s ≥ μ + 41`. But at
time `t` the arc `Λ` is short, and by part (1) it is contained in `{|D| < 1e-3}`. -/
theorem follow_of_short {t μ : ℕ} {q c X : P} (hC : M.Central q) (hq : M.Free t q)
    (hqh : M.healthy t q) (hqn : M.near t q) (hDq : |M.D t q| < 3.3e-4) (hL : M.Hole μ c X)
    (hg : M.Good μ c X) (hμ : μ < t) (hX : X ∈ uIcc c q)
    (hl : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → M.len t u q < 4.5e-4)
    (hnf : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → ∀ s < t, ¬ M.Fold s u) : M.Follow μ c X t := by
  have hr : r = 1e-11 := rfl
  have hH := F.H_bounds μ c hL.1 hL.2.1
  have h1 := (short_hole F hC hq hqh hqn hDq hL hg hμ hX hl hnf).1
  classical
  by_cases hex : ∃ s, μ < s ∧ s < t ∧ (M.EndAt μ c X s ∨ ∃ u ∈ uIcc c X, M.Fold s u)
  swap
  · exact ⟨hL, hg, fun s h2 h3 h4 => hex ⟨s, h2, h3, Or.inl h4⟩,
      fun s h2 h3 u hu h4 => hex ⟨s, h2, h3, Or.inr ⟨u, hu, h4⟩⟩⟩
  exfalso
  obtain ⟨h2, h3, h4⟩ := Nat.find_spec hex
  have hmin := fun s => Nat.find_min hex (m := s)
  set s := Nat.find hex
  have hF : M.Follow μ c X s := ⟨hL, hg,
    fun s' h5 h6 h7 => hmin s' h6 ⟨h5, h6.trans h3, Or.inl h7⟩,
    fun s' h5 h6 u hu h7 => hmin s' h6 ⟨h5, h6.trans h3, Or.inr ⟨u, hu, h7⟩⟩⟩
  -- the point `c₀` at distance `1e-10` is outside the end zone
  obtain ⟨c₀, hc₀, hc₀l⟩ := exists_len (M := M) (t := μ) (c := c) (q := X) (h := 1e-10)
    (by norm_num) (by rw [hL.2.2]; linarith)
  have hc₀q : c₀ ∈ uIcc c q := by btw using hc₀ hX
  have hout : ∀ u ∈ uIcc c₀ q, u ∈ uIcc c q ∧ r ≤ M.len μ c u := fun u hu => by
    have h5 : M.len μ c c₀ ≤ M.len μ c u := len_mono left_mem_uIcc (by btw using hu hc₀q)
    exact ⟨by btw using hu hc₀q, by linarith⟩
  have hnft : M.NoFoldBefore t (uIoo c₀ q) := fun u hu => by
    have h5 := hout u (mem_uIcc_of_uIoo hu).1
    exact hnf u h5.1 h5.2
  have hnfs := hnft.mono h3.le Subset.rfl
  have hqs := hq.mono h3.le
  -- `(c₀, q)` contains no durable arc
  have key : M.Durable s (uIoo c₀ q) → μ + 41 ≤ s → False := fun hD h41 => by
    refine hD.not_short h3 hnft (fun u hu => ?_) fun u hu v hv => ?_
    · have h5 := hout u (mem_uIcc_of_uIoo hu).1
      have h6 := h1 u h5.1 (by rw [ite_eq_right (by omega)]; exact h5.2)
      exact ⟨h6.2.2.2.1, h6.2.2.2.2⟩
    · exact (len_mono (mem_uIcc_of_uIoo hu).1 (mem_uIcc_of_uIoo hv).1).trans_lt
        (hl c₀ hc₀q (by linarith))
  have hlong : ¬ M.LongPassage μ c X s := fun h => by
    obtain ⟨hb1, hb2⟩ := F.cut_mem μ c X s hL
    obtain ⟨p, hp1, hp2⟩ := exists_len (M := M) (t := μ) (c := c) (q := M.cut μ c X s) (h := 3e-9)
      (by norm_num) (by linarith)
    exact key (durable_of_longPassage F (mainLemma F s) hC hqs hF h2 hX hc₀q hnfs h (c₁ := c₀)
      right_mem_uIcc (by rw [hc₀l]; norm_num) (by rw [len_self]; norm_num) (Or.inl rfl))
      (F.c7_four μ c X s p hF h2 h hp1 hp2).1.1
  rcases h4 with (h4 | h4 | h4) | ⟨u, hu, h4⟩
  · -- End 1: a zero of `D` outside the end zone
    obtain ⟨u, hu, hz, hlu⟩ := F.c7_end1 μ c X s hF h2 h4
    obtain ⟨s', hs', hf⟩ := exists_fold_of_zero hz
    exact hnf u (by btw using hu hX) (by linarith) s' (by omega) hf
  · -- End 2
    obtain ⟨a, b, hb, ha, hda, hlab, hS⟩ := F.c7_end2 μ c X s hF h2 h4
    refine key (durable_of_safe F (mainLemma F s) hC hqs hF h2 hX hnfs ha hb hda hS ?_ hlab) hS.1
    exact mem_of_len_le (M := M) (t := μ) (q := X) (by btw using ha hb) hc₀ (by linarith)
  · -- End 3
    exact hlong (F.c7_end3 μ c X s hF h2 h4)
  · -- a fold in the half-hole is in the end zone
    have h5 : M.len μ c u < r := by
      by_contra h
      exact hnf u (by btw using hu hX) (not_lt.1 h) s h3 h4
    refine hlong ⟨?_, Or.inr ⟨u, hu, h4.1, by linarith⟩⟩
    by_contra h6
    have := F.c7_one' μ c X s u hF h2 (not_le.1 h6) hu h4.1
    linarith

include F in
/-- **Lemma 5.18(2) (`le:c72`).** In the situation of part (1), "let `c'` be a regular fold of time
`t` such that `c_L`, `X*`, `q`, `c'` are in this order on the leaf (`q = X*` is allowed). Suppose
that the points between `q` and `c'` are regular until `t`, and that the arc from `c_L` to `c'`
without the end zone has at time `t` an image shorter than `4.5e-4`. Then the band of `c'` is at a
distance at least `4000H'` from the image of the end zone of `L`." -/
theorem band_far {t μ : ℕ} {q c X c' : P} (hC : M.Central q) (hq : M.Free t q)
    (hqh : M.healthy t q) (hqn : M.near t q) (hDq : |M.D t q| < 3.3e-4) (hL : M.Hole μ c X)
    (hg : M.Good μ c X) (hμ : μ < t) (hX : X ∈ uIcc c q)
    (hnf : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → ∀ s < t, ¬ M.Fold s u) (hc' : M.Fold t c')
    (hqc : q ∈ uIcc c c') (hreg' : ∀ u ∈ uIcc q c', M.Regular t u)
    (hl : ∀ u ∈ uIcc c c', r ≤ M.len μ c u → M.len t u c' < 4.5e-4) :
    ∀ v ∈ uIcc c X, M.len μ c v ≤ 1.1e-11 → 4000 * M.H t c' ≤ M.len t v c' := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hr' := hreg' c' right_mem_uIcc
  have hlq : ∀ u ∈ uIcc c q, r ≤ M.len μ c u → M.len t u q < 4.5e-4 := fun u hu hur =>
    (len_mono left_mem_uIcc (by btw using hu hqc)).trans_lt (hl u (by btw using hu hqc) hur)
  have hF := follow_of_short F hC hq hqh hqn hDq hL hg hμ hX hlq hnf
  have h22 := (short_hole F hC hq hqh hqn hDq hL hg hμ hX hlq hnf).2
  have hXc : X ∈ uIcc c c' := by btw using hX hqc
  -- `c'` is beyond `X`, because `q` is free
  have hcX : c' ∉ uIcc c X := fun h => by
    have h1 : q = c' := by btw using h hX hqc
    have h2 := hq t le_rfl c' hc' hr'
    rw [h1, len_self] at h2
    linarith [(F.H_bounds t c' hc' hr').1]
  have hreg : ∀ u ∈ uIcc c c', r ≤ M.len μ c u → M.Regular t u := fun u hu hur => by
    by_cases h : u ∈ uIcc c q
    · exact regular_of_short F hC hq hqh hqn hDq hL hg hX h hur (hlq u h hur) hnf
    · exact hreg' u (by btw using h hu hqc)
  have hD0 : |M.D t c'| < 3.3e-4 := by rw [hc'.1.2, abs_zero]; norm_num
  refine F.c7_two μ c X t c' hF h22 hXc hcX hc' hr' fun u hu hz => ?_
  have hur : r ≤ M.len μ c u := by
    refine le_trans ?_ hz.le
    split_ifs <;> norm_num [hδ, hr]
  have h1 := healthy_of_short F hL hg hμ hXc (Or.inr hc'.1) hc'.1.1 hD0 hreg hu hz.le (hl u hu hur)
  exact ⟨hreg u hu hur, h1.1, h1.2.1, hl u hu hur⟩

end ArcModel

end HenonNewhouse.Arcs
