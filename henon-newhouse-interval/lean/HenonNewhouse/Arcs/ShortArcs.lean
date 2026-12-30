import HenonNewhouse.Arcs.Tips

/-!
# Lemma 5.17 (`le:46A`): short arcs that end at a tip

For an arc `(c, q)` that is short at time `t`, case (ii) of Lemma 5.15 (`le:main`) is excluded,
even if the image of the arc is not contained in `{|D| < 1e-3}`.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

variable (F : M.Facts)

include F in
/-- **Lemma 5.17 (`le:46A`)**, deduced from Lemma 5.15 at time `t`. Let `q` be free until `t`, and
at time `t` healthy, near the fold of a line, with `|D(q)| < 3.3e-4`. Let `c` be such that `(c,
q)` has no fold until `t - 1` and such that the image of this arc at time `t` has length less than
`4.5e-4`. Then `c` satisfies (i) or (iii) of Lemma 5.15 at time `t`. -/
theorem shortArc_of_mainLemma {t : ℕ} {q c : P} (h45 : M.MainLemma t) (hC : M.Central q)
    (hq : M.Free t q) (hqR : M.Regular t q) (hqh : M.healthy t q) (hqn : M.near t q)
    (hDq : |M.D t q| < 3.3e-4) (hnf : M.NoFoldBefore t (uIoo c q)) (hl : M.len t c q < 4.5e-4) :
    M.Regular t c ∨ M.EndZone t c q := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hDq0 := abs_nonneg (M.D t q)
  rcases first_bad (fun u => M.Regular t u ∧ M.healthy t u) q c with h | ⟨i, hi, hgood, hfr⟩
  · exact Or.inl (h c right_mem_uIcc).1
  have hiq : M.len t q i ≤ M.len t c q := by
    rw [len_comm t c q]; exact len_mono left_mem_uIcc hi
  -- the points between `i` and `q` are at `|D| < 1e-3`
  have harc := arc_near F (t := t) (z := q) (v := i) hqn
    (fun u hu hui _ _ => hgood u hu hui) (by linarith)
  have hDarc : ∀ u ∈ uIcc q i, |M.D t u| < 8.3e-4 := fun u hu => by
    have h1 : M.len t q u ≤ M.len t q i := len_mono left_mem_uIcc hu
    linarith [(harc u hu).2]
  have hni := (harc i right_mem_uIcc).1
  have hDi := hDarc i right_mem_uIcc
  -- the point `u` of the paper is the point `w`
  have hfr' : ∃ᶠ w in 𝓝 i, w ∈ uIcc i c ∧ ¬ (M.Regular t w ∧ M.healthy t w) ∧
      ∀ u ∈ uIcc i w, M.near t u ∧ |M.D t u| < 8.3e-4 := by
    by_cases hih : M.Regular t i ∧ M.healthy t i
    · have e1 := F.near_margin t i hih.1 hih.2 hni (by linarith)
      have e2 := eventually_abs_lt F hni hDi
      exact (hfr.and_eventually (eventually_arc (e1.and e2))).mono fun w h => ⟨h.1.1, h.1.2, h.2⟩
    · refine frequently_iff.2 fun {N} hN =>
        ⟨i, mem_of_mem_nhds hN, left_mem_uIcc, hih, fun u hu => ?_⟩
      rw [uIcc_self, mem_singleton_iff] at hu
      rw [hu]; exact ⟨hni, hDi⟩
  obtain ⟨w, hw, hQ, -, -, -, -, hbad⟩ := exists_stop_point F
    (Q := fun u => M.near t u ∧ |M.D t u| < 8.3e-4) q (ε := 1) one_pos hi
    (fun u hu hui => (hgood u hu hui).1) hfr'
  have hwc : w ∈ uIcc c q := by btw
  have hwarc : ∀ u ∈ uIcc w q, M.near t u ∧ |M.D t u| < 8.3e-4 := fun u hu => by
    by_cases h : u ∈ uIcc i w
    · exact hQ u h
    · exact ⟨(harc u (by btw)).1, hDarc u (by btw)⟩
  obtain ⟨hwn, hDw⟩ := hwarc w left_mem_uIcc
  rcases hbad with hwR | ⟨hwh, hreg⟩
  · -- (A) `u` is not regular until `t`
    rcases h45 q w hC hq (hnf.mono le_rfl fun u hu => by btw) with h | ⟨n, hn, h⟩ |
      ⟨μ, c', X, hμ, hF, hX, hwX, hlw⟩
    · exact absurd h hwR
    · exfalso
      refine h.not_short hn (hnf.mono le_rfl fun u hu => by btw) (fun u hu => ?_)
        fun u hu v hv => ?_
      · obtain ⟨h1, h2⟩ := hwarc u (by btw)
        exact ⟨h1, by linarith⟩
      · have : M.len t u v ≤ M.len t c q := len_mono (by btw) (by btw)
        linarith
    · -- the end zone contains `c` too
      have h1 : c' ∉ uIoo c q := fun h => hnf c' h μ hμ hF.hole.1
      have hqX := hq.le_len F hμ.le (hF.trueLine F left_mem_uIcc)
      have h2 : q ∉ uIcc c' w := fun h => by
        have : M.len μ c' q ≤ M.len μ c' w := len_mono left_mem_uIcc h
        rw [len_comm] at this
        linarith
      have h3 : c ∈ uIcc c' w := by btw
      have h4 : M.len μ c' c ≤ M.len μ c' w := len_mono left_mem_uIcc h3
      exact Or.inr ⟨μ, c', X, hμ, hF, hX, by btw, by linarith⟩
  · -- (B) `u` is regular until `t`, but not healthy
    obtain ⟨μ, c'', hL, hd, hB, h37, h31⟩ := F.unhealthy t w (controlled F (hreg w right_mem_uIcc))
      hwn (by linarith) hwh
    have hμ := hB.2.1
    have hr'' := (hL.2 c'' right_mem_uIcc).1
    have hH := F.H_bounds μ c'' hL.1 hr''
    have h1 : c'' ∉ uIcc q w := fun h => not_regular_of_trueLine hL hμ (hreg c'' h)
    have h2 : c'' ∉ uIoo c q := fun h => hnf c'' h μ hμ hL.1
    have h3 : q ∉ uIcc w c'' := fun h => by
      have h4 := hq.le_len F hμ.le hL
      have h5 : M.len μ q c'' ≤ M.len μ w c'' := len_mono h right_mem_uIcc
      linarith
    have hcw : c ∈ uIcc c'' w := by btw
    have hwq : w ∈ uIcc c'' q := by btw
    obtain ⟨X, hXq, hHole⟩ := exists_hole hq hμ.le hL.1 hr'' (by linarith)
    have hwX : w ∈ uIcc c'' X :=
      mem_of_len_le (M := M) (t := μ) hXq hwq (by rw [hHole.2.2, len_comm]; linarith)
    have hreg' : ∀ u ∈ uIcc c'' X, M.Regular μ u := fun u hu => by
      by_cases h : u ∈ uIcc c'' w
      · exact (hL.2 u (by btw)).1
      · exact (hreg u (by btw)).mono hμ.le
    have hg : M.Good μ c'' X := good_of_free F hq hμ hHole hXq
      (hnf.mono le_rfl fun u hu => by btw) (Or.inl right_mem_uIcc) hreg'
    have hF : M.Follow μ c'' X t := follow_of_early F (y := w) hHole hg (by rwa [len_comm])
      (fun u hu _ s hs => not_fold_of_regular F (hreg u (by btw)) hs) (by omega)
    have hcL : M.TrueLine μ c c'' := hL.sub (by btw)
    have hcl : M.len μ c c'' ≤ M.len μ w c'' := len_mono (by btw) right_mem_uIcc
    have hcg : M.Good μ c c'' := hg.sub (by btw) left_mem_uIcc
    by_cases hrc : M.len μ c c'' < r
    · exact Or.inr ⟨μ, c'', X, hμ, hF, hXq, by btw, by rwa [len_comm]⟩
    rw [not_lt] at hrc
    left
    by_contra hcR
    -- the first defect of `c`
    classical
    have hex : ∃ s, s < t ∧ M.Defect s c := by
      unfold Regular at hcR
      push Not at hcR
      exact hcR
    obtain ⟨hs, hdef⟩ := Nat.find_spec hex
    have hmin := fun s => Nat.find_min hex (m := s)
    set s := Nat.find hex
    have hcs : M.Regular s c := fun s' hs' hd' => hmin s' hs' ⟨hs'.trans hs, hd'⟩
    have hμs : μ ≤ s := by
      by_contra h
      exact (hcL.2 c left_mem_uIcc).1 s (not_le.1 h) hdef
    rcases (M.defect_iff s c).1 hdef with ⟨hp, ⟨hst, hDc, hno⟩ | ⟨c₂, hL₂, hl₂⟩⟩
    · -- `c` is at a stop, on no line
      rcases hμs.lt_or_eq with hlt | heq
      · have hst' : M.stop μ c := by
          by_contra hns
          refine (hcg c left_mem_uIcc).2.2 (F.transit μ c (controlled F (hcL.2 c left_mem_uIcc).1)
            (hcL.2 c left_mem_uIcc).2.2 ?_ hns)
          have := abs_le_of_trueLine F hcL
          linarith
        have h4 : ¬ s ≤ μ + 31 := fun h =>
          F.no_early_stop μ s c c'' hst' hcL hcg hrc (by linarith) hlt h hst
        have := F.no_return s t c q hp hqn (by linarith) hs (by omega)
        linarith
      · exact hno (Or.inl ⟨c'', by rw [← heq]; exact hcL⟩)
    · -- `c` is at distance less than `r` from the fold `c₂` of a true line
      rcases hμs.lt_or_eq with hlt | heq
      · have h4 : c₂ ∉ uIoo c q := fun h => hnf c₂ h s hs hL₂.1
        have h5 : q ∉ uIcc c c₂ := fun h => by
          have h6 := hq.le_len F hs.le hL₂
          have h7 : M.len s q c₂ ≤ M.len s c c₂ := len_mono h right_mem_uIcc
          linarith
        by_cases h6 : c₂ ∈ uIcc c'' c
        · have h7 : M.len μ c'' c₂ ≤ M.len μ c'' c := len_mono left_mem_uIcc h6
          rw [len_comm μ c'' c] at h7
          have := F.c7_one μ c'' c₂ s hL.1 (hg.sub left_mem_uIcc (by btw)) (by linarith) hlt
            hL₂.1.1
          omega
        · -- `c₂` is beyond `c''`, which has a defect at time `μ`
          exact not_fold_of_regular F (hL₂.2 c'' (by btw)).1 hlt hL.1
      · rw [← heq] at hL₂ hl₂
        rw [trueLine_unique F hL₂ hcL] at hl₂
        linarith

include F in
/-- **Lemma 5.17 (`le:46A`).** -/
theorem shortArc {t : ℕ} {q c : P} (hC : M.Central q) (hq : M.Free t q) (hqh : M.healthy t q)
    (hqn : M.near t q) (hDq : |M.D t q| < 3.3e-4) (hnf : M.NoFoldBefore t (uIoo c q))
    (hl : M.len t c q < 4.5e-4) : M.Regular t c ∨ M.EndZone t c q :=
  shortArc_of_mainLemma F (mainLemma F t) hC hq
    (hq.regular F hC fun s _ => lineLemma F s) hqh hqn hDq hnf hl

end ArcModel

end HenonNewhouse.Arcs
