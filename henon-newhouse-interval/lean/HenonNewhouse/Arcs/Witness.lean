import HenonNewhouse.Arcs.Facts

/-!
# The hypotheses are compatible

`ArcModel.witness` is a model with one fold, at time 143, that satisfies all the hypotheses
`Facts`. At time 143 every point close to the fold is healthy, at a stop and on a true line; no
point returns later. So the hypotheses do not contradict each other, and they allow folds, lines
and defects. This says nothing about the Hénon map: there the hypotheses are the facts verified by
computer.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

/-- The segment `[0, 1]`, of length `10` at all times. The fold is the point `1/2` at time `143`. -/
noncomputable def witness : ArcModel (Icc (0 : ℝ) 1) where
  pos _ u := 10 * (u : ℝ)
  pos_strictMono _ u v h := by
    have : (u : ℝ) < v := h
    simp only; linarith
  pos_cont _ := by fun_prop
  D _ u := 10 * (u : ℝ) - 5
  near t u := t = 143 ∧ |10 * (u : ℝ) - 5| ≤ 2e-3
  healthy _ _ := True
  stop t u := t = 143 ∧ |10 * (u : ℝ) - 5| ≤ 2e-3
  leaves _ _ := False
  H _ _ := 5e-8
  inFront _ _ _ _ := False
  vdist _ _ _ _ _ := 1
  cut _ _ X _ := X
  end1 _ _ _ _ := False
  end2 _ _ _ _ := False
  end3 _ _ _ _ := False

theorem witness_len (t : ℕ) (u v : Icc (0 : ℝ) 1) :
    witness.len t u v = |10 * (u : ℝ) - 10 * (v : ℝ)| := rfl

theorem witness_zero {t : ℕ} {u : Icc (0 : ℝ) 1} (h : witness.Zero t u) :
    t = 143 ∧ (u : ℝ) = 1 / 2 := by
  have h1 : 10 * (u : ℝ) - 5 = 0 := h.2
  exact ⟨h.1.1, by linarith⟩

/-- A closed arc of length at least `1.9e-3` whose points are in `Γ` proves that `Γ` is durable. -/
theorem witness_durable (n : ℕ) (Γ : Set (Icc (0 : ℝ) 1)) (a b : Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hs : Icc a b ⊆ Γ) (h : n < 143 → 1.9e-3 ≤ 10 * (b : ℝ) - 10 * (a : ℝ)) :
    witness.Durable n Γ := by
  refine ⟨fun _ => a, fun _ => b, fun _ _ => ⟨hab, hs⟩, fun _ _ _ _ => Subset.rfl,
    fun t ht _ => ⟨fun hall => ?_, fun u hu hp => ?_⟩⟩
  · have h1 := hall a (left_mem_Icc.2 hab)
    have ht' : t = 143 := h1.1.1
    have h2 := h (by omega)
    refine ⟨?_, fun _ _ => trivial⟩
    rw [witness_len, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have ht' : t = 143 := hp.1.1
    have h2 := h (by omega)
    have h3 : |10 * (u : ℝ) - 5| < d₀ := hp.2
    rw [abs_lt, d₀] at h3
    have hau : (a : ℝ) ≤ u := hu.1
    have hub : (u : ℝ) ≤ b := hu.2
    -- the points of `[a, b]` at distance at most `5e-4` from `u` on one of the two sides
    have key : ∀ x y : Icc (0 : ℝ) 1, u ∈ Icc x y → Icc x y ⊆ Icc a b →
        10 * (y : ℝ) - 10 * (x : ℝ) = 5e-4 → ∃ a' b', u ∈ Icc a' b' ∧ Icc a' b' ⊆ Icc a b ∧
          4.5e-4 ≤ witness.len t a' b' ∧
          ∀ v ∈ Icc a' b', witness.near t v ∧ |witness.D t v| < 1e-3 ∧ witness.healthy t v := by
      intro x y hu' hs' hl
      refine ⟨x, y, hu', hs', ?_, fun v hv => ?_⟩
      · rw [witness_len, abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have h4 : (x : ℝ) ≤ v := hv.1
        have h5 : (v : ℝ) ≤ y := hv.2
        have h6 : (x : ℝ) ≤ u := hu'.1
        have h7 : (u : ℝ) ≤ y := hu'.2
        have h8 : |10 * (v : ℝ) - 5| < 1e-3 := by
          rw [abs_lt]; constructor <;> linarith
        exact ⟨⟨ht', by linarith⟩, h8, trivial⟩
    by_cases hside : 10 * (u : ℝ) + 5e-4 ≤ 10 * (b : ℝ)
    · have hb1 : (b : ℝ) ≤ 1 := b.2.2
      have hu0 : (0 : ℝ) ≤ u := u.2.1
      refine key u ⟨u + 5e-5, by constructor <;> linarith⟩ ⟨le_rfl, ?_⟩ (Icc_subset_Icc hu.1 ?_) ?_
      · change (u : ℝ) ≤ u + 5e-5; linarith
      · change (u : ℝ) + 5e-5 ≤ b; linarith
      · change 10 * ((u : ℝ) + 5e-5) - 10 * (u : ℝ) = 5e-4; ring
    · have ha0 : (0 : ℝ) ≤ a := a.2.1
      have hu1 : (u : ℝ) ≤ 1 := u.2.2
      refine key ⟨u - 5e-5, by constructor <;> linarith⟩ u ⟨?_, le_rfl⟩ (Icc_subset_Icc ?_ hu.2) ?_
      · change (u : ℝ) - 5e-5 ≤ u; linarith
      · change (a : ℝ) ≤ u - 5e-5; linarith
      · change 10 * (u : ℝ) - 10 * ((u : ℝ) - 5e-5) = 5e-4; ring

/-- The open arc between two points at distance `l` contains a closed arc of length `l - 1e-4`. -/
theorem witness_durable' (n : ℕ) {a b : Icc (0 : ℝ) 1} (hab : a ≠ b)
    (h : n < 143 → 2e-3 ≤ witness.len n a b) : witness.Durable n (uIoo a b) := by
  wlog hlt : a < b generalizing a b
  · have h1 := this hab.symm (by rwa [len, abs_sub_comm])
      (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
    rwa [uIoo_comm] at h1
  have hlt' : (a : ℝ) < b := hlt
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  -- the two ends are moved by `ε = min ((b - a) / 4) (5e-6)`
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ((b : ℝ) - a) / 4 ∧ ε ≤ 5e-6 :=
    ⟨min (((b : ℝ) - a) / 4) 5e-6, lt_min (by linarith) (by norm_num), min_le_left _ _,
      min_le_right _ _⟩
  refine witness_durable n _ ⟨a + ε, by constructor <;> linarith⟩
    ⟨b - ε, by constructor <;> linarith⟩ ?_ ?_ fun hn => ?_
  · change (a : ℝ) + ε ≤ b - ε; linarith
  · rw [uIoo_of_lt hlt]
    intro u hu
    have h3 : (a : ℝ) + ε ≤ u := hu.1
    have h4 : (u : ℝ) ≤ b - ε := hu.2
    exact ⟨show (a : ℝ) < u by linarith, show (u : ℝ) < b by linarith⟩
  · have h3 := h hn
    rw [witness_len, abs_sub_comm, abs_of_pos (by linarith)] at h3
    change 1.9e-3 ≤ 10 * ((b : ℝ) - ε) - 10 * ((a : ℝ) + ε)
    linarith

theorem witness_ne {n : ℕ} {a b : Icc (0 : ℝ) 1} {l : ℝ} (hl : 0 < l)
    (h : l ≤ witness.len n a b) : a ≠ b := by
  rintro rfl
  rw [witness_len, sub_self, abs_zero] at h
  linarith

theorem witness_facts : witness.Facts where
  near_closed t := by
    change IsClosed {u : Icc (0 : ℝ) 1 | t = 143 ∧ |10 * (u : ℝ) - 5| ≤ 2e-3}
    have h : Continuous fun u : Icc (0 : ℝ) 1 => |10 * (u : ℝ) - 5| := by fun_prop
    exact isClosed_const.inter (isClosed_le h continuous_const)
  D_continuousAt t u _ := by
    change ContinuousAt (fun u : Icc (0 : ℝ) 1 => 10 * (u : ℝ) - 5) u
    fun_prop
  geom t u v _ := by
    have h : witness.D t u - witness.D t v = 10 * (u : ℝ) - 10 * (v : ℝ) := by
      change (10 * (u : ℝ) - 5) - (10 * (v : ℝ) - 5) = _; ring
    rw [h, witness_len]
    constructor <;> linarith [abs_nonneg (10 * (u : ℝ) - 10 * (v : ℝ))]
  geom_dir t u _ hn hd h0 := by
    have h0' : 10 * (u : ℝ) - 5 ≠ 0 := h0
    have hd' : |10 * (u : ℝ) - 5| ≤ 1e-3 := hd
    change (∀ᶠ v : Icc (0 : ℝ) 1 in 𝓝 u, u < v → |10 * (v : ℝ) - 5| < |10 * (u : ℝ) - 5|) ∨
      ∀ᶠ v : Icc (0 : ℝ) 1 in 𝓝 u, v < u → |10 * (v : ℝ) - 5| < |10 * (u : ℝ) - 5|
    have hc : ContinuousAt (fun v : Icc (0 : ℝ) 1 => 10 * (v : ℝ) - 5) u := by fun_prop
    rcases lt_or_gt_of_ne h0' with h | h
    · left
      filter_upwards [hc.eventually_lt continuousAt_const h] with v hv huv
      have h1 : (u : ℝ) < v := huv
      have h2 : 10 * (v : ℝ) - 5 < 0 := hv
      rw [abs_of_neg h, abs_of_neg h2]; linarith
    · right
      filter_upwards [continuousAt_const.eventually_lt hc h] with v hv huv
      have h1 : (v : ℝ) < u := huv
      have h2 : 0 < 10 * (v : ℝ) - 5 := hv
      rw [abs_of_pos h, abs_of_pos h2]; linarith
  near_margin t u _ _ hn hd := by
    have hd' : |10 * (u : ℝ) - 5| < 2e-3 := lt_of_le_of_lt hd (by norm_num)
    have hc : ContinuousAt (fun v : Icc (0 : ℝ) 1 => |10 * (v : ℝ) - 5|) u := by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const hd'] with v hv
    exact ⟨hn.1, hv.le⟩
  finite_folds t := by
    refine (finite_singleton (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)).subset ?_
    intro c hc
    exact Subtype.ext (witness_zero hc.1).2
  H_bounds _ _ _ _ := by change (3.59e-8 : ℝ) ≤ 5e-8 ∧ (5e-8 : ℝ) ≤ 1.065e-7; norm_num
  no_early t u h := h.1.ge
  fold_stop t c _ h := h.1.1
  stop_healthy _ _ _ _ := trivial
  transit t u _ hp _ hs := absurd hp.1 hs
  no_early_stop μ s z c h _ _ _ _ hμ _ hs := by
    have h1 : μ = 143 := h.1
    have h2 : s = 143 := hs.1
    omega
  unhealthy _ _ _ _ _ h := absurd trivial h
  arrival_late μ s z c h _ _ _ _ hμ hn _ := by
    have h1 : μ = 143 := h.1
    have h2 : s = 143 := hn.1
    omega
  no_return s t c q h hn _ hst _ := by
    have h1 : s = 143 := h.1.1
    have h2 : t = 143 := hn.1
    omega
  short_image μ s u c _ _ h _ _ := by
    have : witness.len s c u = witness.len μ c u := rfl
    rw [this]; exact h.trans (by norm_num [δ])
  c5_dist _ _ _ _ _ _ := by change (1.19e-6 : ℝ) ≤ 1; norm_num
  c5_point _ _ _ _ _ _ h := absurd h.2.1 id
  c5_end _ _ _ _ _ _ _ h := absurd h.2.1 id
  c5_young μ c X t v u hL _ hμ _ _ _ hn _ _ _ _ := by
    have h1 := (witness_zero hL.1.1).1
    have h2 : t = 143 := hn.1
    omega
  cut_mem μ c X t h := by
    refine ⟨right_mem_uIcc, ?_⟩
    change 0.75 * witness.H μ c ≤ witness.len μ c X
    rw [h.2.2]
    change (0.75 : ℝ) * 5e-8 ≤ 5e-8
    norm_num
  c7_one μ c s t hc _ _ hμ hz := by
    have h1 := (witness_zero hc.1).1
    have h2 := (witness_zero hz).1
    omega
  c7_one' μ c X t s hF hμ _ _ hz := by
    have h1 := (witness_zero hF.hole.1.1).1
    have h2 := (witness_zero hz).1
    omega
  c7_two μ c X t c' hF hμ _ _ hc' _ _ _ _ _ := by
    have h1 := (witness_zero hF.hole.1.1).1
    have h2 := (witness_zero hc'.1).1
    omega
  c7_four μ c X t p hF hμ h _ _ := by
    have h1 := (witness_zero hF.hole.1.1).1
    rcases h.2 with h | ⟨s, -, hz, -⟩
    · exact absurd h id
    · have h2 := (witness_zero hz).1
      omega
  c7_six μ c X t z w y hF hW _ _ h := by
    have h1 := (witness_zero hF.hole.1.1).1
    have h2 : t = 143 := hW.passage.1.1
    rcases h with h | h | h <;> omega
  c7_ends _ _ _ _ _ _ _ h := by rcases h with h | h | h <;> exact absurd h id
  c7_end1 _ _ _ _ _ _ h := absurd h id
  c7_end2 _ _ _ _ _ _ h := absurd h id
  c7_end3 _ _ _ _ _ _ h := absurd h id
  durable_healthy n a b h hl := by
    have hab := witness_ne (by norm_num) hl
    refine witness_durable' n hab fun hn => ?_
    obtain ⟨u, hu⟩ : (uIoo a b).Nonempty := by
      rcases lt_or_gt_of_ne hab with h1 | h1
      · rw [uIoo_of_lt h1]; exact nonempty_Ioo.2 h1
      · rw [uIoo_of_gt h1]; exact nonempty_Ioo.2 h1
    have h2 : n = 143 := (h u hu).2.1.1
    omega
  durable_long n a b _ hl _ :=
    witness_durable' n (witness_ne (by norm_num) hl) fun _ => le_trans (by norm_num) hl
  durable_start a b hl := witness_durable' 142 (witness_ne (by norm_num) hl) fun _ => hl

/-- The hypotheses are compatible with the existence of a fold. -/
theorem facts_consistent : ∃ M : ArcModel (Icc (0 : ℝ) 1), M.Facts ∧ ∃ t c, M.Fold t c := by
  refine ⟨witness, witness_facts, 143, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨⟨rfl, ?_⟩, ?_⟩, ?_⟩
  · change |10 * (1 / 2 : ℝ) - 5| ≤ 2e-3; norm_num
  · change 10 * (1 / 2 : ℝ) - 5 = 0; norm_num
  · intro s hs h
    have := (witness_zero h).1
    omega

end ArcModel

end HenonNewhouse.Arcs
