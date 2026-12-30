import HenonNewhouse.Arcs.Facts

/-!
# Lengths, arcs of healthy points, and walks

Elementary consequences of the local geometry of Section 3.5: positions on an ordered arc, the first
bad point of an arc, the behaviour of `D` along an arc of healthy points, and the walk of
Definition 5.2.
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

section Order

variable {P : Type*} [LinearOrder P]

theorem mem_uIoo_iff {a b x : P} : x ∈ uIoo a b ↔ (a < x ∧ x < b) ∨ (b < x ∧ x < a) := by
  rcases le_total a b with h | h
  · rw [uIoo_of_le h, mem_Ioo]; grind
  · rw [uIoo_of_ge h, mem_Ioo]; grind

/-- Decide statements on the relative position of points of a linear order. -/
macro "btw" : tactic =>
  `(tactic| grind -ring -linarith -lia [Set.mem_uIcc, HenonNewhouse.Arcs.mem_uIoo_iff])

/-- `btw using h₁ … hₙ` uses only the hypotheses `h₁, …, hₙ`. -/
macro "btw" "using" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| (clear * - $hs*; btw))

theorem mem_uIcc_of_uIoo {a b x : P} (h : x ∈ uIoo a b) : x ∈ uIcc a b ∧ x ≠ a ∧ x ≠ b := by btw

end Order

section Topology

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P]

/-- A property that holds near `i` holds on the whole arc from `i` to every point close to `i`. -/
theorem eventually_arc {i : P} {p : P → Prop} (h : ∀ᶠ v in 𝓝 i, p v) :
    ∀ᶠ w in 𝓝 i, ∀ u ∈ uIcc i w, p u := by
  obtain ⟨b, c, hi, hbc, hs⟩ := exists_Icc_mem_subset_of_mem_nhds h
  filter_upwards [hbc] with w hw u hu
  apply hs
  simp only [mem_Icc] at *
  btw

/-- There are points of the arc between `z` and `i` as close to `i` as we want. -/
theorem frequently_arc {z i : P} (h : z ≠ i) : ∃ᶠ u in 𝓝 i, u ∈ uIcc z i ∧ u ≠ i := by
  have key : i ∈ closure (uIoo z i) := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [uIoo_of_lt h, closure_Ioo h.ne]; exact right_mem_Icc.2 h.le
    · rw [uIoo_of_gt h, closure_Ioo h.ne]; exact left_mem_Icc.2 h.le
  refine (mem_closure_iff_frequently.1 key).mono fun u hu => ?_
  btw

omit [DenselyOrdered P] [OrderTopology P] in
theorem frequently_self {i : P} {p : P → Prop} (h : p i) : ∃ᶠ u in 𝓝 i, p u :=
  frequently_iff.2 fun hN => ⟨i, mem_of_mem_nhds hN, h⟩

private theorem first_bad_right (p : P → Prop) {z e : P} (hze : z ≤ e) :
    (∀ u ∈ Icc z e, p u) ∨ ∃ i ∈ Icc z e, (∀ u, z ≤ u → u < i → p u) ∧
      ∀ N ∈ 𝓝 i, ∃ w ∈ N, i ≤ w ∧ w ≤ e ∧ ¬ p w := by
  by_cases h : ∀ u ∈ Icc z e, p u
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨u₀, hu₀, hb₀⟩ := h
  set B : Set P := {u | u ∈ Icc z e ∧ ¬ p u}
  have hne : B.Nonempty := ⟨u₀, hu₀, hb₀⟩
  have hlb : z ≤ sInf B := le_sInf fun u hu => hu.1.1
  have hle : sInf B ≤ u₀ := sInf_le ⟨hu₀, hb₀⟩
  refine ⟨sInf B, ⟨hlb, hle.trans hu₀.2⟩, fun u hzu hui => ?_, fun N hN => ?_⟩
  · by_contra hpu
    exact absurd (sInf_le (show u ∈ B from ⟨⟨hzu, hui.le.trans (hle.trans hu₀.2)⟩, hpu⟩))
      (not_le.2 hui)
  · obtain ⟨w, hwN, hwB⟩ :=
      (mem_closure_iff_nhds.1 (csInf_mem_closure hne (OrderBot.bddBelow B))) N hN
    exact ⟨w, hwN, sInf_le hwB, hwB.1.2, hwB.2⟩

/-- **First bad point.** Follow the arc from `z` to `e`. Either all its points have the property
`p`, or there is a point `i` such that all points before `i` have the property, while there are
points without the property at `i` or beyond `i` as close to `i` as we want. -/
theorem first_bad (p : P → Prop) (z e : P) :
    (∀ u ∈ uIcc z e, p u) ∨ ∃ i ∈ uIcc z e, (∀ u ∈ uIcc z i, u ≠ i → p u) ∧
      ∃ᶠ w in 𝓝 i, w ∈ uIcc i e ∧ ¬ p w := by
  rcases le_total z e with h | h
  · rcases first_bad_right p h with h1 | ⟨i, hi, h1, h2⟩
    · left; rwa [uIcc_of_le h]
    · refine Or.inr ⟨i, by rwa [uIcc_of_le h], fun u hu hui => ?_, ?_⟩
      · rw [uIcc_of_le hi.1] at hu
        exact h1 u hu.1 (lt_of_le_of_ne hu.2 hui)
      · rw [frequently_iff]
        intro N hN
        obtain ⟨w, hw, h3, h4, h5⟩ := h2 N hN
        exact ⟨w, hw, by rw [uIcc_of_le hi.2]; exact ⟨h3, h4⟩, h5⟩
  · rcases first_bad_right (P := Pᵒᵈ) (fun u => p (OrderDual.ofDual u))
      (z := OrderDual.toDual z) (e := OrderDual.toDual e) h with h1 | ⟨i, hi, h1, h2⟩
    · left
      intro u hu
      rw [uIcc_of_ge h] at hu
      exact h1 (OrderDual.toDual u) ⟨hu.2, hu.1⟩
    · have hi1 : OrderDual.ofDual i ≤ z := hi.1
      have hi2 : e ≤ OrderDual.ofDual i := hi.2
      refine Or.inr ⟨OrderDual.ofDual i, by rw [uIcc_of_ge h]; exact ⟨hi2, hi1⟩,
        fun u hu hui => ?_, ?_⟩
      · rw [uIcc_of_ge hi1] at hu
        exact h1 (OrderDual.toDual u) hu.2
          (lt_of_le_of_ne hu.1 (Ne.symm hui) : OrderDual.ofDual i < u)
      · rw [frequently_iff]
        intro N hN
        obtain ⟨w, hw, h3, h4, h5⟩ := h2 N hN
        exact ⟨OrderDual.ofDual w, hw, by rw [uIcc_of_ge hi2]; exact ⟨h4, h3⟩, h5⟩

end Topology

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

/-! ### Lengths -/

theorem len_comm (t : ℕ) (u v : P) : M.len t u v = M.len t v u := abs_sub_comm _ _

@[simp] theorem len_self (t : ℕ) (u : P) : M.len t u u = 0 := by simp [len]

theorem len_nonneg (t : ℕ) (u v : P) : 0 ≤ M.len t u v := abs_nonneg _

theorem len_add {t : ℕ} {a b c : P} (h : b ∈ uIcc a c) :
    M.len t a c = M.len t a b + M.len t b c := by
  have hm := (M.pos_strictMono t).monotone
  unfold len
  rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hm h1; have := hm h2
    rw [abs_of_nonpos, abs_of_nonpos, abs_of_nonpos] <;> linarith
  · have := hm h1; have := hm h2
    rw [abs_of_nonneg, abs_of_nonneg, abs_of_nonneg] <;> linarith

theorem len_mono {t : ℕ} {a b c d : P} (ha : a ∈ uIcc c d) (hb : b ∈ uIcc c d) :
    M.len t a b ≤ M.len t c d := by
  have h0 := M.len_nonneg t
  by_cases h : a ∈ uIcc c b
  · rw [len_add hb, len_add h]; linarith [h0 c a, h0 b d]
  · have h' : b ∈ uIcc c a := by btw
    rw [len_add ha, len_add h', M.len_comm t a b]; linarith [h0 c b, h0 a d]

theorem len_pos {t : ℕ} {a b : P} (h : a ≠ b) : 0 < M.len t a b := by
  unfold len
  exact abs_pos.2 (sub_ne_zero.2 fun h' => h ((M.pos_strictMono t).injective h'))

theorem eq_of_len_le_zero {t : ℕ} {a b : P} (h : M.len t a b ≤ 0) : a = b := by
  by_contra h'
  exact absurd (len_pos h') (not_lt.2 h)

theorem continuous_len (t : ℕ) (u : P) : Continuous fun v => M.len t u v :=
  (continuous_const.sub (M.pos_cont t)).abs

/-- A point at a given distance. -/
theorem exists_len {t : ℕ} {c q : P} {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ M.len t c q) :
    ∃ X ∈ uIcc c q, M.len t c X = h := by
  have := intermediate_value_uIcc (a := c) (b := q) (M.continuous_len t c).continuousOn
  have h2 : h ∈ uIcc (M.len t c c) (M.len t c q) := by
    rw [M.len_self, uIcc_of_le (h0.trans h1)]; exact ⟨h0, h1⟩
  exact this h2

theorem mem_of_len_le {t : ℕ} {c q X u : P} (hX : X ∈ uIcc c q) (hu : u ∈ uIcc c q)
    (h : M.len t c u ≤ M.len t c X) : u ∈ uIcc c X := by
  by_contra h'
  have h1 : X ∈ uIcc c u := by btw
  have h2 : X ≠ u := by rintro rfl; exact h' right_mem_uIcc
  have := len_pos (M := M) (t := t) h2
  rw [len_add h1] at h
  linarith

/-- Every point close to `i` is at a small distance from `i` at all times `≤ n`. -/
theorem eventually_len_lt (n : ℕ) (i : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 i, ∀ s ≤ n, M.len s i w < ε := by
  have h : ∀ s ∈ Finset.range (n + 1), ∀ᶠ w in 𝓝 i, M.len s i w < ε := fun s _ => by
    have := (M.continuous_len s i).continuousAt (x := i)
    exact this.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [(Finset.eventually_all _).2 h] with w hw s hs
  exact hw s (Finset.mem_range.2 (Nat.lt_succ_of_le hs))

/-! ### Limits along an arc -/

variable (F : M.Facts)

include F in
theorem near_limit {t : ℕ} {z i : P} (hz : M.near t z)
    (h : ∀ u ∈ uIcc z i, u ≠ i → M.near t u) : M.near t i := by
  by_cases hzi : z = i
  · rwa [← hzi]
  by_contra hi
  have h1 : ∀ᶠ u in 𝓝 i, ¬ M.near t u := (F.near_closed t).isOpen_compl.mem_nhds hi
  obtain ⟨u, hu, hu'⟩ := ((frequently_arc hzi).and_eventually h1).exists
  exact hu' (h u hu.1 hu.2)

include F in
theorem abs_limit {t : ℕ} {z i : P} {B : ℝ} (hi : M.near t i) (hz : |M.D t z| ≤ B)
    (h : ∀ u ∈ uIcc z i, u ≠ i → |M.D t u| ≤ B) : |M.D t i| ≤ B := by
  by_cases hzi : z = i
  · rwa [← hzi]
  by_contra hB
  have h1 : ∀ᶠ u in 𝓝 i, B < |M.D t u| :=
    continuousAt_const.eventually_lt (F.D_continuousAt t i hi).abs (not_le.1 hB)
  obtain ⟨u, hu, hu'⟩ := ((frequently_arc hzi).and_eventually h1).exists
  exact absurd (h u hu.1 hu.2) (not_le.2 hu')

theorem len_limit {t : ℕ} {z i : P} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u ∈ uIcc z i, u ≠ i → M.len t z u ≤ B) : M.len t z i ≤ B := by
  by_cases hzi : z = i
  · rw [← hzi, len_self]; exact hB
  by_contra h'
  have h1 : ∀ᶠ u in 𝓝 i, B < M.len t z u :=
    continuousAt_const.eventually_lt (M.continuous_len t z).continuousAt (not_le.1 h')
  obtain ⟨u, hu, hu'⟩ := ((frequently_arc hzi).and_eventually h1).exists
  exact absurd (h u hu.1 hu.2) (not_le.2 hu')

include F in
theorem eventually_abs_lt {t : ℕ} {i : P} {B : ℝ} (hi : M.near t i) (h : |M.D t i| < B) :
    ∀ᶠ u in 𝓝 i, |M.D t u| < B :=
  (F.D_continuousAt t i hi).abs.eventually_lt continuousAt_const h

/-! ### Arcs of healthy points -/

include F in
/-- An arc of regular healthy points that starts at a point close to a fold remains close to it, as
long as its length allows it. It is enough to know that the points are regular and healthy where
they are close to the fold. -/
theorem arc_near {t : ℕ} {z v : P} (hz : M.near t z)
    (hh : ∀ u ∈ uIcc z v, u ≠ v → M.near t u → |M.D t u| < 1e-3 → M.Regular t u ∧ M.healthy t u)
    (hl : |M.D t z| + 1.1 * M.len t z v < 1e-3) :
    ∀ u ∈ uIcc z v, M.near t u ∧ |M.D t u| ≤ |M.D t z| + 1.1 * M.len t z u := by
  rcases first_bad (fun u => M.near t u ∧ |M.D t u| ≤ |M.D t z| + 1.1 * M.len t z u) z v with
    h | ⟨i, hi, h1, h2⟩
  · exact h
  exfalso
  have hlen : ∀ u ∈ uIcc z i, M.len t z u ≤ M.len t z i := fun u hu => len_mono left_mem_uIcc hu
  have hni : M.near t i := near_limit F hz fun u hu hui => (h1 u hu hui).1
  have hDi : |M.D t i| ≤ |M.D t z| + 1.1 * M.len t z i :=
    abs_limit F hni (by linarith [M.len_nonneg t z i])
      fun u hu hui => (h1 u hu hui).2.trans (by linarith [hlen u hu])
  have hiv : M.len t z i ≤ M.len t z v := len_mono left_mem_uIcc hi
  by_cases hv : i = v
  · subst hv
    obtain ⟨w, hw, hw'⟩ := h2.exists
    rw [uIcc_self, mem_singleton_iff] at hw
    subst hw
    exact hw' ⟨hni, hDi⟩
  obtain ⟨hri, hhi⟩ := hh i hi hv hni (by linarith)
  have e1 := F.near_margin t i hri hhi hni (by linarith)
  have e2 := eventually_abs_lt F (B := 1e-3) hni (by linarith)
  have e3 : ∀ᶠ u in 𝓝 i, u ≠ v := isOpen_ne.mem_nhds hv
  obtain ⟨w, ⟨hw, hw'⟩, hN⟩ := (h2.and_eventually (eventually_arc (e1.and (e2.and e3)))).exists
  apply hw'
  refine ⟨(hN w right_mem_uIcc).1, ?_⟩
  have hg := (F.geom t z w fun u hu => ?_).1
  · have := abs_sub_abs_le_abs_sub (M.D t w) (M.D t z)
    rw [abs_sub_comm] at this
    linarith
  · by_cases hu' : u ∈ uIcc z i ∧ u ≠ i
    · obtain ⟨h3, h4⟩ := h1 u hu'.1 hu'.2
      have h5 : |M.D t u| < 1e-3 := by linarith [hlen u hu'.1]
      exact ⟨(hh u (by btw) (by btw) h3 h5).2, h3, h5.le⟩
    · have hu2 : u ∈ uIcc i w := by btw
      obtain ⟨h3, h4, h5⟩ := hN u hu2
      exact ⟨(hh u (by btw) h5 h3 h4).2, h3, h4.le⟩

/-- An arc of healthy points near a fold with `|D| ≤ 1e-3`. -/
def Fine (M : ArcModel P) (t : ℕ) (a b : P) : Prop :=
  ∀ u ∈ uIcc a b, M.healthy t u ∧ M.near t u ∧ |M.D t u| ≤ 1e-3

theorem Fine.mono {t : ℕ} {a b a' b' : P} (h : M.Fine t a b) (ha : a' ∈ uIcc a b)
    (hb : b' ∈ uIcc a b) : M.Fine t a' b' := fun u hu => h u (by btw)

include F in
/-- `D` is injective on a fine arc. -/
theorem Fine.eq_of_D_eq {t : ℕ} {a b : P} (h : M.Fine t a b) (hD : M.D t a = M.D t b) : a = b := by
  have := (F.geom t a b h).2
  rw [hD, sub_self, abs_zero, mul_zero] at this
  exact eq_of_len_le_zero this

include F in
theorem Fine.continuousOn {t : ℕ} {a b : P} (h : M.Fine t a b) : ContinuousOn (M.D t) (uIcc a b) :=
  fun u hu => (F.D_continuousAt t u (h u hu).2.1).continuousWithinAt

include F in
/-- If `D` does not vanish on a fine arc, it has a constant sign. -/
theorem Fine.sign {t : ℕ} {a b : P} (h : M.Fine t a b) (h0 : ∀ u ∈ uIcc a b, M.D t u ≠ 0) :
    0 < M.D t a * M.D t b := by
  by_contra hneg
  have h1 : (0 : ℝ) ∈ uIcc (M.D t a) (M.D t b) := by
    rw [mem_uIcc]
    rcases mul_nonpos_iff.1 (not_lt.1 hneg) with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.1, h.2⟩
  obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc (h.continuousOn F) h1
  exact h0 u hu hu'

include F in
theorem Fine.abs_injOn {t : ℕ} {a b : P} (h : M.Fine t a b) (h0 : ∀ u ∈ uIcc a b, M.D t u ≠ 0) :
    InjOn (fun u => |M.D t u|) (uIcc a b) := by
  intro u hu v hv huv
  have huv' : |M.D t u| = |M.D t v| := huv
  have hs := (h.mono hu hv).sign F fun w hw => h0 w (by btw)
  refine (h.mono hu hv).eq_of_D_eq F ?_
  rcases abs_eq_abs.1 huv' with h1 | h1
  · exact h1
  · rw [h1] at hs; nlinarith [sq_nonneg (M.D t v)]

include F in
/-- If `|D|` decreases somewhere from `z` on, on a fine arc without zero, it decreases all along. -/
theorem Fine.decreasing {t : ℕ} {z i v₀ : P} (h : M.Fine t z i) (h0 : ∀ u ∈ uIcc z i, M.D t u ≠ 0)
    (hv₀ : v₀ ∈ uIcc z i) (hlt : |M.D t v₀| < |M.D t z|) :
    ∀ u ∈ uIcc z i, ∀ v ∈ uIcc u i, u ≠ v → |M.D t v| < |M.D t u| := by
  have hc : ContinuousOn (fun u => |M.D t u|) (uIcc z i) := (h.continuousOn F).abs
  have hinj := h.abs_injOn F h0
  have hne : v₀ ≠ z := by rintro rfl; exact lt_irrefl _ hlt
  intro u hu v hv huv
  rcases le_total z i with hzi | hzi
  · rw [uIcc_of_le hzi] at *
    rcases hc.strictMonoOn_of_injOn_Icc' hzi hinj with hm | hm
    · have hlt' : z < v₀ := lt_of_le_of_ne hv₀.1 hne.symm
      exact absurd (hm (left_mem_Icc.2 hzi) hv₀ hlt') (not_lt.2 hlt.le)
    · rw [uIcc_of_le hu.2] at hv
      exact hm hu ⟨hu.1.trans hv.1, hv.2⟩ (lt_of_le_of_ne hv.1 huv)
  · rw [uIcc_of_ge hzi] at *
    rcases hc.strictMonoOn_of_injOn_Icc' hzi hinj with hm | hm
    · rw [uIcc_of_ge hu.1] at hv
      exact hm ⟨hv.1, hv.2.trans hu.2⟩ hu (lt_of_le_of_ne hv.2 huv.symm)
    · have hlt' : v₀ < z := lt_of_le_of_ne hv₀.2 hne
      exact absurd (hm hv₀ (right_mem_Icc.2 hzi) hlt') (not_lt.2 hlt.le)

include F in
/-- On a fine arc without zero on which `|D|` is at most its value at `z`, the length is at most
`1.146 |D(z)|`. -/
theorem Fine.len_le {t : ℕ} {z u : P} (h : M.Fine t z u) (h0 : ∀ v ∈ uIcc z u, M.D t v ≠ 0)
    (hle : |M.D t u| ≤ |M.D t z|) : M.len t z u ≤ 1.146 * |M.D t z| := by
  have h1 := (F.geom t z u h).2
  have hs := h.sign F h0
  have h2 : |M.D t z - M.D t u| ≤ |M.D t z| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [abs_of_pos h3, abs_of_pos h4] at hle
      rw [abs_of_pos h3, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg h3, abs_of_neg h4] at hle
      rw [abs_of_neg h3, abs_of_nonpos (by linarith)]; linarith
  linarith

/-! ### The walk -/

/-- The points that the walk from `z` passes: regular, healthy, near the fold, with `|D|` at most
its value at `z`, and not zeros of `D`. -/
def WalkPoint (M : ArcModel P) (t : ℕ) (z u : P) : Prop :=
  M.Regular t u ∧ M.healthy t u ∧ M.near t u ∧ |M.D t u| ≤ |M.D t z| ∧ M.D t u ≠ 0

/-- The result of the walk from `z` in the direction of the end `e` of `S⁺`: (1) it ends at a zero
`c` of `D` that is regular and healthy; or (2) it reaches the end `e`; or (3) it is stopped at
`i`: there are points that are not regular or not healthy at `i`, or beyond `i` as close to `i` as
we want. -/
def WalkResult (M : ArcModel P) (t : ℕ) (z e : P) : Prop :=
  (∃ c ∈ uIcc z e, M.D t c = 0 ∧ M.Regular t c ∧ M.healthy t c ∧ M.near t c ∧
      ∀ u ∈ uIcc z c, u ≠ c → M.WalkPoint t z u) ∨
    ((∀ u ∈ uIcc z e, M.WalkPoint t z u) ∧ M.len t z e ≤ 1.146 * |M.D t z|) ∨
    ∃ i ∈ uIcc z e, (∀ u ∈ uIcc z i, u ≠ i → M.WalkPoint t z u) ∧ M.near t i ∧
      |M.D t i| ≤ |M.D t z| ∧ M.len t z i ≤ 1.146 * |M.D t z| ∧
      ∃ᶠ w in 𝓝 i, w ∈ uIcc i e ∧ ¬ (M.Regular t w ∧ M.healthy t w) ∧
        ∀ u ∈ uIcc i w, M.near t u ∧ |M.D t u| ≤ |M.D t z| ∧ (u ≠ w → M.D t u ≠ 0)

include F in
/-- **The walk** of Definition 5.2. From a healthy point `z` at a passage we follow the leaf in
the direction in which `|D|` decreases. -/
theorem walk {t : ℕ} {z : P} (hz : M.healthy t z) (hp : M.Passage t z) (h0 : M.D t z ≠ 0) :
    ∃ e, (e = ⊥ ∨ e = ⊤) ∧ (∀ᶠ v in 𝓝 z, v ∈ uIcc z e → v ≠ z → |M.D t v| < |M.D t z|) ∧
      M.WalkResult t z e := by
  obtain ⟨hn, hd⟩ := hp
  have hd1 : |M.D t z| < 1e-3 := hd.trans (by norm_num [d₀])
  obtain ⟨e, he, hdir⟩ : ∃ e, (e = ⊥ ∨ e = ⊤) ∧
      ∀ᶠ v in 𝓝 z, v ∈ uIcc z e → v ≠ z → |M.D t v| < |M.D t z| := by
    rcases F.geom_dir t z hz hn hd1.le h0 with h | h
    · refine ⟨⊤, Or.inr rfl, h.mono fun v hv hv1 hv2 => hv ?_⟩
      rw [uIcc_of_le le_top] at hv1
      exact lt_of_le_of_ne hv1.1 hv2.symm
    · refine ⟨⊥, Or.inl rfl, h.mono fun v hv hv1 hv2 => hv ?_⟩
      rw [uIcc_of_ge bot_le] at hv1
      exact lt_of_le_of_ne hv1.2 hv2
  refine ⟨e, he, hdir, ?_⟩
  have hlen : ∀ u, (∀ v ∈ uIcc z u, M.WalkPoint t z v) → M.len t z u ≤ 1.146 * |M.D t z| :=
    fun u hu => Fine.len_le F (fun v hv => ⟨(hu v hv).2.1, (hu v hv).2.2.1,
      (hu v hv).2.2.2.1.trans hd1.le⟩) (fun v hv => (hu v hv).2.2.2.2)
      (hu u right_mem_uIcc).2.2.2.1
  rcases first_bad (M.WalkPoint t z) z e with h | ⟨i, hi, h1, h2⟩
  · exact Or.inr (Or.inl ⟨h, hlen e h⟩)
  have hni : M.near t i := near_limit F hn fun u hu hui => (h1 u hu hui).2.2.1
  have hDi : |M.D t i| ≤ |M.D t z| :=
    abs_limit F hni le_rfl fun u hu hui => (h1 u hu hui).2.2.2.1
  have hli : M.len t z i ≤ 1.146 * |M.D t z| :=
    len_limit (by positivity) fun u hu hui => hlen u fun v hv => h1 v (by btw) (by btw)
  by_cases hc : M.Regular t i ∧ M.healthy t i
  · by_cases hzero : M.D t i = 0
    · exact Or.inl ⟨i, hi, hzero, hc.1, hc.2, hni, h1⟩
    refine Or.inr (Or.inr ⟨i, hi, h1, hni, hDi, hli, ?_⟩)
    -- `|D|` decreases at `i` in the direction of `e`
    have hall : ∀ u ∈ uIcc z i, M.WalkPoint t z u := fun u hu => by
      by_cases hui : u = i
      · subst hui; exact ⟨hc.1, hc.2, hni, hDi, hzero⟩
      · exact h1 u hu hui
    have hfine : M.Fine t z i := fun u hu =>
      ⟨(hall u hu).2.1, (hall u hu).2.2.1, (hall u hu).2.2.2.1.trans hd1.le⟩
    have hdiri : ∀ᶠ v in 𝓝 i, v ∈ uIcc i e → v ≠ i → |M.D t v| < |M.D t i| := by
      by_cases hzi : z = i
      · subst hzi; exact hdir
      -- a point of the arc close to `z`, where `|D|` is smaller
      obtain ⟨v₀, hv₀, hv₀'⟩ :=
        ((frequently_arc (Ne.symm hzi)).and_eventually hdir).exists
      have hdec := hfine.decreasing F (fun u hu => (hall u hu).2.2.2.2) (v₀ := v₀) (by btw)
        (hv₀' (by btw) hv₀.2)
      rcases F.geom_dir t i hc.2 hni (hDi.trans hd1.le) hzero with h | h
      · rcases lt_or_gt_of_ne hzi with hlt | hlt
        · refine h.mono fun v hv hv1 hv2 => hv ?_
          btw
        · exfalso
          obtain ⟨v, hv, hv'⟩ := ((frequently_arc hzi).and_eventually h).exists
          have h3 := hdec v hv.1 i (by btw) hv.2
          exact absurd (hv' (by btw)) (not_lt.2 h3.le)
      · rcases lt_or_gt_of_ne hzi with hlt | hlt
        · exfalso
          obtain ⟨v, hv, hv'⟩ := ((frequently_arc hzi).and_eventually h).exists
          have h3 := hdec v hv.1 i (by btw) hv.2
          exact absurd (hv' (by btw)) (not_lt.2 h3.le)
        · refine h.mono fun v hv hv1 hv2 => hv ?_
          btw
    have e1 := F.near_margin t i hc.1 hc.2 hni (hDi.trans hd1.le)
    have e2 : ∀ᶠ v in 𝓝 i, M.D t v ≠ 0 :=
      (F.D_continuousAt t i hni).eventually_ne hzero
    refine (h2.and_eventually (eventually_arc (e1.and (e2.and hdiri)))).mono ?_
    rintro w ⟨⟨hw, hw'⟩, hN⟩
    have hN' : ∀ u ∈ uIcc i w, M.near t u ∧ |M.D t u| ≤ |M.D t z| ∧ M.D t u ≠ 0 := fun u hu => by
      obtain ⟨h3, h4, h5⟩ := hN u hu
      refine ⟨h3, ?_, h4⟩
      by_cases hui : u = i
      · rwa [hui]
      · exact ((h5 (by btw) hui).le).trans hDi
    refine ⟨hw, fun hcw => hw' ?_,
      fun u hu => ⟨(hN' u hu).1, (hN' u hu).2.1, fun _ => (hN' u hu).2.2⟩⟩
    obtain ⟨h3, h4, h5⟩ := hN' w right_mem_uIcc
    exact ⟨hcw.1, hcw.2, h3, h4, h5⟩
  · refine Or.inr (Or.inr ⟨i, hi, h1, hni, hDi, hli, ?_⟩)
    refine frequently_iff.2 fun {N} hN => ⟨i, mem_of_mem_nhds hN, left_mem_uIcc, hc, fun u hu => ?_⟩
    rw [uIcc_self, mem_singleton_iff] at hu
    subst hu
    exact ⟨hni, hDi, fun h => absurd rfl h⟩

end ArcModel

end HenonNewhouse.Arcs
