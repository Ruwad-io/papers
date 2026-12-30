import HenonNewhouse.Arcs.Healthy

/-!
# Walks that meet a line

Statements of Lemmas 5.15 (`le:main`) and 5.16 (`le:line`), and the parts of their proof that
identify the line of a point: the choice of the point where a walk stops, (C7)(6) for a walk that
arrives in the half-hole of an older line, and the walk that meets a point that is not healthy
(Lemma 5.19, `le:walkbad`).
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

/-! ### Statements -/

/-- Case (iii) of Lemma 5.15 (`le:main`): `c` is in the end zone of a true line `(μ, c', X)`, `μ <
m`, that is active until `m` on the side of `q`; its half-hole is regular, healthy and not recent
at time `μ`; and `q` is beyond the point `X` of the line. (`Follow` contains moreover that no fold
has appeared in the half-hole.) -/
def EndZone (M : ArcModel P) (m : ℕ) (c q : P) : Prop :=
  ∃ μ c' X, μ < m ∧ M.Follow μ c' X m ∧ X ∈ uIcc c' q ∧ c ∈ uIcc c' X ∧ M.len μ c' c < r

/-- The statement of **Lemma 5.15 (`le:main`)** at time `m`. -/
def MainLemma (M : ArcModel P) (m : ℕ) : Prop :=
  ∀ q c, M.Central q → M.Free m q → M.NoFoldBefore m (uIoo c q) →
    M.Regular m c ∨ (∃ n₀ < m, M.Durable n₀ (uIoo c q)) ∨ M.EndZone m c q

/-- The statement of **Lemma 5.16 (`le:line`)** at time `m`. The virtual fold of an extended line
is at distance at least `1.19e-6`, which is larger than every `H`. -/
def LineLemma (M : ArcModel P) (m : ℕ) : Prop :=
  ∀ q, M.Central q → M.Free m q → M.Passage m q →
    (∃ c, M.TrueLine m q c ∧ M.H m c ≤ M.len m q c) ∨
      ∃ μ c X, M.ExtLine m q μ c X ∧ 1.19e-6 ≤ M.vdist μ c X m q

/-! ### Durable arcs -/

theorem Durable.mono {n n' : ℕ} {Γ Γ' : Set P} (h : M.Durable n Γ) (hn : n ≤ n') (hΓ : Γ ⊆ Γ') :
    M.Durable n' Γ' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨a, b, fun t ht => ⟨(h1 t (hn.trans_lt ht)).1, (h1 t (hn.trans_lt ht)).2.trans hΓ⟩,
    fun s t hs hst => h2 s t (hn.trans_lt hs) hst, fun t ht => h3 t (hn.trans_lt ht)⟩

/-- An arc without fold until `t - 1` that is shorter than `4.5e-4` at time `t` and contained in
`{|D| < 1e-3}` is not durable from an earlier time on. -/
theorem Durable.not_short {n t : ℕ} {Γ : Set P} (h : M.Durable n Γ) (hn : n < t)
    (hnf : M.NoFoldBefore t Γ) (hD : ∀ u ∈ Γ, M.near t u ∧ |M.D t u| < 1e-3)
    (hl : ∀ u ∈ Γ, ∀ v ∈ Γ, M.len t u v < 4.5e-4) : False := by
  obtain ⟨a, b, h1, -, h3⟩ := h
  obtain ⟨hab, hs⟩ := h1 t hn
  have := ((h3 t hn (hnf.mono le_rfl hs)).1 fun u hu => hD u (hs hu)).1
  exact absurd (hl _ (hs (left_mem_Icc.2 hab)) _ (hs (right_mem_Icc.2 hab))) (not_lt.2 this)

/-! ### The point where a walk stops -/

theorem exists_fold_of_zero {t : ℕ} {u : P} (h : M.Zero t u) : ∃ s ≤ t, M.Fold s u := by
  classical
  have hex : ∃ s, M.Zero s u := ⟨t, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩

variable (F : M.Facts)

include F in
/-- "There are finitely many folds before a given time." So near `i` there is none, except perhaps
`i`. -/
theorem eventually_noFold (t : ℕ) (i : P) :
    ∀ᶠ v in 𝓝 i, v ≠ i → ∀ s < t, ¬ M.Fold s v := by
  have hfin : (⋃ s ∈ Finset.range t, {c | M.Fold s c} \ {i}).Finite :=
    (Finset.range t).finite_toSet.biUnion fun s _ => (F.finite_folds s).subset sdiff_subset
  have hi : i ∉ ⋃ s ∈ Finset.range t, {c | M.Fold s c} \ {i} := by simp
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds hi] with v hv hvi s hs hf
  exact hv (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hs)) ⟨hf, hvi⟩)

include F in
/-- **The point `c₁` where a walk stops.** The walk from `z` stops at `i`, and there are points that
are not regular or not healthy at `i`, or beyond `i` as close to `i` as we want. "There may be no
first point that is not regular, or not healthy, but only a limit of such points. Then we take for
`c₁` one of these points, so close to the limit that there is no fold in between." The point is not
regular, or it is not healthy and the whole arc is regular. Moreover, if this point is at distance
less than `r` or `δ` from an earlier fold, so is `i`, up to equality. -/
theorem exists_stop_point {t : ℕ} {z i e : P} {Q : P → Prop} (q : P) {ε : ℝ} (hε : 0 < ε)
    (hi : i ∈ uIcc z e) (hreg : ∀ u ∈ uIcc z i, u ≠ i → M.Regular t u)
    (hw : ∃ᶠ w in 𝓝 i, w ∈ uIcc i e ∧ ¬ (M.Regular t w ∧ M.healthy t w) ∧ ∀ u ∈ uIcc i w, Q u) :
    ∃ w ∈ uIcc i e, (∀ u ∈ uIcc i w, Q u) ∧ (∀ s ≤ t, M.len s i w < ε) ∧
      (∀ s < t, ∀ c, M.Fold s c → (M.len s c w < r → M.len s c i ≤ r) ∧
        (M.len s c w < δ → M.len s c i ≤ δ)) ∧
      M.NoFoldBefore t (uIoo z w) ∧ (q ∈ uIcc i w → q = i) ∧
      (¬ M.Regular t w ∨ (¬ M.healthy t w ∧ ∀ u ∈ uIcc z w, M.Regular t u)) := by
  have hQi : Q i := by
    obtain ⟨w, -, -, h⟩ := hw.exists
    exact h i left_mem_uIcc
  by_cases hiR : M.Regular t i
  swap
  · refine ⟨i, left_mem_uIcc, ?_, ?_, fun _ _ _ _ => ⟨le_of_lt, le_of_lt⟩, ?_, ?_, Or.inl hiR⟩
    · intro u hu
      rw [uIcc_self, mem_singleton_iff] at hu
      rwa [hu]
    · intro s _; rwa [len_self]
    · exact noFoldBefore_of_regular F fun u hu => hreg u (by btw) (by btw)
    · intro h; rwa [uIcc_self, mem_singleton_iff] at h
  have hall : ∀ u ∈ uIcc z i, M.Regular t u := fun u hu => by
    by_cases h : u = i
    · rwa [h]
    · exact hreg u hu h
  have hqe : ∀ᶠ v in 𝓝 i, v = q → q = i := by
    by_cases h : q = i
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [isOpen_ne.mem_nhds (Ne.symm h)] with v hv hvq using absurd hvq hv
  have hdist := (eventually_fold_dist F t i r).and (eventually_fold_dist F t i δ)
  have hev := (eventually_arc ((M.eventually_len_lt t i hε).and
    ((eventually_noFold F t i).and hqe))).and hdist
  have hfold : ∀ w, w ∈ uIcc i e → (∀ u ∈ uIcc i w, (∀ s ≤ t, M.len s i u < ε) ∧
      (u ≠ i → ∀ s < t, ¬ M.Fold s u) ∧ (u = q → q = i)) → M.NoFoldBefore t (uIoo z w) := by
    intro w hw hN u hu
    by_cases h : u ∈ uIcc z i
    · exact fun s hs => not_fold_of_regular F (hall u h) hs
    · exact (hN u (by btw)).2.1 (by btw)
  by_cases hA : ∃ᶠ w in 𝓝 i, w ∈ uIcc i e ∧ ¬ M.Regular t w ∧ ∀ u ∈ uIcc i w, Q u
  · obtain ⟨w, ⟨h1, h2, h3⟩, hN, hd1, hd2⟩ := (hA.and_eventually hev).exists
    exact ⟨w, h1, h3, (hN w right_mem_uIcc).1, fun s hs c hc => ⟨hd1 s hs c hc, hd2 s hs c hc⟩,
      hfold w h1 hN, fun h => (hN q h).2.2 rfl, Or.inl h2⟩
  · rw [not_frequently] at hA
    obtain ⟨w, ⟨h1, h2, h3⟩, ⟨hN, hd1, hd2⟩, hN'⟩ :=
      (hw.and_eventually (hev.and (eventually_arc hA))).exists
    have hR : ∀ u ∈ uIcc i w, M.Regular t u := fun u hu => by
      by_contra h
      exact hN' u hu ⟨by btw, h, fun v hv => h3 v (by btw)⟩
    refine ⟨w, h1, h3, (hN w right_mem_uIcc).1, fun s hs c hc => ⟨hd1 s hs c hc, hd2 s hs c hc⟩,
      hfold w h1 hN, fun h => (hN q h).2.2 rfl, Or.inr ⟨?_, ?_⟩⟩
    · exact fun h => h2 ⟨hR w right_mem_uIcc, h⟩
    · intro u hu
      by_cases h : u ∈ uIcc z i
      · exact hall u h
      · exact hR u (by btw)

/-! ### Folds and free points -/

include F in
/-- A point is on at most one true line. -/
theorem trueLine_unique {t : ℕ} {u c c' : P} (h : M.TrueLine t u c) (h' : M.TrueLine t u c') :
    c = c' := by
  refine Fine.eq_of_D_eq F (t := t) (fun v hv => ?_) (h.1.1.2.trans h'.1.1.2.symm)
  by_cases hvu : v ∈ uIcc u c
  · exact h.fine v hvu
  · exact h'.fine v (by btw)

include F in
/-- A free point is at a distance at least `3.59e-8` from every true fold. -/
theorem Free.le_len {t s : ℕ} {q u c : P} (hq : M.Free t q) (hs : s ≤ t) (h : M.TrueLine s u c) :
    3.59e-8 ≤ M.len s q c := by
  have hr := (h.2 c right_mem_uIcc).1
  exact (F.H_bounds s c h.1 hr).1.trans (hq s hs c h.1 hr)

include F in
/-- "The point `q` is regular until `m`, by Lemma 5.16 at the earlier times and because it is
free" (Section 5.9). -/
theorem Free.regular {t : ℕ} {q : P} (hc : M.Central q) (hq : M.Free t q)
    (IH : ∀ s < t, M.LineLemma s) : M.Regular t q := by
  intro s hs hd
  obtain ⟨hp, ⟨-, -, h⟩ | ⟨c, hL, hl⟩⟩ := (M.defect_iff s q).1 hd
  · rcases IH s hs q hc (hq.mono hs.le) hp with ⟨c, h1, -⟩ | ⟨μ, c, X, h1, -⟩
    · exact h (Or.inl ⟨c, h1⟩)
    · exact h (Or.inr ⟨μ, c, X, h1⟩)
  · have := hq.le_len F hs.le hL
    norm_num [r] at hl
    linarith

include F in
/-- A free point at a passage is healthy. -/
theorem Free.healthy {t : ℕ} {q : P} (hq : M.Free t q) (hr : M.Regular t q) (hn : M.near t q)
    (hd : |M.D t q| < 1e-3) : M.healthy t q := by
  by_contra h
  obtain ⟨μ, c, hL, hl, hB, -⟩ := F.unhealthy t q (controlled F hr) hn hd h
  have := hq.le_len F hB.2.1.le hL
  have hδ : δ = 2e-8 := rfl
  linarith

include F in
/-- **The arc of a half-hole on the side of `q`.** Let `c` be regular until `μ`, and let `(c, q)`
have no fold before `μ`. By Lemma 5.15 at time `μ`, a point `u` of `[c, q]` is regular until `μ`,
or `(c, q)` is durable. Case (iii) is excluded: `c` would be in the same end zone. -/
theorem regular_or_durable {μ : ℕ} {q c u : P} (IH : M.MainLemma μ) (hC : M.Central q)
    (hq : M.Free μ q) (hc : M.Regular μ c) (hnf : M.NoFoldBefore μ (uIoo c q))
    (hu : u ∈ uIcc c q) : M.Regular μ u ∨ M.Durable μ (uIoo c q) := by
  rcases IH q u hC hq (hnf.mono le_rfl fun v hv => by btw) with h | ⟨n, hn, h⟩ |
    ⟨μ', c', X, hμ, hF, hX, hcX, hl⟩
  · exact Or.inl h
  · exact Or.inr (h.mono hn.le fun v hv => by btw)
  · exfalso
    have h1 : c' ∉ uIoo c q := fun h => hnf c' h μ' hμ hF.hole.1
    have hqX := hq.le_len F hμ.le (hF.trueLine F left_mem_uIcc)
    have hr : r = 1e-11 := rfl
    have h2 : q ∉ uIcc c' u := fun h => by
      have : M.len μ' c' q ≤ M.len μ' c' u := len_mono left_mem_uIcc h
      rw [len_comm] at this
      linarith
    have h3 : c ∈ uIcc c' u := by btw
    have h4 := hc.r_le (hF.trueLine F (by btw : c ∈ uIcc c' X)) hμ
    have h5 : M.len μ' c' c ≤ M.len μ' c' u := len_mono left_mem_uIcc h3
    rw [len_comm] at h4
    linarith

/-! ### The tip follows the leaf -/

include F in
/-- Let `z` be a point beyond the fold `c` of an older line, on the side of its half-hole. If `z`
is at a stop at time `t`, at a step `≤ 31`, or free, it started at distance at least `δ` from `c`.
-/
theorem delta_le {t μ : ℕ} {c X z : P} (hF : M.Follow μ c X t) (hμ : μ < t)
    (hside : z ∈ uIcc c X ∨ X ∈ uIcc c z) (hzR : M.Regular t z) (hzs : M.stop t z ∨ M.Free t z)
    (h31 : t ≤ μ + 31) : δ ≤ M.len μ c z := by
  have hδ : δ = 2e-8 := rfl
  have hH := F.H_bounds μ c hF.hole.1 hF.hole.2.1
  rcases hside with h | h
  · by_contra hlt
    rw [not_le, len_comm] at hlt
    have hL := hF.trueLine F h
    rcases hzs with h1 | h1
    · exact F.no_early_stop μ t z c (hF.stop F h) hL (hF.good.sub h left_mem_uIcc) (hzR.r_le hL hμ)
        hlt hμ h31 h1
    · have := h1.le_len F hμ.le hL
      linarith
  · have h1 : M.len μ c X ≤ M.len μ c z := len_mono left_mem_uIcc h
    rw [hF.hole.2.2] at h1
    linarith

include F in
/-- **(C7)(6) for a walk.** The walk from `z` arrives at the point `i` of the half-hole of `(μ, c,
X)`, which is at distance at most `δ` from `c`, and at most `r` after step 37. Then the walk
contains one of the points at which (C7)(6) can be applied: `D` vanishes in the image of the arc
between `c` and `i`, or the tip is in front of a fold. -/
theorem zero_or_inFront {t μ : ℕ} {c X z i : P} (hF : M.Follow μ c X t) (hμ : μ < t)
    (hW : M.WalkToHole μ c X t z i) (hiδ : M.len μ c i ≤ δ) (hir : μ + 37 < t → M.len μ c i ≤ r)
    (hzR : M.Regular t z) (hzs : M.stop t z ∨ M.Free t z) :
    (∃ s ∈ uIcc c i, M.Zero t s) ∨ M.inFront μ c X t := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hH := F.H_bounds μ c hF.hole.1 hF.hole.2.1
  have hi := hW.mem_hole
  have hiz := hW.mem
  have hside := hW.side
  have hrz : r ≤ M.len μ c z := by
    rcases hside with h | h
    · rw [len_comm]; exact hzR.r_le (hF.trueLine F h) hμ
    · have h1 : M.len μ c X ≤ M.len μ c z := len_mono left_mem_uIcc h
      rw [hF.hole.2.2] at h1
      linarith
  -- a point `y` of the walk at a given distance `ρ ≤ δ` from `c`
  have key : ∀ ρ, M.len μ c i ≤ ρ → ρ ≤ δ → ρ ≤ M.len μ c z →
      ∃ y ∈ uIcc i z, y ∈ uIcc c X ∧ M.len μ c y = ρ := fun ρ h1 h2 h3 => by
    obtain ⟨y, hy, hy'⟩ := exists_len (M := M) (t := μ) (c := c) (q := z)
      ((M.len_nonneg μ c i).trans h1) h3
    have h4 : i ∈ uIcc c y := mem_of_len_le (M := M) (t := μ) hy hiz (by rw [hy']; exact h1)
    refine ⟨y, by btw, ?_, hy'⟩
    rcases hside with h | h
    · btw
    · exact mem_of_len_le (M := M) (t := μ) h hy (by rw [hy', hF.hole.2.2]; linarith)
  obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y ∈ uIcc i z, y ∈ uIcc c X ∧ M.TipPoint μ c t y := by
    by_cases h31 : t ≤ μ + 31
    · obtain ⟨y, h1, h2, h3⟩ := key δ hiδ le_rfl (delta_le F hF hμ hside hzR hzs h31)
      refine ⟨y, h1, h2, Or.inl ⟨?_, h31, h3⟩⟩
      obtain ⟨h4, h5, -⟩ := hW.arc y h1
      have h6 : |M.D t z| < 3e-4 := hW.passage.2
      rw [len_comm] at h3
      exact F.arrival_late μ t y c (hF.stop F h2) (hF.trueLine F h2)
        (hF.good.sub h2 left_mem_uIcc) h3.ge (by rw [h3, hδ]; norm_num) hμ h4 (by linarith)
    · by_cases h37 : t ≤ μ + 37
      · obtain ⟨y, h1, h2, h3⟩ := key (max (M.len μ c i) r) (le_max_left _ _)
          (max_le hiδ (by rw [hδ, hr]; norm_num)) (max_le (len_mono left_mem_uIcc hiz) hrz)
        exact ⟨y, h1, h2, Or.inr (Or.inl ⟨by omega, h37, h3 ▸ le_max_right _ _,
          h3 ▸ max_le hiδ (by rw [hδ, hr]; norm_num)⟩)⟩
      · obtain ⟨y, h1, h2, h3⟩ := key r (hir (by omega)) (by rw [hδ, hr]; norm_num) hrz
        exact ⟨y, h1, h2, Or.inr (Or.inr ⟨by omega, h3⟩)⟩
  rcases F.c7_six μ c X t z i y hF hW hy1 hy2 hy3 with ⟨s, hs, hz⟩ | h
  · by_cases h1 : s ∈ uIcc c i
    · exact Or.inl ⟨s, h1, hz⟩
    · exact absurd hz.2 ((hW.arc s (by btw)).2.2 (by btw)).2
  · exact Or.inr h

/-! ### Extended lines -/

include F in
/-- **The end of the walk is close to the tip**, at the steps `≤ 37`: "up to step 31 this is
(C6)(7). For the steps 32 to 37 we use (C5)(4), whose hypotheses hold at `v` by (C4)(3), and
(C5)(3) for the end zone; the sum is at most `6e-8 + 1e-9`." The walk from `z` arrives at the point
`i` of the half-hole, at distance at most `δ` from the fold, and `z` did not start at distance less
than `δ`. -/
theorem walkEnd_close {t μ : ℕ} {z i c X : P} (hF : M.Follow μ c X t) (hC : M.C5 μ c X t)
    (ht : t ≤ μ + 37) (hW : M.WalkToHole μ c X t z i)
    (hreg : ∀ u ∈ uIcc i z, u ≠ i → M.Regular t u) (hzR : M.Regular t z)
    (hiδ : M.len μ c i ≤ δ) (hzδ : δ ≤ M.len μ c z) : M.len t c i < 1e-7 := by
  have hδ : δ = 2e-8 := rfl
  have hr : r = 1e-11 := rfl
  have hH := F.H_bounds μ c hF.hole.1 hF.hole.2.1
  have hi := hW.mem_hole
  have hiz := hW.mem
  have hside := hW.side
  by_cases h31 : t ≤ μ + 31
  · have := F.short_image μ t i c hF.hole.1 (hF.good.sub left_mem_uIcc hi) hiδ hC.1 h31
    linarith
  by_cases hir : M.len μ c i ≤ r
  · exact endZone_close F hF.hole hF.good hC hi hir
  -- the point `v` is on the walk
  obtain ⟨v, hv, hvl⟩ := exists_len (M := M) (t := μ) (c := c) (q := z) (h := δ) (by linarith) hzδ
  have hiv : i ∈ uIcc c v := mem_of_len_le (M := M) (t := μ) hv hiz (by rw [hvl]; exact hiδ)
  have hvX : v ∈ uIcc c X := by
    rcases hside with h | h
    · btw using hv h
    · exact mem_of_len_le (M := M) (t := μ) h hv (by rw [hvl, hF.hole.2.2]; linarith)
  have hvz : v ∈ uIcc i z := by btw using hv hiv
  obtain ⟨hnv, hDv, hv'⟩ := hW.arc v hvz
  have hDz : |M.D t z| < 3e-4 := hW.passage.2
  have hlim : ∃ᶠ w in 𝓝 v, M.Regular t w ∧ M.healthy t w ∧ M.near t w := by
    by_cases hvi : v = i
    · by_cases hzi : z = i
      · rw [hvi, ← hzi]
        exact frequently_self ⟨hzR, hW.healthy, hW.passage.1⟩
      · rw [hvi]
        refine (frequently_arc hzi).mono fun u hu => ?_
        have hu1 : u ∈ uIcc i z := by rw [uIcc_comm]; exact hu.1
        exact ⟨hreg u hu1 hu.2, ((hW.arc u hu1).2.2 hu.2).1, (hW.arc u hu1).1⟩
    · exact frequently_self ⟨hreg v hvz hvi, (hv' hvi).1, hnv⟩
  -- (C5)(3) and (C5)(4)
  obtain ⟨e, he, hel⟩ := exists_len (M := M) (t := μ) (c := c) (q := i) (h := r)
    (by norm_num [hr]) (not_le.1 hir).le
  have heX : e ∈ uIcc c X := by btw using he hi
  have hev : e ∈ uIcc c v := by btw using he hiv
  have hie : i ∈ uIcc e v := by btw using he hiv
  have h1 := F.c5_end μ c X t e hF.hole hF.good hC (not_le.1 h31) heX hel.le
  have h2 := F.c5_young μ c X t v e hF.hole hF.good (by omega) ht hvX hvl hnv hlim (by linarith)
    hev hel.ge
  have h3 : M.len t e i ≤ M.len t e v := len_mono left_mem_uIcc hie
  rw [len_add he]
  linarith

include F in
/-- **A walk that arrives in the half-hole of an older line.** The walk from `z` at time `t`
arrives at the point `w` of the half-hole of `(μ, c', X)`, at a distance less than `1e-7` from the
tip; the tip is in front of a fold, and `D` does not vanish between the tip and `w`. If the image
of the half-hole is shorter than `1.2e-3`, `z` is on the extended line. -/
theorem extLine_of_walk {t μ : ℕ} {q z w c' X : P} (hq : M.Free t q) (hF : M.Follow μ c' X t)
    (hC5 : M.C5 μ c' X t) (hW : M.WalkToHole μ c' X t z w) (hwt : M.len t c' w < 1e-7)
    (hzq : z ∈ uIcc c' q) (hnf : M.NoFoldBefore t (uIoo z q))
    (hreg : ∀ u ∈ uIcc w z, u ≠ w → M.Regular t u)
    (h0 : ∀ s ∈ uIcc c' w, ¬ M.Zero t s) : M.ExtLine t z μ c' X := by
  have hμ := hC5.1
  have htip := tip_length F hW hwt
  have hw1 := hW.mem_hole
  have hw2 := hW.mem
  have hside := hW.side
  have hout : ∀ u ∈ uIcc c' z, u ∉ uIcc c' X → u ∈ uIcc w z ∧ u ≠ w := fun u hu hu' => by btw
  have hregμ : ∀ u ∈ uIcc c' z, M.Regular μ u := fun u hu => by
    by_cases h : u ∈ uIcc c' X
    · exact (hF.good u h).1
    · exact (hreg u (hout u hu h).1 (hout u hu h).2).mono hμ.le
  refine ⟨hF.hole, hC5, hside, ?_, hW.passage, hW.healthy, fun u hu hz => ?_, w, hw1, hw2, hwt,
    fun u hu hu' => ?_⟩
  · refine good_of_free F hq hμ hF.hole hzq hnf ?_ hregμ
    rcases hside with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hC5, by linarith⟩
  · by_cases h : u ∈ uIcc c' w
    · exact h0 u h hz
    · exact ((hW.arc u (by btw)).2.2 (by btw)).2 hz.2
  · obtain ⟨h3, h4, h5⟩ := hW.arc u hu
    exact ⟨hreg u hu hu', (h5 hu').1, h3, h4⟩

include F in
/-- **Lemma 5.19 (`le:walkbad`), first step**: "The point `z` did not start at time `μ` at `d < δ`
from `c''`. This is clear if `z = q`, because `q` is free. If `z = c` had started there, it would
stop at step 32 or later, by (C6)(2). But then `|D(c₁)| ≥ 2.79e-4`, whereas `|D| ≤ |D(c)| < 1.5e-4`
along the walk." Here `w` is the point `c₁`. -/
theorem delta_le_of_unhealthy {t μ : ℕ} {z w c'' : P} (hzR : M.Regular t z) (hμ : μ < t)
    (h31 : μ + 31 < t → 2.79e-4 ≤ |M.D t w|) (hDw : |M.D t w| ≤ |M.D t z|)
    (hzs : M.stop t z ∧ |M.D t z| < 1.5e-4 ∨ M.Free t z) (hst : M.stop μ z)
    (hL : M.TrueLine μ z c'') : δ ≤ M.len μ z c'' := by
  have hδ : δ = 2e-8 := rfl
  by_contra hlt
  rw [not_le] at hlt
  rcases hzs with ⟨h4, h5⟩ | h4
  · have h6 : μ + 31 < t := by
      by_contra h7
      exact F.no_early_stop μ t z c'' hst hL (good_of_stop F hL hst) (hzR.r_le hL hμ) hlt hμ
        (not_lt.1 h7) h4
    linarith [h31 h6]
  · have h5 := h4.le_len F hμ.le hL
    linarith

include F in
/-- **Lemma 5.19 (`le:walkbad`), second step**: "The point `c₁` is between `c''` and `z`, so the
walk goes towards the tip of `L''`. Indeed, `z` is not between `c''` and `c₁`, because it would be
even closer to `c''` than `c₁` at time `μ`. And `c''` is not on the walk, because the points of the
walk are regular until `t`, whereas `c''` has a defect at time `μ < t`." In the first case `z` is at
a stop at time `μ` too, because it is not recent, by Lemma 5.11 (`le:44A`). -/
theorem beyond_of_unhealthy {t μ : ℕ} {z w c'' : P}
    (hreg : ∀ u ∈ uIcc z w, M.Regular t u) (hB : M.BlockFrom μ t w) (hL : M.TrueLine μ w c'')
    (hd : M.len μ w c'' < δ)
    (hz : M.stop μ z → M.TrueLine μ z c'' → δ ≤ M.len μ z c'') : w ∈ uIcc c'' z := by
  have hδ : δ = 2e-8 := rfl
  have h1 : c'' ∉ uIcc z w := fun h => not_regular_of_trueLine hL hB.2.1 (hreg c'' h)
  by_contra h2
  have h3 : z ∈ uIcc w c'' := by btw
  have hzR := hreg z left_mem_uIcc
  have hLz := hL.sub h3
  have hl : M.len μ z c'' ≤ M.len μ w c'' := len_mono h3 right_mem_uIcc
  have hst : M.stop μ z := by
    by_contra hns
    refine (good_of_stop F hL hB.1 z h3).2.2 (F.transit μ z (controlled F (hzR.mono hB.2.1.le))
      (hLz.2 z left_mem_uIcc).2.2 ?_ hns)
    have := abs_le_of_trueLine F hLz
    linarith
  linarith [hz hst hLz]

include F in
/-- **Lemma 5.19 (`le:walkbad`), last step**: "The point `z` is on an extended line." The walk from
`z` stops at `i`; the point `w` at `i`, or close to `i`, is not healthy, and it started at time `μ`
at distance `< δ` from the fold `c''` of a true line, which is on the other side of `w`. If the arc
from `z` to the point `X` of this line is regular until `μ`, then `z` is on the extended line. -/
theorem extLine_of_unhealthy {t μ : ℕ} {q z i w c'' : P} (hq : M.Free t q)
    (hz : M.healthy t z) (hp : M.Passage t z) (hzs : M.stop t z ∨ M.Free t z)
    (hwalk : ∀ u ∈ uIcc z i, u ≠ i → M.WalkPoint t z u) (hni : M.near t i)
    (hDi : |M.D t i| ≤ |M.D t z|)
    (hdecr : ∀ᶠ v in 𝓝 z, v ∈ uIcc c'' z → v ≠ z → |M.D t v| < |M.D t z|)
    (hiw : i ∈ uIcc z w) (hreg : ∀ u ∈ uIcc z w, M.Regular t u)
    (hL : M.TrueLine μ w c'') (hd : M.len μ w c'' < δ) (hiδ : M.len μ c'' i ≤ δ) (hμ : μ < t)
    (ht : t ≤ μ + 37) (hw : w ∈ uIcc c'' z)
    (hzδ : M.stop μ z → M.TrueLine μ z c'' → δ ≤ M.len μ z c'') (hzq : z ∈ uIcc c'' q)
    (hnf : M.NoFoldBefore t (uIoo z q)) (hqR : M.Regular t q)
    (hX : ∀ u ∈ uIcc z q, (∃ X ∈ uIcc c'' q, M.Hole μ c'' X ∧ u ∈ uIcc c'' X) → M.Regular μ u) :
    ∃ X, M.ExtLine t z μ c'' X := by
  have hδ : δ = 2e-8 := rfl
  have hr'' := (hL.2 c'' right_mem_uIcc).1
  have hH := F.H_bounds μ c'' hL.1 hr''
  obtain ⟨X, hXq, hHole⟩ := exists_hole hq hμ.le hL.1 hr'' (by linarith)
  have hiX : i ∈ uIcc c'' X :=
    mem_of_len_le (M := M) (t := μ) hXq (by btw) (by rw [hHole.2.2]; linarith)
  have hwX : w ∈ uIcc c'' X := by btw
  have hregμ : ∀ u ∈ uIcc c'' X, M.Regular μ u := fun u hu => by
    by_cases h1 : u ∈ uIcc c'' w
    · exact (hL.2 u (by btw)).1
    · by_cases h2 : u ∈ uIcc z w
      · exact (hreg u h2).mono hμ.le
      · exact hX u (by btw) ⟨X, hXq, hHole, hu⟩
  have hnoX : M.NoFoldBefore t (uIoo X q) := fun u hu s hs' => by
    by_cases h2 : u ∈ uIcc z w
    · exact not_fold_of_regular F (hreg u h2) hs'
    · exact hnf u (by btw) s hs'
  have hgood : M.Good μ c'' X := good_of_free F hq hμ hHole hXq hnoX (Or.inl right_mem_uIcc) hregμ
  have hF : M.Follow μ c'' X t := by
    refine follow_of_early F (y := w) hHole hgood (by rwa [len_comm]) (fun u hu huw s hs' => ?_)
      (by omega)
    by_cases h2 : u ∈ uIcc z w
    · exact not_fold_of_regular F (hreg u h2) hs'
    · by_cases h3 : u = q
      · subst h3; exact not_fold_of_regular F hqR hs'
      · exact hnf u (by btw) s hs'
  have hW : M.WalkToHole μ c'' X t z i := by
    refine ⟨hp, hz, by btw, hiX, by btw, fun u hu => ?_, hdecr⟩
    by_cases hui : u = i
    · subst hui; exact ⟨hni, hDi, fun h => absurd rfl h⟩
    · have h1 := hwalk u (by btw) hui
      exact ⟨h1.2.2.1, h1.2.2.2.1, fun _ => ⟨h1.2.1, h1.2.2.2.2⟩⟩
  have h0 : ∀ s ∈ uIcc c'' i, ¬ M.Zero t s := fun s hs' hz' => by
    have h1 : M.len μ c'' s ≤ M.len μ c'' i := len_mono left_mem_uIcc hs'
    have := F.c7_one μ c'' s t hL.1 (hgood.sub left_mem_uIcc (by btw)) (by linarith) hμ hz'
    omega
  have hfront : M.inFront μ c'' X t := by
    rcases zero_or_inFront F hF hμ hW hiδ (fun h => absurd ht (by omega)) (hreg z left_mem_uIcc) hzs
      with ⟨s, hs, hs'⟩ | h
    · exact absurd hs' (h0 s hs)
    · exact h
  have hC5 : M.C5 μ c'' X t := by
    -- a long half-hole requires at least 41 steps
    refine ⟨hμ, hfront, ?_⟩
    by_contra hlong
    obtain ⟨hc1, hc2⟩ := F.cut_mem μ c'' X t hHole
    obtain ⟨p, hp1, hp2⟩ := exists_len (M := M) (t := μ) (c := c'') (q := M.cut μ c'' X t)
      (h := 3e-9) (by norm_num) (by linarith)
    have := (F.c7_four μ c'' X t p hF hμ ⟨not_lt.1 hlong, Or.inl hfront⟩ hp1 hp2).1.1
    omega
  have hzl : δ ≤ M.len μ c'' z := by
    rcases hW.side with h | h
    · rw [len_comm]; exact hzδ (hF.stop F h) (hF.trueLine F h)
    · have h1 : M.len μ c'' X ≤ M.len μ c'' z := len_mono left_mem_uIcc h
      rw [hHole.2.2] at h1
      linarith
  have hwt := walkEnd_close F hF hC5 ht hW (fun u hu _ => hreg u (by btw))
    (hreg z left_mem_uIcc) hiδ hzl
  exact ⟨X, extLine_of_walk F hq hF hC5 hW hwt hzq hnf (fun u hu _ => hreg u (by btw)) h0⟩

end ArcModel

end HenonNewhouse.Arcs
