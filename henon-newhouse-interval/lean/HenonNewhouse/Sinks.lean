import Mathlib

/-!
# Open dense sets of parameters with sinks

This file proves parts (3) and (4) of Theorem 1.2 (label `th:main`), as in Section 10.4, from
Proposition 10.4 and from the existence of sinks near a homoclinic tangency. The map is the Hénon
map `F_a(x, y) = (1 - a x² + y, 3x/10)`.

* The persistence of sinks ("The set `S_k` is open, because sinks persist") is proved here, by the
  contraction principle: `persist`.
* The density of homoclinic tangencies (Proposition 10.4, label `pr:homo`) and the existence of
  sinks near a tangency are the hypotheses `homo` and `sinks_near_tangency` of `Family`.
* The conclusions are `isOpen_S`, `dense_S`, `sink_open_dense` (part (3)) and `residual_infinite`
  (part (4)).
-/

open Set Filter Topology Function Metric

namespace HenonNewhouse.Sinks

/-- The Hénon map with `b = 3/10`. -/
noncomputable def henon (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (1 - a * z.1 ^ 2 + z.2, 3 / 10 * z.1)

/-- The point `q` is on a sink of period `n`: its minimal period is `n`, and some power of the
derivative `DF^n(q)` has norm less than 1. The last condition says that the eigenvalues of
`DF^n(q)` have modulus less than 1. -/
structure IsSink (a : ℝ) (n : ℕ) (q : ℝ × ℝ) : Prop where
  /-- The period is positive. -/
  pos : 0 < n
  /-- `n` is the minimal period. -/
  period : minimalPeriod (henon a) q = n
  /-- The orbit is attracting. -/
  attracting : ∃ m, ‖(fderiv ℝ (henon a)^[n] q) ^ m‖ < 1

lemma IsSink.fixed {a : ℝ} {n : ℕ} {q : ℝ × ℝ} (h : IsSink a n q) : (henon a)^[n] q = q := by
  have := iterate_minimalPeriod (f := henon a) (x := q)
  rwa [h.period] at this

/-! ### Dependence on the parameter -/

lemma contDiff_iter (N : ℕ) : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ) => (henon p.1)^[N] p.2 := by
  induction N with
  | zero => simpa using contDiff_snd
  | succ N ih =>
    simp only [iterate_succ_apply']
    unfold henon at ih ⊢
    have h1 := ih.fst
    have h2 := ih.snd
    have h3 : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ) => p.1 := contDiff_fst
    exact ((contDiff_const.sub (h3.mul (h1.pow 2))).add h2).prodMk (contDiff_const.mul h1)

lemma continuous_iter (N : ℕ) : Continuous fun p : ℝ × (ℝ × ℝ) => (henon p.1)^[N] p.2 :=
  (contDiff_iter N).continuous

lemma hasFDerivAt_iter (N : ℕ) (a : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (henon a)^[N] ((fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => (henon p.1)^[N] p.2) (a, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x := by
  have h1 := ((contDiff_iter N).differentiable (by norm_num) (a, x)).hasFDerivAt
  exact h1.comp x (hasFDerivAt_prodMk_right a x)

lemma continuous_fderiv_iter (N : ℕ) :
    Continuous fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (henon p.1)^[N] p.2 := by
  have h : (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (henon p.1)^[N] p.2) = fun p =>
      (fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => (henon p.1)^[N] p.2) p).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    ext1 p
    exact (hasFDerivAt_iter N p.1 p.2).fderiv
  rw [h]
  exact ((contDiff_iter N).continuous_fderiv (by norm_num)).clm_comp continuous_const

lemma fderiv_iter_mul {a : ℝ} {n : ℕ} {q : ℝ × ℝ} (hq : (henon a)^[n] q = q) (m : ℕ) :
    fderiv ℝ (henon a)^[n * m] q = (fderiv ℝ (henon a)^[n] q) ^ m := by
  rw [iterate_mul]
  exact (((hasFDerivAt_iter n a q).differentiableAt.hasFDerivAt).iterate hq m).fderiv

/-! ### Persistence of sinks -/

/-- **Sinks persist.** If `q` is on a sink of period `n` of `F_{a₀}` and `V` is a neighbourhood of
`q`, then for all `a` close to `a₀` the map `F_a` has a sink of period `n` with a point in `V`. -/
theorem persist {a₀ : ℝ} {n : ℕ} {q : ℝ × ℝ} (h : IsSink a₀ n q) {V : Set (ℝ × ℝ)}
    (hV : V ∈ 𝓝 q) : ∀ᶠ a in 𝓝 a₀, ∃ q' ∈ V, IsSink a n q' := by
  obtain ⟨m, hm⟩ := h.attracting
  rw [← fderiv_iter_mul h.fixed] at hm
  obtain ⟨c, hc1, hc2⟩ := exists_between hm
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc1.le
  -- conditions near `(a₀, q)`
  have e1 : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (a₀, q), ‖fderiv ℝ (henon p.1)^[n * m] p.2‖ < c :=
    (continuous_fderiv_iter (n * m)).norm.continuousAt.eventually_lt continuousAt_const hc1
  have e2 : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (a₀, q), p.2 ∈ V := continuous_snd.continuousAt hV
  have e3 : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (a₀, q), ∀ d ∈ Finset.Ioo 0 n, (henon p.1)^[d] p.2 ≠ p.2 := by
    rw [eventually_all_finset]
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_Ioo.1 hd
    refine (isOpen_ne_fun (continuous_iter d) continuous_snd).mem_nhds ?_
    intro h1
    have := IsPeriodicPt.minimalPeriod_le hd1 (show IsPeriodicPt (henon a₀) d q from h1)
    rw [h.period] at this
    omega
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  have H' : ∀ a x, dist a a₀ < ε → dist x q < ε → ‖fderiv ℝ (henon a)^[n * m] x‖ < c ∧ x ∈ V ∧
      ∀ d ∈ Finset.Ioo 0 n, (henon a)^[d] x ≠ x := fun a x h1 h2 =>
    H (y := (a, x)) (by rw [Prod.dist_eq]; exact max_lt h1 h2)
  -- `F_a^n` maps a smaller ball into the ball of radius `ε/2`
  have e4 : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (a₀, q), dist ((henon p.1)^[n] p.2) q < ε / 2 := by
    refine ((continuous_iter n).dist continuous_const).continuousAt.eventually_lt
      continuousAt_const ?_
    simp only [h.fixed, dist_self]
    positivity
  obtain ⟨ε', hε', H4⟩ := Metric.eventually_nhds_iff.1 e4
  set r := min (ε / 2) (ε' / 2) with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hrε' : r < ε' := (min_le_right _ _).trans_lt (by linarith)
  -- `F_a^{nm}(q)` is close to `q`
  have e5 : ∀ᶠ a in 𝓝 a₀, dist ((henon a)^[n * m] q) q < (1 - c) * r := by
    have h1 : Continuous fun a : ℝ => (henon a)^[n * m] q :=
      (continuous_iter (n * m)).comp (continuous_id.prodMk continuous_const)
    refine (h1.dist continuous_const).continuousAt.eventually_lt continuousAt_const ?_
    rw [iterate_mul, iterate_fixed h.fixed, dist_self]
    exact mul_pos (by linarith) hr0
  filter_upwards [e5, Metric.ball_mem_nhds a₀ hε, Metric.ball_mem_nhds a₀ hε'] with a h5 h6 h7
  rw [mem_ball] at h6 h7
  set g := (henon a)^[n * m] with hg
  -- `g` is a contraction of the ball of radius `ε/2`
  have hlip : ∀ x ∈ closedBall q (ε / 2), ∀ y ∈ closedBall q (ε / 2), dist (g x) (g y) ≤
      c * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_closedBall q (ε / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
      (fun z _ => (hasFDerivAt_iter (n * m) a z).differentiableAt) (fun z hz => ?_) hy hx
    exact (H' a z h6 (by rw [mem_closedBall] at hz; linarith)).1.le
  have hsub : closedBall q r ⊆ closedBall q (ε / 2) :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hmaps : MapsTo g (closedBall q r) (closedBall q r) := by
    intro x hx
    have h8 := hlip x (hsub hx) q (mem_closedBall_self (by positivity))
    rw [mem_closedBall] at hx ⊢
    calc dist (g x) q ≤ dist (g x) (g q) + dist (g q) q := dist_triangle _ _ _
      _ ≤ c * r + (1 - c) * r := by gcongr; exact h8.trans (by gcongr)
      _ = r := by ring
  have hcontr : ContractingWith ⟨c, hc0⟩ (hmaps.restrict g _ _) := by
    refine ⟨by exact_mod_cast hc2, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact hlip x (hsub x.property) y (hsub y.property)
  obtain ⟨q', hq'1, hq'2, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hr0.le) (edist_ne_top q (g q))
  have hq'ε : dist q' q < ε := (mem_closedBall.1 hq'1).trans_lt hrε
  obtain ⟨k1, k2, k3⟩ := H' a q' h6 hq'ε
  -- `F_a^n(q') = q'`
  have hfix : (henon a)^[n] q' = q' := by
    have h8 : (henon a)^[n] q' ∈ closedBall q (ε / 2) :=
      mem_closedBall.2 (H4 (y := (a, q')) (by
        rw [Prod.dist_eq]
        exact max_lt h7 ((mem_closedBall.1 hq'1).trans_lt hrε'))).le
    have h9 : g ((henon a)^[n] q') = (henon a)^[n] q' := by
      rw [hg, ← iterate_add_apply, add_comm, iterate_add_apply, ← hg, hq'2.eq]
    have h10 := hlip _ h8 _ (hsub hq'1)
    rw [h9, hq'2.eq] at h10
    have h11 := dist_nonneg (x := (henon a)^[n] q') (y := q')
    have h12 : dist ((henon a)^[n] q') q' = 0 := by nlinarith
    exact dist_eq_zero.1 h12
  refine ⟨q', k2, h.pos, ?_, m, ?_⟩
  · have hper : IsPeriodicPt (henon a) n q' := hfix
    have h8 := hper.minimalPeriod_le h.pos
    have h9 := hper.minimalPeriod_pos h.pos
    by_contra h10
    exact k3 _ (Finset.mem_Ioo.2 ⟨h9, lt_of_le_of_ne h8 h10⟩) (iterate_minimalPeriod)
  · rw [← fderiv_iter_mul hfix]
    exact k1.trans hc2

/-! ### Several sinks -/

/-- The orbit of `q` under `F_a`. -/
noncomputable def orb (a : ℝ) (q : ℝ × ℝ) : Set (ℝ × ℝ) := range fun m : ℕ => (henon a)^[m] q

/-- The sinks of `F_a` in `Q`, as a set of orbits. -/
def sinkOrbits (Q : Set (ℝ × ℝ)) (a : ℝ) : Set (Set (ℝ × ℝ)) :=
  {O | ∃ n, ∃ q ∈ Q, IsSink a n q ∧ O = orb a q}

/-- `k` sinks of `F_a` in `Q`, with periods `n i` and different orbits. -/
structure Sys (Q : Set (ℝ × ℝ)) (a : ℝ) {k : ℕ} (n : Fin k → ℕ) (q : Fin k → ℝ × ℝ) : Prop where
  /-- Each `q i` is on a sink. -/
  sink : ∀ i, IsSink a (n i) (q i)
  /-- The sinks are in `Q`. -/
  mem : ∀ i, q i ∈ Q
  /-- The orbits are different. -/
  ne : ∀ i j, i ≠ j → ∀ m < n i, (henon a)^[m] (q i) ≠ q j

lemma Sys.le_encard {Q : Set (ℝ × ℝ)} {a : ℝ} {k : ℕ} {n : Fin k → ℕ} {q : Fin k → ℝ × ℝ}
    (h : Sys Q a n q) : (k : ℕ∞) ≤ (sinkOrbits Q a).encard := by
  have hinj : Injective fun i => orb a (q i) := by
    intro i j hij
    by_contra hne
    have h1 : q j ∈ orb a (q i) := by
      simp only at hij
      rw [hij]
      exact ⟨0, rfl⟩
    obtain ⟨m, hm⟩ := h1
    refine h.ne i j hne (m % n i) (Nat.mod_lt _ (h.sink i).pos) ?_
    rw [← (h.sink i).period, iterate_mod_minimalPeriod_eq]
    exact hm
  have h1 : (range fun i => orb a (q i)).encard = k := by
    rw [hinj.encard_range]; simp
  rw [← h1]
  refine encard_le_encard ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨n i, q i, h.mem i, h.sink i, rfl⟩

lemma exists_sys {Q : Set (ℝ × ℝ)} {a : ℝ} {k : ℕ} (h : (k : ℕ∞) ≤ (sinkOrbits Q a).encard) :
    ∃ (n : Fin k → ℕ) (q : Fin k → ℝ × ℝ), Sys Q a n q := by
  obtain ⟨t, ht, htk⟩ := exists_subset_encard_eq h
  have hfin : t.Finite := finite_of_encard_eq_coe htk
  have hcard : Nat.card t = k := by
    rw [Nat.card_coe_set_eq, ncard, htk]; simp
  have := hfin.to_subtype
  let e := Finite.equivFinOfCardEq hcard
  choose n q hq hs hO using fun i : Fin k => ht (e.symm i).property
  refine ⟨n, q, hs, hq, fun i j hij m _ hm => hij ?_⟩
  -- two sinks with a common point have the same orbit
  have h1 : orb a (q i) = orb a (q j) := by
    rw [← hm]
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨(n i * m - m) + l, ?_⟩
      simp only
      rw [← iterate_add_apply]
      have h2 : n i * m - m + l + m = l + n i * m := by
        have : m ≤ n i * m := Nat.le_mul_of_pos_left m (hs i).pos
        omega
      rw [h2, iterate_add_apply, iterate_mul, iterate_fixed (hs i).fixed]
    · rintro ⟨l, rfl⟩
      exact ⟨l + m, by simp only; rw [iterate_add_apply]⟩
  have h2 : (e.symm i : Set (ℝ × ℝ)) = e.symm j := by rw [hO i, hO j, h1]
  exact e.symm.injective (Subtype.ext h2)

/-- `k` sinks with constant periods persist: "there are `k - 1` sinks that depend continuously on
`a`, with constant periods". -/
lemma Sys.persist {Q : Set (ℝ × ℝ)} {a₀ : ℝ} {k : ℕ} {n : Fin k → ℕ} {q : Fin k → ℝ × ℝ}
    (h : Sys Q a₀ n q) (hQ : ∀ i, q i ∈ interior Q) :
    ∀ᶠ a in 𝓝 a₀, ∃ q' : Fin k → ℝ × ℝ, Sys Q a n q' := by
  -- a uniform size `ε` for the condition that the orbits are different
  have key : ∀ i j, i ≠ j → ∀ m ∈ Finset.range (n i), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a x y,
      dist a a₀ < ε → dist x (q i) < ε → dist y (q j) < ε → (henon a)^[m] x ≠ y := by
    intro i j hij m hm
    have hc : Continuous fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => (henon p.1.1)^[m] p.1.2 :=
      (continuous_iter m).comp continuous_fst
    have h1 : ∀ᶠ p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) in 𝓝 ((a₀, q i), q j),
        (henon p.1.1)^[m] p.1.2 ≠ p.2 :=
      (isOpen_ne_fun hc continuous_snd).mem_nhds (h.ne i j hij m (Finset.mem_range.1 hm))
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε a x y ha hx hy
    refine H (y := ((a, x), y)) ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt (ha.trans hε.2) (hx.trans hε.2)) (hy.trans hε.2)
  have key' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ m ∈ Finset.range (n i), ∀ a x y,
      dist a a₀ < ε → dist x (q i) < ε → dist y (q j) < ε → (henon a)^[m] x ≠ y := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun ε h1 => absurd hij h1
    · have := (eventually_all_finset (Finset.range (n i))).2 fun m hm => key i j hij m hm
      filter_upwards [this] with ε h1 _ using h1
  obtain ⟨ε, h1, hε⟩ := (key'.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have h2 : ∀ᶠ a in 𝓝 a₀, ∀ i, ∃ q' ∈ interior Q ∩ ball (q i) ε, IsSink a (n i) q' := by
    rw [eventually_all]
    intro i
    exact Sinks.persist (h.sink i)
      (inter_mem (isOpen_interior.mem_nhds (hQ i)) (ball_mem_nhds _ hε))
  filter_upwards [h2, ball_mem_nhds a₀ hε] with a h3 h4
  choose q' h5 h6 using h3
  refine ⟨q', h6, fun i => interior_subset (h5 i).1, fun i j hij m hm => ?_⟩
  exact h1 i j hij m (Finset.mem_range.2 hm) a _ _ h4 (h5 i).2 (h5 j).2

/-! ### Theorem 1.2 (label `th:main`), parts (3) and (4) -/

/-- The situation of the proof of parts (3) and (4). `Tang a` stands for the statement of
Proposition 10.4 (label `pr:homo`) at the parameter `a`: "`W^u(p_a)` and `W^s(p_a)` have a quadratic
tangency that unfolds with non-zero speed". -/
structure Family (J : Set ℝ) (Q : Set (ℝ × ℝ)) (Tang : ℝ → Prop) : Prop where
  /-- `J` is an open interval; only the openness is used. -/
  open_J : IsOpen J
  /-- "So we can reduce `J` such that for all `a ∈ J` ... `F_a(Q) ⊂ int Q`." -/
  trapping : ∀ a ∈ J, MapsTo (henon a) Q (interior Q)
  /-- Proposition 10.4 (label `pr:homo`): the set of parameters with such a tangency is dense in
  `J`. -/
  homo : J ⊆ closure {a ∈ J | Tang a}
  /-- Sinks near a tangency, by the renormalization near a quadratic homoclinic tangency of a
  dissipative saddle (Gonchenko, Shilnikov and Turaev, Lemma 1; Palis and Takens, Section 3.4;
  Berger, Theorem 1.4). "For large `n` there is a parameter close to `a₁` for which `F_a` has a
  sink. When `n → ∞` these parameters tend to `a₁`, and the sinks have a point that converges to the
  point of tangency. This point is not periodic, so the periods of the sinks tend to infinity." The
  point of tangency `τ` is in `int Q`. -/
  sinks_near_tangency : ∀ a₁ ∈ J, Tang a₁ →
    ∃ τ ∈ interior Q, ∃ (α : ℕ → ℝ) (q : ℕ → ℝ × ℝ) (n : ℕ → ℕ),
    Tendsto α atTop (𝓝 a₁) ∧ Tendsto q atTop (𝓝 τ) ∧ Tendsto n atTop atTop ∧
      ∀ i, IsSink (α i) (n i) (q i)

variable {J : Set ℝ} {Q : Set (ℝ × ℝ)} {Tang : ℝ → Prop}

/-- "Let `S_k` be the set of `a ∈ J` for which `F_a` has at least `k` sinks in `Q`." -/
def S (J : Set ℝ) (Q : Set (ℝ × ℝ)) (k : ℕ) : Set ℝ := {a ∈ J | (k : ℕ∞) ≤ (sinkOrbits Q a).encard}

/-- A sink in `Q` is in the interior of `Q`, because `F_a(Q) ⊂ int Q`. -/
lemma mem_interior_of_sink {a : ℝ} (hQ : MapsTo (henon a) Q (interior Q)) {n : ℕ} {q : ℝ × ℝ}
    (h : IsSink a n q) (hq : q ∈ Q) : q ∈ interior Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.pos
  have h1 : MapsTo (henon a)^[m] Q Q := (hQ.mono_right interior_subset).iterate m
  have h2 := hQ (h1 hq)
  rwa [← iterate_succ_apply' (henon a), h.fixed] at h2

/-- "The set `S_k` is open, because sinks persist." -/
theorem isOpen_S (H : Family J Q Tang) (k : ℕ) : IsOpen (S J Q k) := by
  rw [isOpen_iff_mem_nhds]
  rintro a₀ ⟨ha, hk⟩
  obtain ⟨n, q, hs⟩ := exists_sys hk
  filter_upwards [H.open_J.mem_nhds ha, hs.persist fun i =>
    mem_interior_of_sink (H.trapping a₀ ha) (hs.sink i) (hs.mem i)] with a h1 h2
  obtain ⟨q', h3⟩ := h2
  exact ⟨h1, h3.le_encard⟩

/-- "We show by induction that it is dense in `J`." -/
theorem dense_S (H : Family J Q Tang) (k : ℕ) : J ⊆ closure (S J Q k) := by
  induction k with
  | zero => exact subset_closure.trans (closure_mono fun a ha => ⟨ha, by simp⟩)
  | succ k ih =>
    intro a₀ ha₀
    rw [_root_.mem_closure_iff]
    intro U hU haU
    -- "By induction there is an open interval on which there are `k - 1` sinks"
    obtain ⟨a₁, h1, h2, h3⟩ := _root_.mem_closure_iff.1 (ih ha₀) U hU haU
    obtain ⟨n, q, hs⟩ := exists_sys h3
    have hev := hs.persist fun i =>
      mem_interior_of_sink (H.trapping a₁ h2) (hs.sink i) (hs.mem i)
    obtain ⟨U', hU'1, hU'2, hU'3⟩ := _root_.eventually_nhds_iff.1
      (hev.and ((hU.eventually_mem h1).and (H.open_J.eventually_mem h2)))
    -- "By Proposition `pr:homo` and the preceding paragraph there is `a` for which `F_a` has a
    -- sink of larger period"
    obtain ⟨a₂, h4, h5, h6⟩ := _root_.mem_closure_iff.1 (H.homo h2) U' hU'2 hU'3
    obtain ⟨τ, hτ, α, p, N, hα, hp, hN, hsink⟩ := H.sinks_near_tangency a₂ h5 h6
    have e1 := hα.eventually (hU'2.mem_nhds h4)
    have e2 := hp.eventually (isOpen_interior.mem_nhds hτ)
    have e3 := hN.eventually (eventually_gt_atTop (Finset.univ.sup n))
    obtain ⟨i, h7, h8, h9⟩ := (e1.and (e2.and e3)).exists
    obtain ⟨⟨q', hs'⟩, h10, h11⟩ := hU'1 _ h7
    refine ⟨α i, h10, h11, ?_⟩
    have hlt : ∀ j, n j < N i := fun j =>
      (Finset.le_sup (f := n) (Finset.mem_univ j)).trans_lt h9
    -- the new sink is different from the others, because its period is larger
    have hper : ∀ j, ∀ m, (henon (α i))^[m] (q' j) ≠ p i := by
      intro j m hm
      have h12 := minimalPeriod_apply_iterate (f := henon (α i)) (x := q' j)
        (mem_periodicPts.2 ⟨n j, (hs'.sink j).pos, (hs'.sink j).fixed⟩) m
      rw [hm, (hsink i).period, (hs'.sink j).period] at h12
      exact absurd h12 (hlt j).ne'
    have hnew : Sys Q (α i) (Fin.cons (N i) n : Fin (k + 1) → ℕ)
        (Fin.cons (p i) q' : Fin (k + 1) → ℝ × ℝ) := by
      refine ⟨fun j => ?_, fun j => ?_, fun j l => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hsink i
        · simpa using hs'.sink j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa using interior_subset h8
        · simpa using hs'.mem j
      · refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) l
        · intro h; exact absurd rfl h
        · intro _ m _ hm
          simp only [Fin.cons_zero, Fin.cons_succ] at hm
          have h12 := minimalPeriod_apply_iterate (f := henon (α i)) (x := p i)
            (mem_periodicPts.2 ⟨N i, (hsink i).pos, (hsink i).fixed⟩) m
          rw [hm, (hsink i).period, (hs'.sink l).period] at h12
          exact absurd h12 (hlt l).ne
        · intro _ m _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hper j m
        · intro h13 m hm
          simp only [Fin.cons_succ] at hm ⊢
          exact hs'.ne j l (fun h14 => h13 (by rw [h14])) m hm
    exact hnew.le_encard

/-- **Theorem 1.2** (label `th:main`), (3). "The set of `a ∈ J` for which `F_a` has a sink in `Q` is
open and dense in `J`." -/
theorem sink_open_dense (H : Family J Q Tang) :
    IsOpen {a ∈ J | (sinkOrbits Q a).Nonempty} ∧
      J ⊆ closure {a ∈ J | (sinkOrbits Q a).Nonempty} := by
  have e : {a ∈ J | (sinkOrbits Q a).Nonempty} = S J Q 1 := by
    ext a
    simp only [S, mem_ofPred_eq, Nat.cast_one, one_le_encard_iff_nonempty]
  rw [e]
  exact ⟨isOpen_S H 1, dense_S H 1⟩

/-- **Theorem 1.2** (label `th:main`), (4). "For a residual set of `a ∈ J` the map `F_a` has
infinitely many sinks in `Q`." The set is residual in the space `J`. -/
theorem residual_infinite (H : Family J Q Tang) :
    {a : J | (sinkOrbits Q a).Infinite} ∈ residual J := by
  have e : {a : J | (sinkOrbits Q a).Infinite} = ⋂ k : ℕ, (Subtype.val ⁻¹' S J Q k : Set J) := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, S]
    constructor
    · intro h k
      exact ⟨a.property, by rw [h.encard_eq]; exact le_top⟩
    · intro h
      rw [← encard_eq_top_iff, ENat.eq_top_iff_forall_ge]
      exact fun k => (h k).2
  rw [e, countable_iInter_mem]
  intro k
  refine residual_of_dense_open ((isOpen_S H k).preimage continuous_subtypeVal) ?_
  intro a
  rw [_root_.mem_closure_iff]
  intro U hU haU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨b, h1, h2⟩ := _root_.mem_closure_iff.1 (dense_S H k a.property) V hV haU
  exact ⟨⟨b, h2.1⟩, h1, h2⟩

end HenonNewhouse.Sinks
