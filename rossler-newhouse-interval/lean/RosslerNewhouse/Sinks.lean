import Mathlib

/-!
# Open dense sets of parameters with sinks: Theorem `th:main`, parts (3) and (4)

This file is the subsection "Proof of Theorem `th:main`" for a family `P_c` of maps of a normed
space `E`, with a parameter interval `J` and a trapping region `Q`. In the paper `E` is the plane
and `Q = 𝒯`. The hypotheses are in the structure `Family`:

* `smooth`, `trapping`: the fact (F1);
* `homo`: Proposition `pr:homo`; `renorm`: Lemma `le:renorm`.

"The set `S_k` is open, because sinks persist" is proved here: `persist` (contraction principle),
`Sys.persist` (several sinks, with constant periods) and `isOpen_S`. The conclusions are `dense_S`
(the induction on `k`), `sink_open_dense` (part (3)) and `residual_infinite` (part (4)). An
example of the hypotheses is `family_consistent`.
-/

open Set Filter Topology Function Metric

namespace RosslerNewhouse.Sinks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point `q` is on a sink of `f` of period `n`: "a periodic orbit of `P` whose multipliers have
modulus less than 1". Here `n` is the minimal period, and some power of the derivative `Df^n(q)`
has norm less than 1; this says that the eigenvalues of `Df^n(q)` have modulus less than 1. -/
structure IsSink (f : E → E) (n : ℕ) (q : E) : Prop where
  /-- The period is positive. -/
  pos : 0 < n
  /-- `n` is the minimal period. -/
  period : minimalPeriod f q = n
  /-- The orbit is attracting. -/
  attracting : ∃ m, ‖(fderiv ℝ f^[n] q) ^ m‖ < 1

lemma IsSink.fixed {f : E → E} {n : ℕ} {q : E} (h : IsSink f n q) : f^[n] q = q := by
  have := iterate_minimalPeriod (f := f) (x := q)
  rwa [h.period] at this

lemma fderiv_iter_mul {f : E → E} {n : ℕ} {q : E} (hd : DifferentiableAt ℝ f^[n] q)
    (hq : f^[n] q = q) (m : ℕ) : fderiv ℝ f^[n * m] q = (fderiv ℝ f^[n] q) ^ m := by
  rw [iterate_mul]
  exact (hd.hasFDerivAt.iterate hq m).fderiv

/-- If `f^n` fixes `x` and a power of `Df^n(x)` has norm less than 1, then `x` is on a sink of
`f`. Its period divides `n`. -/
theorem IsSink.of_iterate {f : E → E} {n : ℕ} {x : E} (hn : 0 < n) (hfix : f^[n] x = x)
    (hd : ∀ k, DifferentiableAt ℝ f^[k] x) (h : ∃ m, ‖(fderiv ℝ f^[n] x) ^ m‖ < 1) :
    IsSink f (minimalPeriod f x) x := by
  have hper : IsPeriodicPt f n x := hfix
  obtain ⟨j, hj⟩ := hper.minimalPeriod_dvd
  obtain ⟨m, hm⟩ := h
  refine ⟨hper.minimalPeriod_pos hn, rfl, j * m, ?_⟩
  rw [pow_mul, ← fderiv_iter_mul (hd _) iterate_minimalPeriod, ← hj]
  exact hm

/-- "This is a sink of `f_μ`, and hence its orbit under `P_c` is a sink of `P_c`", where
`f_μ = P_c²`. The period does not become smaller. -/
theorem IsSink.of_sq {f : E → E} {n : ℕ} {x : E} (h : IsSink f^[2] n x)
    (hd : ∀ k, DifferentiableAt ℝ f^[k] x) : IsSink f (minimalPeriod f x) x ∧
      n ≤ minimalPeriod f x := by
  have e : ∀ k, (f^[2])^[k] = f^[2 * k] := fun k => (iterate_mul f 2 k).symm
  have hfix : f^[2 * n] x = x := by rw [← e]; exact h.fixed
  have h1 : IsSink f (minimalPeriod f x) x := by
    refine IsSink.of_iterate (n := 2 * n) (by have := h.pos; omega) hfix hd ?_
    rw [← e]
    exact h.attracting
  refine ⟨h1, ?_⟩
  have h2 : IsPeriodicPt f^[2] (minimalPeriod f x) x := by
    change (f^[2])^[minimalPeriod f x] x = x
    rw [e, mul_comm, iterate_mul]
    exact iterate_fixed iterate_minimalPeriod 2
  rw [← h.period]
  exact h2.minimalPeriod_le h1.pos

/-! ### The family -/

/-- The situation of the proof of parts (3) and (4). `Tang c` stands for the statement of
Proposition `pr:homo` at the parameter `c`: "`W^s(p_c)` and `W^u(p_c)` have a quadratic tangency
that unfolds with non-zero speed". -/
structure Family (P : ℝ → E → E) (J : Set ℝ) (Q : Set E) (Tang : ℝ → Prop) : Prop where
  /-- `J` is an open interval; only the openness is used. -/
  open_J : IsOpen J
  /-- (F1): "`P` is defined and smooth on a neighbourhood of `𝒯`". It is a smooth function of `c`
  too; the class `C¹` is enough. -/
  smooth : ContDiffOn ℝ 1 (fun p : ℝ × E => P p.1 p.2) (J ×ˢ interior Q)
  /-- (F1): "`P(𝒯) ⊂ int 𝒯`", for all `c ∈ J` by Proposition `pr:open`. -/
  trapping : ∀ c ∈ J, MapsTo (P c) Q (interior Q)
  /-- Proposition `pr:homo`: the set of the parameters with such a tangency is dense in `J`. -/
  homo : J ⊆ closure {c ∈ J | Tang c}
  /-- Lemma `le:renorm`: "Let `c_* ∈ J` be a parameter as in Proposition `pr:homo`. Every
  neighbourhood of `c_*` contains, for every `k₀`, a parameter `c` for which `P_c` has a sink in
  `𝒯` of period larger than `k₀`." -/
  renorm : ∀ c₁ ∈ J, Tang c₁ → ∀ U ∈ 𝓝 c₁, ∀ k₀ : ℕ, ∃ c ∈ U, ∃ n, k₀ < n ∧ ∃ q ∈ Q,
    IsSink (P c) n q

variable {P : ℝ → E → E} {J : Set ℝ} {Q : Set E} {Tang : ℝ → Prop}

/-! ### Dependence on the parameter -/

/-- Two continuous functions with different values at a point have different values near this
point. -/
lemma eventually_ne_of_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {g h : X → Y} {x : X} (hg : ContinuousAt g x) (hh : ContinuousAt h x) (hne : g x ≠ h x) :
    ∀ᶠ y in 𝓝 x, g y ≠ h y :=
  (hg.ne_iff_eventually_ne hh).1 hne

lemma Family.open_dom (H : Family P J Q Tang) : IsOpen (J ×ˢ interior Q) :=
  H.open_J.prod isOpen_interior

lemma Family.mapsTo_iter (H : Family P J Q Tang) {c : ℝ} (hc : c ∈ J) (N : ℕ) :
    MapsTo (P c)^[N] (interior Q) (interior Q) :=
  ((H.trapping c hc).mono_left interior_subset).iterate N

lemma Family.contDiffOn_iter (H : Family P J Q Tang) (N : ℕ) :
    ContDiffOn ℝ 1 (fun p : ℝ × E => (P p.1)^[N] p.2) (J ×ˢ interior Q) := by
  induction N with
  | zero => simpa using contDiffOn_snd
  | succ N ih =>
    simp only [iterate_succ_apply']
    exact H.smooth.comp (contDiffOn_fst.prodMk ih) fun p hp => ⟨hp.1, H.mapsTo_iter hp.1 N hp.2⟩

lemma Family.continuousAt_iter (H : Family P J Q Tang) (N : ℕ) {a : ℝ} {x : E} (ha : a ∈ J)
    (hx : x ∈ interior Q) : ContinuousAt (fun p : ℝ × E => (P p.1)^[N] p.2) (a, x) :=
  (H.contDiffOn_iter N).continuousOn.continuousAt
    (H.open_dom.mem_nhds (Set.mk_mem_prod ha hx))

lemma Family.hasFDerivAt_iter (H : Family P J Q Tang) (N : ℕ) {a : ℝ} {x : E} (ha : a ∈ J)
    (hx : x ∈ interior Q) : HasFDerivAt (P a)^[N]
      ((fderiv ℝ (fun p : ℝ × E => (P p.1)^[N] p.2) (a, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have h1 := (((H.contDiffOn_iter N).differentiableOn (by norm_num)).differentiableAt
    (H.open_dom.mem_nhds (Set.mk_mem_prod ha hx))).hasFDerivAt
  exact h1.comp x (hasFDerivAt_prodMk_right a x)

lemma Family.continuousAt_fderiv_iter (H : Family P J Q Tang) (N : ℕ) {a : ℝ} {x : E}
    (ha : a ∈ J) (hx : x ∈ interior Q) :
    ContinuousAt (fun p : ℝ × E => fderiv ℝ (P p.1)^[N] p.2) (a, x) := by
  have h1 : ContinuousAt (fun p => (fderiv ℝ (fun p : ℝ × E => (P p.1)^[N] p.2) p).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) (a, x) :=
    (((H.contDiffOn_iter N).continuousOn_fderiv_of_isOpen H.open_dom (by norm_num)).continuousAt
      (H.open_dom.mem_nhds (Set.mk_mem_prod ha hx))).clm_comp continuousAt_const
  refine h1.congr ?_
  filter_upwards [H.open_dom.mem_nhds (Set.mk_mem_prod ha hx)] with p hp
  exact (H.hasFDerivAt_iter N hp.1 hp.2).fderiv.symm

/-! ### Persistence of sinks -/

/-- **Sinks persist.** If `q` is on a sink of period `n` of `P_{a₀}` and `V` is a neighbourhood of
`q`, then for all `a` close to `a₀` the map `P_a` has a sink of period `n` with a point in `V`. -/
theorem persist [CompleteSpace E] (H : Family P J Q Tang) {a₀ : ℝ} (ha₀ : a₀ ∈ J) {n : ℕ} {q : E}
    (hqQ : q ∈ interior Q) (h : IsSink (P a₀) n q) {V : Set E} (hV : V ∈ 𝓝 q) :
    ∀ᶠ a in 𝓝 a₀, ∃ q' ∈ V, IsSink (P a) n q' := by
  obtain ⟨m, hm⟩ := h.attracting
  rw [← fderiv_iter_mul (H.hasFDerivAt_iter n ha₀ hqQ).differentiableAt h.fixed] at hm
  obtain ⟨c, hc1, hc2⟩ := exists_between hm
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc1.le
  -- conditions near `(a₀, q)`
  have e0 : ∀ᶠ p : ℝ × E in 𝓝 (a₀, q), p ∈ J ×ˢ interior Q := H.open_dom.mem_nhds ⟨ha₀, hqQ⟩
  have e1 : ∀ᶠ p : ℝ × E in 𝓝 (a₀, q), ‖fderiv ℝ (P p.1)^[n * m] p.2‖ < c :=
    (H.continuousAt_fderiv_iter (n * m) ha₀ hqQ).norm.eventually_lt continuousAt_const hc1
  have e2 : ∀ᶠ p : ℝ × E in 𝓝 (a₀, q), p.2 ∈ V := continuous_snd.continuousAt hV
  have e3 : ∀ᶠ p : ℝ × E in 𝓝 (a₀, q), ∀ d ∈ Finset.Ioo 0 n, (P p.1)^[d] p.2 ≠ p.2 := by
    rw [eventually_all_finset]
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_Ioo.1 hd
    refine eventually_ne_of_ne (H.continuousAt_iter d ha₀ hqQ) continuousAt_snd ?_
    intro h1
    have := IsPeriodicPt.minimalPeriod_le hd1 (show IsPeriodicPt (P a₀) d q from h1)
    rw [h.period] at this
    omega
  obtain ⟨ε, hε, K⟩ := Metric.eventually_nhds_iff.1 (e0.and (e1.and (e2.and e3)))
  have K' : ∀ a x, dist a a₀ < ε → dist x q < ε → (a, x) ∈ J ×ˢ interior Q ∧
      ‖fderiv ℝ (P a)^[n * m] x‖ < c ∧ x ∈ V ∧
      ∀ d ∈ Finset.Ioo 0 n, (P a)^[d] x ≠ x := fun a x h1 h2 =>
    K (y := (a, x)) (by rw [Prod.dist_eq]; exact max_lt h1 h2)
  -- `P_a^n` maps a smaller ball into the ball of radius `ε/2`
  have e4 : ∀ᶠ p : ℝ × E in 𝓝 (a₀, q), dist ((P p.1)^[n] p.2) q < ε / 2 := by
    refine ((H.continuousAt_iter n ha₀ hqQ).dist continuousAt_const).eventually_lt
      continuousAt_const ?_
    simp only [h.fixed, dist_self]
    positivity
  obtain ⟨ε', hε', H4⟩ := Metric.eventually_nhds_iff.1 e4
  set r := min (ε / 2) (ε' / 2) with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hrε' : r < ε' := (min_le_right _ _).trans_lt (by linarith)
  -- `P_a^{nm}(q)` is close to `q`
  have e5 : ∀ᶠ a in 𝓝 a₀, dist ((P a)^[n * m] q) q < (1 - c) * r := by
    have h1 : ContinuousAt (fun a : ℝ => (P a)^[n * m] q) a₀ :=
      ContinuousAt.comp (f := fun a : ℝ => (a, q)) (g := fun p : ℝ × E => (P p.1)^[n * m] p.2)
        (H.continuousAt_iter (n * m) ha₀ hqQ) (by fun_prop)
    refine (h1.dist continuousAt_const).eventually_lt continuousAt_const ?_
    have h2 : (P a₀)^[n * m] q = q := by rw [iterate_mul, iterate_fixed h.fixed]
    simp only [h2, dist_self]
    exact mul_pos (by linarith) hr0
  filter_upwards [e5, Metric.ball_mem_nhds a₀ hε, Metric.ball_mem_nhds a₀ hε'] with a h5 h6 h7
  rw [mem_ball] at h6 h7
  have haJ : a ∈ J := (K' a q h6 (by rw [dist_self]; exact hε)).1.1
  set g := (P a)^[n * m] with hg
  have hin : ∀ x ∈ closedBall q (ε / 2), dist x q < ε := fun x hx => by
    rw [mem_closedBall] at hx; linarith
  -- `g` is a contraction of the ball of radius `ε/2`
  have hlip : ∀ x ∈ closedBall q (ε / 2), ∀ y ∈ closedBall q (ε / 2), dist (g x) (g y) ≤
      c * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_closedBall q (ε / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
      (fun z hz => (H.hasFDerivAt_iter (n * m) haJ
        (K' a z h6 (hin z hz)).1.2).differentiableAt) (fun z hz => ?_) hy hx
    exact (K' a z h6 (hin z hz)).2.1.le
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
  obtain ⟨k0, k1, k2, k3⟩ := K' a q' h6 hq'ε
  -- `P_a^n(q') = q'`
  have hfix : (P a)^[n] q' = q' := by
    have h8 : (P a)^[n] q' ∈ closedBall q (ε / 2) :=
      mem_closedBall.2 (H4 (y := (a, q')) (by
        rw [Prod.dist_eq]
        exact max_lt h7 ((mem_closedBall.1 hq'1).trans_lt hrε'))).le
    have h9 : g ((P a)^[n] q') = (P a)^[n] q' := by
      rw [hg, ← iterate_add_apply, add_comm, iterate_add_apply, ← hg, hq'2.eq]
    have h10 := hlip _ h8 _ (hsub hq'1)
    rw [h9, hq'2.eq] at h10
    have h11 := dist_nonneg (x := (P a)^[n] q') (y := q')
    have h12 : dist ((P a)^[n] q') q' = 0 := by nlinarith
    exact dist_eq_zero.1 h12
  refine ⟨q', k2, h.pos, ?_, m, ?_⟩
  · have hper : IsPeriodicPt (P a) n q' := hfix
    have h8 := hper.minimalPeriod_le h.pos
    have h9 := hper.minimalPeriod_pos h.pos
    by_contra h10
    exact k3 _ (Finset.mem_Ioo.2 ⟨h9, lt_of_le_of_ne h8 h10⟩) (iterate_minimalPeriod)
  · rw [← fderiv_iter_mul (H.hasFDerivAt_iter n haJ k0.2).differentiableAt hfix]
    exact k1.trans hc2

/-! ### Several sinks -/

/-- The orbit of `q` under `P_a`. -/
def orb (P : ℝ → E → E) (a : ℝ) (q : E) : Set E := range fun m : ℕ => (P a)^[m] q

/-- The sinks of `P_a` in `Q`, as a set of orbits. -/
def sinkOrbits (P : ℝ → E → E) (Q : Set E) (a : ℝ) : Set (Set E) :=
  {O | ∃ n, ∃ q ∈ Q, IsSink (P a) n q ∧ O = orb P a q}

/-- `k` sinks of `P_a` in `Q`, with periods `n i` and different orbits. -/
structure Sys (P : ℝ → E → E) (Q : Set E) (a : ℝ) {k : ℕ} (n : Fin k → ℕ)
    (q : Fin k → E) : Prop where
  /-- Each `q i` is on a sink. -/
  sink : ∀ i, IsSink (P a) (n i) (q i)
  /-- The sinks are in `Q`. -/
  mem : ∀ i, q i ∈ Q
  /-- The orbits are different. -/
  ne : ∀ i j, i ≠ j → ∀ m < n i, (P a)^[m] (q i) ≠ q j

lemma Sys.le_encard {a : ℝ} {k : ℕ} {n : Fin k → ℕ} {q : Fin k → E}
    (h : Sys P Q a n q) : (k : ℕ∞) ≤ (sinkOrbits P Q a).encard := by
  have hinj : Injective fun i => orb P a (q i) := by
    intro i j hij
    by_contra hne
    have h1 : q j ∈ orb P a (q i) := by
      simp only at hij
      rw [hij]
      exact ⟨0, rfl⟩
    obtain ⟨m, hm⟩ := h1
    refine h.ne i j hne (m % n i) (Nat.mod_lt _ (h.sink i).pos) ?_
    rw [← (h.sink i).period, iterate_mod_minimalPeriod_eq]
    exact hm
  have h1 : (range fun i => orb P a (q i)).encard = k := by
    rw [hinj.encard_range]; simp
  rw [← h1]
  refine encard_le_encard ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨n i, q i, h.mem i, h.sink i, rfl⟩

lemma exists_sys {a : ℝ} {k : ℕ} (h : (k : ℕ∞) ≤ (sinkOrbits P Q a).encard) :
    ∃ (n : Fin k → ℕ) (q : Fin k → E), Sys P Q a n q := by
  obtain ⟨t, ht, htk⟩ := exists_subset_encard_eq h
  have hfin : t.Finite := finite_of_encard_eq_coe htk
  have hcard : Nat.card t = k := by
    rw [Nat.card_coe_set_eq, ncard, htk]; simp
  have := hfin.to_subtype
  let e := Finite.equivFinOfCardEq hcard
  choose n q hq hs hO using fun i : Fin k => ht (e.symm i).property
  refine ⟨n, q, hs, hq, fun i j hij m _ hm => hij ?_⟩
  -- two sinks with a common point have the same orbit
  have h1 : orb P a (q i) = orb P a (q j) := by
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
  have h2 : (e.symm i : Set E) = e.symm j := by rw [hO i, hO j, h1]
  exact e.symm.injective (Subtype.ext h2)

/-- `k` sinks with constant periods persist: "there are `k - 1` sinks that depend continuously on
`c`, with constant periods". The parameter `c` is called `a` here. -/
lemma Sys.persist [CompleteSpace E] (H : Family P J Q Tang) {a₀ : ℝ} (ha₀ : a₀ ∈ J)
    {k : ℕ} {n : Fin k → ℕ} {q : Fin k → E}
    (h : Sys P Q a₀ n q) (hQ : ∀ i, q i ∈ interior Q) :
    ∀ᶠ a in 𝓝 a₀, ∃ q' : Fin k → E, Sys P Q a n q' := by
  -- a uniform size `ε` for the condition that the orbits are different
  have key : ∀ i j, i ≠ j → ∀ m ∈ Finset.range (n i), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a x y,
      dist a a₀ < ε → dist x (q i) < ε → dist y (q j) < ε → (P a)^[m] x ≠ y := by
    intro i j hij m hm
    have hc : ContinuousAt (fun p : (ℝ × E) × E => (P p.1.1)^[m] p.1.2) ((a₀, q i), q j) :=
      ContinuousAt.comp (f := fun p : (ℝ × E) × E => p.1)
        (g := fun p : ℝ × E => (P p.1)^[m] p.2) (H.continuousAt_iter m ha₀ (hQ i)) continuousAt_fst
    have h1 : ∀ᶠ p : (ℝ × E) × E in 𝓝 ((a₀, q i), q j),
        (P p.1.1)^[m] p.1.2 ≠ p.2 :=
      eventually_ne_of_ne hc continuousAt_snd (h.ne i j hij m (Finset.mem_range.1 hm))
    obtain ⟨δ, hδ, K⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε a x y ha hx hy
    refine K (y := ((a, x), y)) ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt (ha.trans hε.2) (hx.trans hε.2)) (hy.trans hε.2)
  have key' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ m ∈ Finset.range (n i), ∀ a x y,
      dist a a₀ < ε → dist x (q i) < ε → dist y (q j) < ε → (P a)^[m] x ≠ y := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun ε h1 => absurd hij h1
    · have := (eventually_all_finset (Finset.range (n i))).2 fun m hm => key i j hij m hm
      filter_upwards [this] with ε h1 _ using h1
  obtain ⟨ε, h1, hε⟩ := (key'.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have h2 : ∀ᶠ a in 𝓝 a₀, ∀ i, ∃ q' ∈ interior Q ∩ ball (q i) ε, IsSink (P a) (n i) q' := by
    rw [eventually_all]
    intro i
    exact Sinks.persist H ha₀ (hQ i) (h.sink i)
      (inter_mem (isOpen_interior.mem_nhds (hQ i)) (ball_mem_nhds _ hε))
  filter_upwards [h2, ball_mem_nhds a₀ hε] with a h3 h4
  choose q' h5 h6 using h3
  refine ⟨q', h6, fun i => interior_subset (h5 i).1, fun i j hij m hm => ?_⟩
  exact h1 i j hij m (Finset.mem_range.2 hm) a _ _ h4 (h5 i).2 (h5 j).2

/-- "Let `S_k` be the set of `c ∈ J` for which `P_c` has at least `k` sinks in `𝒯`." -/
def S (P : ℝ → E → E) (J : Set ℝ) (Q : Set E) (k : ℕ) : Set ℝ :=
  {a ∈ J | (k : ℕ∞) ≤ (sinkOrbits P Q a).encard}

/-- A sink in `Q` is in the interior of `Q`, because `P_c(Q) ⊂ int Q`. -/
lemma mem_interior_of_sink {a : ℝ} (hQ : MapsTo (P a) Q (interior Q)) {n : ℕ} {q : E}
    (h : IsSink (P a) n q) (hq : q ∈ Q) : q ∈ interior Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.pos
  have h1 : MapsTo (P a)^[m] Q Q := (hQ.mono_right interior_subset).iterate m
  have h2 := hQ (h1 hq)
  rwa [← iterate_succ_apply' (P a), h.fixed] at h2

/-- "The set `S_k` is open, because sinks persist." -/
theorem isOpen_S [CompleteSpace E] (H : Family P J Q Tang) (k : ℕ) : IsOpen (S P J Q k) := by
  rw [isOpen_iff_mem_nhds]
  rintro a₀ ⟨ha, hk⟩
  obtain ⟨n, q, hs⟩ := exists_sys hk
  filter_upwards [H.open_J.mem_nhds ha, hs.persist H ha fun i =>
    mem_interior_of_sink (H.trapping a₀ ha) (hs.sink i) (hs.mem i)] with a h1 h2
  obtain ⟨q', h3⟩ := h2
  exact ⟨h1, h3.le_encard⟩

/-- "We show by induction that it is dense in `J`; for `k = 0` there is nothing to prove. Let
`k ≥ 1`, and let `J' ⊂ J` be an open interval. By induction there is an open interval `J'' ⊂ J'`
on which there are `k - 1` sinks that depend continuously on `c`, with constant periods. By
Proposition `pr:homo` and Lemma `le:renorm` there is `c ∈ J''` for which `P_c` has a sink of
larger period. So `J''` meets `S_k`." -/
theorem dense_S [CompleteSpace E] (H : Family P J Q Tang) (k : ℕ) :
    J ⊆ closure (S P J Q k) := by
  induction k with
  | zero => exact subset_closure.trans (closure_mono fun a ha => ⟨ha, by simp⟩)
  | succ k ih =>
    intro a₀ ha₀
    rw [_root_.mem_closure_iff]
    intro U hU haU
    obtain ⟨a₁, h1, h2, h3⟩ := _root_.mem_closure_iff.1 (ih ha₀) U hU haU
    obtain ⟨n, q, hs⟩ := exists_sys h3
    have hev := hs.persist H h2 fun i =>
      mem_interior_of_sink (H.trapping a₁ h2) (hs.sink i) (hs.mem i)
    -- `U'` is the interval `J''`
    obtain ⟨U', hU'1, hU'2, hU'3⟩ := _root_.eventually_nhds_iff.1
      (hev.and ((hU.eventually_mem h1).and (H.open_J.eventually_mem h2)))
    obtain ⟨a₂, h4, h5, h6⟩ := _root_.mem_closure_iff.1 (H.homo h2) U' hU'2 hU'3
    obtain ⟨c, h7, N, h9, x, h8, hsink⟩ := H.renorm a₂ h5 h6 U' (hU'2.mem_nhds h4)
      (Finset.univ.sup n)
    obtain ⟨⟨q', hs'⟩, h10, h11⟩ := hU'1 _ h7
    refine ⟨c, h10, h11, ?_⟩
    have hlt : ∀ j, n j < N := fun j =>
      (Finset.le_sup (f := n) (Finset.mem_univ j)).trans_lt h9
    -- the new sink is different from the others, because its period is larger
    have hper : ∀ j, ∀ m, (P c)^[m] (q' j) ≠ x := by
      intro j m hm
      have h12 := minimalPeriod_apply_iterate (f := P c) (x := q' j)
        (mem_periodicPts.2 ⟨n j, (hs'.sink j).pos, (hs'.sink j).fixed⟩) m
      rw [hm, hsink.period, (hs'.sink j).period] at h12
      exact absurd h12 (hlt j).ne'
    have hnew : Sys P Q c (Fin.cons N n : Fin (k + 1) → ℕ)
        (Fin.cons x q' : Fin (k + 1) → E) := by
      refine ⟨fun j => ?_, fun j => ?_, fun j l => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hsink
        · simpa using hs'.sink j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa using h8
        · simpa using hs'.mem j
      · refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) l
        · intro h; exact absurd rfl h
        · intro _ m _ hm
          simp only [Fin.cons_zero, Fin.cons_succ] at hm
          have h12 := minimalPeriod_apply_iterate (f := P c) (x := x)
            (mem_periodicPts.2 ⟨N, hsink.pos, hsink.fixed⟩) m
          rw [hm, hsink.period, (hs'.sink l).period] at h12
          exact absurd h12 (hlt l).ne
        · intro _ m _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hper j m
        · intro h13 m hm
          simp only [Fin.cons_succ] at hm ⊢
          exact hs'.ne j l (fun h14 => h13 (by rw [h14])) m hm
    exact hnew.le_encard

/-- **Theorem `th:main`**, (3). "The set of `c ∈ J` for which `P_c` has a sink in `𝒯` is
open and dense in `J`." -/
theorem sink_open_dense [CompleteSpace E] (H : Family P J Q Tang) :
    IsOpen {a ∈ J | (sinkOrbits P Q a).Nonempty} ∧
      J ⊆ closure {a ∈ J | (sinkOrbits P Q a).Nonempty} := by
  have e : {a ∈ J | (sinkOrbits P Q a).Nonempty} = S P J Q 1 := by
    ext a
    simp only [S, mem_ofPred_eq, Nat.cast_one, one_le_encard_iff_nonempty]
  rw [e]
  exact ⟨isOpen_S H 1, dense_S H 1⟩

/-- **Theorem `th:main`**, (4). "For a residual set of `c ∈ J` the map `P_c` has
infinitely many sinks in `𝒯`." The set is residual in the space `J`. -/
theorem residual_infinite [CompleteSpace E] (H : Family P J Q Tang) :
    {a : J | (sinkOrbits P Q a).Infinite} ∈ residual J := by
  have e : {a : J | (sinkOrbits P Q a).Infinite} =
      ⋂ k : ℕ, (Subtype.val ⁻¹' S P J Q k : Set J) := by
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

/-! ### An example of the hypotheses -/

/-- The union of the discs (for the maximum norm) of radius `1/3` around the integer points. -/
noncomputable def discs : Set (ℝ × ℝ) := ⋃ z : ℤ × ℤ, ball ((z.1 : ℝ), (z.2 : ℝ)) (1 / 3)

/-- A map of the plane that is constant on each disc: `(i, j) ↦ (i, (j + 1) mod i)`. -/
noncomputable def turn (x : ℝ × ℝ) : ℝ × ℝ :=
  ((round x.1 : ℤ), (((round x.2 + 1) % round x.1 : ℤ) : ℝ))

lemma round_eq_of_near {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 3) : round x = k := by
  rw [round_eq, Int.floor_eq_iff]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor <;> linarith

lemma turn_near {x : ℝ × ℝ} {z : ℤ × ℤ} (h : x ∈ ball ((z.1 : ℝ), (z.2 : ℝ)) (1 / 3)) :
    turn x = ((z.1 : ℝ), (((z.2 + 1) % z.1 : ℤ) : ℝ)) := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  rw [turn, round_eq_of_near h.1, round_eq_of_near h.2]

/-- The hypotheses `Family` are satisfied by an example: the map `turn` for every parameter. It
has a sink of each period `n ≥ 1`. -/
theorem family_consistent : Family (fun _ => turn) (Ioo 0 1) discs fun _ => True := by
  have ho : IsOpen discs := isOpen_iUnion fun _ => isOpen_ball
  have hint : ∀ i j : ℤ, ((i : ℝ), (j : ℝ)) ∈ discs := fun i j =>
    mem_iUnion.2 ⟨(i, j), mem_ball_self (by norm_num)⟩
  have hloc : ∀ x ∈ discs, ∃ y, ∀ᶠ x' in 𝓝 x, turn x' = y := by
    intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.1 hx
    exact ⟨_, Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun x' hx' => turn_near hx'⟩
  refine ⟨isOpen_Ioo, ?_, fun c _ x hx => ?_, fun c hc => subset_closure ⟨hc, trivial⟩, ?_⟩
  · rw [ho.interior_eq]
    rintro ⟨c, x⟩ ⟨-, hx⟩
    obtain ⟨y, hy⟩ := hloc x hx
    have h1 : (fun p : ℝ × (ℝ × ℝ) => turn p.2) =ᶠ[𝓝 (c, x)] fun _ => y :=
      (continuousAt_snd (p := (c, x))).tendsto.eventually hy
    exact ((contDiffAt_const (c := y)).congr_of_eventuallyEq h1).contDiffWithinAt
  · rw [ho.interior_eq]
    exact hint _ _
  · intro c₁ hc₁ _ U hU k₀
    -- the point `(n, 0)` with `n = k₀ + 1`
    set n := k₀ + 1 with hn
    have hit : ∀ i : ℕ, turn^[i] ((n : ℝ), 0) = ((n : ℝ), ((i % n : ℕ) : ℝ)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [iterate_succ_apply', ih]
        have h1 := turn_near (x := ((n : ℝ), ((i % n : ℕ) : ℝ))) (z := ((n : ℤ), ((i % n : ℕ) : ℤ)))
          (by push_cast; exact mem_ball_self (by norm_num))
        rw [h1]
        have h2 : (((i % n : ℕ) : ℤ) + 1) % (n : ℤ) = (((i + 1) % n : ℕ) : ℤ) := by
          push_cast; rw [Int.emod_add_emod]
        simp only [h2]
        push_cast
        rfl
    have hfix : turn^[n] ((n : ℝ), 0) = ((n : ℝ), 0) := by rw [hit, Nat.mod_self]; simp
    refine ⟨c₁, mem_of_mem_nhds hU, n, by omega, ((n : ℝ), 0), by simpa using hint n 0, by omega,
      ?_, 1, ?_⟩
    · refine le_antisymm (IsPeriodicPt.minimalPeriod_le (by omega) hfix) ?_
      have hp : 0 < minimalPeriod turn ((n : ℝ), (0 : ℝ)) :=
        IsPeriodicPt.minimalPeriod_pos (by omega) hfix
      have h1 := iterate_minimalPeriod (f := turn) (x := ((n : ℝ), (0 : ℝ)))
      rw [hit] at h1
      have h2 : minimalPeriod turn ((n : ℝ), (0 : ℝ)) % n = 0 := by
        have h3 := congrArg Prod.snd h1
        simp only at h3
        exact_mod_cast h3
      exact Nat.le_of_dvd hp (Nat.dvd_of_mod_eq_zero h2)
    · -- the derivative is `0`, because `turn` is locally constant
      obtain ⟨y, hy⟩ := hloc ((n : ℝ), 0) (by simpa using hint n 0)
      have h1 : ∀ᶠ x in 𝓝 ((n : ℝ), (0 : ℝ)), turn^[n] x = turn^[k₀] y := by
        filter_upwards [hy] with x hx
        rw [hn, iterate_succ_apply, hx]
      have h2 : HasFDerivAt turn^[n] (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) ((n : ℝ), 0) :=
        (hasFDerivAt_const (turn^[k₀] y) _).congr_of_eventuallyEq h1
      rw [h2.fderiv, pow_one, norm_zero]
      exact one_pos

end RosslerNewhouse.Sinks
