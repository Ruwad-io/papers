import RosslerNewhouse.Gap

/-!
# Holes are dense: Lemma `le:dense`

* `growth`, `growth_uniform`: Step 1, "`inf {|T_n^y(x)| : x ∈ γ \ 𝓑_n} → ∞`".
* `no_free_arc`: an open arc that meets no hole does not exist. This is the first sentence of the
  lemma (Steps 2 to 4). The paper uses that `γ \ 𝓑_n` has at most 7 components. Here it is even
  connected (`FreeArc.ordConnected`), so its length is at most `7.5/inf |T_n^y|`.
* `ends_dense`: "Every point of `K₁` is a limit of points of `K₁ ∩ W^s(p)`", from the first
  sentence.
-/

open Set Filter Topology MeasureTheory

namespace RosslerNewhouse.Dense

open Gap

/-! ### Growth of `T_n^y` along a free orbit -/

/-- The numbers `T n = |T_n^y(x)|` along the orbit of a point that is free forever. `Arr n` says
that the point arrives at the time `n`; `bad n` says that at the time `n` the point is at one of
the ages 1, 2, 3 of a passage of depth less than `1e-5`. -/
structure FreeOrbit (T : ℕ → ℝ) (Arr bad : ℕ → Prop) : Prop where
  /-- Between two consecutive arrivals `m < n`: "At the next arrival it is at least `43` times
  larger, by Lemma `le:pass`(d)." "At the exit it is at least `5e-4` times this value", and "In `l`
  steps outside `Z` after the exit it is multiplied by at least `0.135 · 1.15^l`, by (F4)". Here
  `l = n - m - j`, where `j ≤ 431` is the exit age. A first arrival
  `n` has no arrival before it; at that time the vector has been multiplied by at least `1e48`
  until the time `j₀ = 264`, up to a factor `2`, and then by at least `0.135 · 1.15^{n-264}` by
  (F4). -/
  arrival : ∀ n, Arr n → (264 < n ∧ 0.5e48 * (0.135 * 1.15 ^ (n - 264)) ≤ T n) ∨
    ∃ m < n, Arr m ∧ 43 * T m ≤ T n ∧
      (431 ≤ n - m → 5e-4 * (0.135 * 1.15 ^ (n - m - 431)) * T m ≤ T n)
  /-- At a time `n > j₀` that is not an arrival and not bad there is a last arrival `m < n`, with
  "During the passage it is at least `4e-39` times this value at the ages `≥ 4`, and at all ages if
  `t ≥ 1e-5`", and the growth outside `Z` after the exit; or no arrival took place before `n`. -/
  between : ∀ n, 264 < n → ¬ Arr n → ¬ bad n →
    0.5e48 * (0.135 * 1.15 ^ (n - 264)) ≤ T n ∨
    ∃ m < n, Arr m ∧ 4e-39 * T m ≤ T n ∧
      (431 ≤ n - m → 5e-4 * (0.135 * 1.15 ^ (n - m - 431)) * T m ≤ T n)

lemma pow_100 : (1.005 : ℝ) ^ 100 ≤ 1.65 := by norm_num

lemma pow_600 : (1.005 : ℝ) ^ 600 ≤ 43 := by
  calc (1.005 : ℝ) ^ 600 = (1.005 ^ 100) ^ 6 := by rw [← pow_mul]
    _ ≤ 1.65 ^ 6 := pow_le_pow_left₀ (by positivity) pow_100 6
    _ ≤ 43 := by norm_num

/-- A long time outside `Z` gives more than the rate `1.005`. -/
lemma rate_long {d : ℕ} (hd : 600 ≤ d) :
    (1.005 : ℝ) ^ d ≤ 5e-4 * (0.135 * 1.15 ^ (d - 431)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 600 + k - 431 = 169 + k by omega, pow_add, pow_add]
  have h1 : (1.005 : ℝ) ^ 600 ≤ 5e-4 * (0.135 * 1.15 ^ 169) :=
    pow_600.trans (by norm_num)
  have h2 : (1.005 : ℝ) ^ k ≤ 1.15 ^ k := by gcongr; norm_num
  calc (1.005 : ℝ) ^ 600 * 1.005 ^ k ≤ 5e-4 * (0.135 * 1.15 ^ 169) * 1.15 ^ k := by gcongr
    _ = _ := by ring

/-- A short time between two arrivals: the factor `43` is enough. -/
lemma rate_short {d : ℕ} (hd : d ≤ 600) : (1.005 : ℝ) ^ d ≤ 43 := by
  calc (1.005 : ℝ) ^ d ≤ 1.005 ^ 600 := pow_le_pow_right₀ (by norm_num) hd
    _ ≤ 43 := pow_600

/-- The growth before the first arrival. -/
lemma rate_first {n : ℕ} (hn : 264 < n) :
    (1.005 : ℝ) ^ n ≤ 0.5e48 * (0.135 * 1.15 ^ (n - 264)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  rw [show 264 + k - 264 = k by omega, pow_add]
  have h1 : (1.005 : ℝ) ^ 264 ≤ 0.5e48 * 0.135 :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans (pow_600.trans (by norm_num))
  have h2 : (1.005 : ℝ) ^ k ≤ 1.15 ^ k := by gcongr; norm_num
  calc (1.005 : ℝ) ^ 264 * 1.005 ^ k ≤ 0.5e48 * 0.135 * 1.15 ^ k := by gcongr
    _ = _ := by ring

variable {T : ℕ → ℝ} {Arr bad : ℕ → Prop}

/-- At the arrivals `|T_n^y| ≥ 1.005^n`. -/
lemma FreeOrbit.growth_arrival (H : FreeOrbit T Arr bad) (n : ℕ) (hn : Arr n) :
    (1.005 : ℝ) ^ n ≤ T n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases H.arrival n hn with ⟨h1, h2⟩ | ⟨m, hm, hm', h1, h2⟩
    · exact (rate_first h1).trans h2
    · have h3 := ih m hm hm'
      have h4 : (0 : ℝ) < 1.005 ^ m := by positivity
      have e : (1.005 : ℝ) ^ n = 1.005 ^ (n - m) * 1.005 ^ m := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      rcases le_total (n - m) 600 with hd | hd
      · calc (1.005 : ℝ) ^ (n - m) * 1.005 ^ m ≤ 43 * T m :=
              mul_le_mul (rate_short hd) h3 h4.le (by norm_num)
          _ ≤ T n := h1
      · calc (1.005 : ℝ) ^ (n - m) * 1.005 ^ m ≤ 5e-4 * (0.135 * 1.15 ^ (n - m - 431)) * T m :=
              mul_le_mul (rate_long hd) h3 h4.le (by positivity)
          _ ≤ T n := h2 (by omega)

/-- At all times that are not bad `|T_n^y| ≥ 1e-41 · 1.005^n`. The bound does not depend on the
orbit. -/
theorem FreeOrbit.growth (H : FreeOrbit T Arr bad) {n : ℕ} (hn : 264 < n) (hb : ¬ bad n) :
    1e-41 * (1.005 : ℝ) ^ n ≤ T n := by
  have h0 : (0 : ℝ) < 1.005 ^ n := by positivity
  have hle : 1e-41 * (1.005 : ℝ) ^ n ≤ 1.005 ^ n := mul_le_of_le_one_left h0.le (by norm_num)
  by_cases ha : Arr n
  · exact hle.trans (H.growth_arrival n ha)
  rcases H.between n hn ha hb with h1 | ⟨m, hm, hm', h1, h2⟩
  · exact hle.trans ((rate_first hn).trans h1)
  · have h3 := H.growth_arrival m hm'
    have h4 : (0 : ℝ) < 1.005 ^ m := by positivity
    have e : (1.005 : ℝ) ^ n = 1.005 ^ (n - m) * 1.005 ^ m := by
      rw [← pow_add]; congr 1; omega
    rcases le_total (n - m) 600 with hd | hd
    · calc 1e-41 * (1.005 : ℝ) ^ n = 1e-41 * 1.005 ^ (n - m) * 1.005 ^ m := by rw [e]; ring
        _ ≤ 1e-41 * 43 * T m := by
            refine mul_le_mul ?_ h3 h4.le (by norm_num)
            exact mul_le_mul_of_nonneg_left (rate_short hd) (by norm_num)
        _ ≤ 4e-39 * T m := by
            have : 0 ≤ T m := h4.le.trans h3
            norm_num; linarith
        _ ≤ T n := h1
    · refine hle.trans ?_
      rw [e]
      calc (1.005 : ℝ) ^ (n - m) * 1.005 ^ m ≤ 5e-4 * (0.135 * 1.15 ^ (n - m - 431)) * T m :=
            mul_le_mul (rate_long hd) h3 h4.le (by positivity)
        _ ≤ T n := h2 (by omega)

/-- **Step 1**: "`inf {|T_n^y(x)| : x ∈ γ \ 𝓑_n} → ∞`", uniformly for all free orbits. -/
theorem growth_uniform (C : ℝ) : ∃ N, ∀ n ≥ N, ∀ (T : ℕ → ℝ) (Arr bad : ℕ → Prop),
    FreeOrbit T Arr bad → ¬ bad n → C ≤ T n := by
  have h : Tendsto (fun n : ℕ => 1e-41 * (1.005 : ℝ) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually_ge_atTop C)
  refine ⟨max N 265, fun n hn T Arr bad H hb => ?_⟩
  exact (hN n (le_of_max_le_left hn)).trans (H.growth (by have := le_of_max_le_right hn; omega) hb)

/-- The hypotheses `FreeOrbit` are satisfied by an example: an orbit without arrivals. -/
theorem freeOrbit_consistent :
    FreeOrbit (fun n => 0.5e48 * 1.15 ^ n) (fun _ => False) (fun _ => False) := by
  refine ⟨fun _ h => h.elim, fun n _ _ _ => Or.inl ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_of_le_one_left (by positivity) (by norm_num)).trans ?_
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

/-! ### Every open arc meets a hole -/

/-- An open arc `γ = (a, b)` of `S` that meets no hole. `y n` is the abscissa at the time `n` and
`T n` its derivative `T_n^y`; `B n` is the set `𝓑_n`. -/
structure FreeArc (a b : ℝ) (y T : ℕ → ℝ → ℝ) (B : ℕ → Set ℝ) : Prop where
  /-- `γ` is an open arc. -/
  lt : a < b
  /-- `T_n^y` is the derivative of the abscissa at the time `n`. -/
  deriv : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (y n) (T n x) x
  /-- Step 4: "Since the projection of `𝒯` has length `7.5`". -/
  range : ∀ n, ∀ x ∈ Ioo a b, y n x ∈ Icc (-10.58 : ℝ) (-3.08)
  /-- Step 2: "A passage of depth less than `1e-5` has an exit age of at least `15`. So
  `𝓑_n ∩ 𝓑_{n+4} = ∅`." -/
  disj : ∀ n, Disjoint (B n) (B (n + 4))
  /-- Step 3: "So, if we go from `x` towards `y_W`, the depth decreases until we reach an end of
  `γ`. Hence the component of `x` in the set of the points of `𝓑_n` of age `i` has an end of `γ`
  in its closure." -/
  reach : ∀ n, ∀ x ∈ Ioo a b, x ∈ B n → Ioc a x ⊆ B n ∨ Ico x b ⊆ B n
  /-- Step 1: "`inf {|T_n^y(x)| : x ∈ γ \ 𝓑_n} → ∞`". See `growth_uniform`: its hypothesis is that
  the points of `γ` are free forever. -/
  grow : ∀ C : ℝ, ∃ N, ∀ n ≥ N, ∀ x ∈ Ioo a b, x ∉ B n → C ≤ |T n x|

variable {a b : ℝ} {y T : ℕ → ℝ → ℝ} {B : ℕ → Set ℝ}

/-- `γ \ 𝓑_n` is connected. The paper only uses "So `γ \ 𝓑_n` has at most `7` components". -/
lemma FreeArc.ordConnected (H : FreeArc a b y T B) (n : ℕ) : OrdConnected (Ioo a b \ B n) := by
  refine ⟨fun u hu v hv x hx => ?_⟩
  have hxI : x ∈ Ioo a b := ⟨hu.1.1.trans_le hx.1, hx.2.trans_lt hv.1.2⟩
  refine ⟨hxI, fun hxB => ?_⟩
  rcases H.reach n x hxI hxB with h | h
  · exact hu.2 (h ⟨hu.1.1, hx.1⟩)
  · exact hv.2 (h ⟨hx.2, hv.1.2⟩)

/-- If `|T_n^y| ≥ C` on `γ \ 𝓑_n`, the length of this set is at most `7.5/C`. -/
lemma FreeArc.volume_le (H : FreeArc a b y T B) {n : ℕ} {C : ℝ} (hC : 0 < C)
    (h : ∀ x ∈ Ioo a b, x ∉ B n → C ≤ |T n x|) :
    volume (Ioo a b \ B n) ≤ ENNReal.ofReal (7.5 / C) := by
  have hord := H.ordConnected n
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun u hu v hv => ?_)
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm]; exact this v hv u hu (le_of_not_ge huv)
  rcases huv.eq_or_lt with rfl | hlt
  · rw [dist_self]; positivity
  have hsub : Icc u v ⊆ Ioo a b \ B n := hord.out hu hv
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (y n) (T n) hlt
    (fun x hx => (H.deriv n x (hsub hx).1).continuousAt.continuousWithinAt)
    (fun x hx => H.deriv n x (hsub (Ioo_subset_Icc_self hx)).1)
  have h1 := hsub (Ioo_subset_Icc_self hc)
  have h2 := h c h1.1 h1.2
  have h3 := sub_pos.2 hlt
  rw [hc', abs_div, abs_of_pos h3, le_div_iff₀ h3] at h2
  have h4 := H.range n u hu.1
  have h5 := H.range n v hv.1
  have h6 : |y n v - y n u| ≤ 7.5 := by
    obtain ⟨p1, p2⟩ := h4
    obtain ⟨p3, p4⟩ := h5
    norm_num at p1 p2 p3 p4
    rw [abs_le]; constructor <;> norm_num <;> linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos h3, le_div_iff₀ hC]
  linarith

/-- **Lemma `le:dense`, first sentence.** "Every open arc `γ ⊂ S` meets a hole": there is no free
arc. -/
theorem no_free_arc (H : FreeArc a b y T B) : False := by
  have hab := sub_pos.2 H.lt
  obtain ⟨N, hN⟩ := H.grow (32 / (b - a))
  have h1 : ∀ n ≥ N, volume (Ioo a b \ B n) ≤ ENNReal.ofReal ((b - a) / 4) := by
    intro n hn
    refine (H.volume_le (by positivity) (hN n hn)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  -- one of the two sets `γ \ 𝓑_N`, `γ \ 𝓑_{N+4}` contains half of `γ`
  have h2 : Ioo a b ⊆ (Ioo a b \ B N) ∪ (Ioo a b \ B (N + 4)) := by
    intro x hx
    by_cases hxB : x ∈ B N
    · exact Or.inr ⟨hx, fun h => (Set.disjoint_left.1 (H.disj N)) hxB h⟩
    · exact Or.inl ⟨hx, hxB⟩
  have h3 := (measure_mono h2).trans (measure_union_le (μ := volume) _ _)
  rw [Real.volume_Ioo] at h3
  have h4 := h3.trans (add_le_add (h1 N le_rfl) (h1 (N + 4) (by omega)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h4
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  linarith

/-- The same statement, with the growth of `T_n^y` proved by `growth_uniform`: the points of `γ` are
free forever, with the exceptional times `x ∈ 𝓑_n`. -/
theorem no_free_arc_of_orbits (hab : a < b)
    (hderiv : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (y n) (T n x) x)
    (hrange : ∀ n, ∀ x ∈ Ioo a b, y n x ∈ Icc (-10.58 : ℝ) (-3.08))
    (hdisj : ∀ n, Disjoint (B n) (B (n + 4)))
    (hreach : ∀ n, ∀ x ∈ Ioo a b, x ∈ B n → Ioc a x ⊆ B n ∨ Ico x b ⊆ B n)
    (hfree : ∀ x ∈ Ioo a b, ∃ Arr : ℕ → Prop, FreeOrbit (fun n => |T n x|) Arr fun n => x ∈ B n) :
    False := by
  refine no_free_arc (a := a) (b := b) (y := y) (T := T) (B := B)
    ⟨hab, hderiv, hrange, hdisj, hreach, fun C => ?_⟩
  obtain ⟨N, hN⟩ := growth_uniform C
  refine ⟨N, fun n hn x hx hxB => ?_⟩
  obtain ⟨Arr, hA⟩ := hfree x hx
  exact hN n hn _ _ _ hA hxB

/-! ### Every point of `K₁` is a limit of ends of holes -/

/-- **Lemma `le:dense`, second sentence.** "Every open arc around `s` meets a hole, but `s` is in
no hole. So the arc contains an end of a hole, which is a point of `K₁ ∩ W^s(p)`." The ends of the
holes are points of `W^s(p)`; so `K₁ ∩ W^s(p)` is dense in `K₁`. -/
theorem ends_dense {K Ws : Set ℝ} {Xm Xp : ℝ} (hlt : Xm < Xp) (hK : K ⊆ Icc Xm Xp)
    (hmeet : ∀ a b, a < b → Ioo a b ⊆ Icc Xm Xp →
      ∃ e e', IsHole K e e' ∧ (Ioo a b ∩ Ioo e e').Nonempty)
    (hends : ∀ e e', IsHole K e e' → e ∈ Ws ∧ e' ∈ Ws) : K ⊆ closure (K ∩ Ws) := by
  intro s hs
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsS := hK hs
  -- an open arc of `S` with the end `s`, or around `s`, of length less than `ε` on each side
  obtain ⟨a, b, hab, h1, h2, h3, h4⟩ : ∃ a b, a < b ∧ s - ε < a ∧ b < s + ε ∧ a ≤ s ∧ s ≤ b ∧
      True ∧ Ioo a b ⊆ Icc Xm Xp := by
    refine ⟨max Xm (s - ε / 2), min Xp (s + ε / 2), ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · rcases hsS.1.eq_or_lt with h | h
      · rw [max_eq_left (by linarith)]
        exact lt_min hlt (by linarith)
      · refine lt_of_lt_of_le (max_lt h (by linarith)) (le_min hsS.2 (by linarith))
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact max_le hsS.1 (by linarith)
    · exact le_min hsS.2 (by linarith)
    · intro x hx
      exact ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
  obtain ⟨h4, -, h5⟩ := h4
  obtain ⟨e, e', hU, x, hx1, hx2⟩ := hmeet a b hab h5
  obtain ⟨w1, w2⟩ := hends e e' hU
  rcases hU.2.2.2 s hs with h | h
  · refine ⟨e, ⟨hU.1, w1⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
  · refine ⟨e', ⟨hU.2.1, w2⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]

/-- The hypotheses of `ends_dense` are satisfied by an example with one hole. -/
theorem ends_dense_consistent : ∃ (K Ws : Set ℝ) (Xm Xp : ℝ), Xm < Xp ∧ K ⊆ Icc Xm Xp ∧
    (∀ a b, a < b → Ioo a b ⊆ Icc Xm Xp →
      ∃ e e', IsHole K e e' ∧ (Ioo a b ∩ Ioo e e').Nonempty) ∧
    ∀ e e', IsHole K e e' → e ∈ Ws ∧ e' ∈ Ws := by
  refine ⟨{0, 1}, {0, 1}, 0, 1, one_pos, ?_, fun a b hab hsub => ?_, fun e e' h => ⟨h.1, h.2.1⟩⟩
  · rintro x (rfl | rfl) <;> simp
  · refine ⟨0, 1, ⟨by simp, by simp, one_pos, ?_⟩, (a + b) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rintro s (rfl | rfl) <;> simp
    · have h1 := (hsub (show (3 * a + b) / 4 ∈ Ioo a b by constructor <;> linarith)).1
      linarith
    · have h1 := (hsub (show (a + 3 * b) / 4 ∈ Ioo a b by constructor <;> linarith)).2
      linarith

end RosslerNewhouse.Dense
