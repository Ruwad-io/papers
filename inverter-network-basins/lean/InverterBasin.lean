import Mathlib

/-!
# Invariance of the spread for lossy networks of grid-forming inverters

Formal core of Theorem 1 of "Explicit basins of attraction for lossy networks of grid-forming
inverters": along every solution, a box of width `< π - 2 α` that contains all the coordinates
`ψ i` and `z i` at some time contains them at all later times.  The exponential convergence is
NOT formalized here.
-/

open Set Filter Topology Finset

namespace InverterBasin

/-! ### Trigonometric facts -/

lemma sin_diff_nonneg {a δ : ℝ} (h0 : 0 ≤ δ) (h : δ < Real.pi - 2 * |a|) :
    0 ≤ Real.sin (a + δ) - Real.sin a := by
  have ha1 := neg_abs_le a
  have ha2 := le_abs_self a
  have ha3 := abs_nonneg a
  rw [Real.sin_sub_sin]
  have e1 : (a + δ - a) / 2 = δ / 2 := by ring
  rw [e1]
  have h1 : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ Real.cos ((a + δ + a) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  positivity

lemma sin_diff_nonpos {a δ : ℝ} (h0 : δ ≤ 0) (h : -δ < Real.pi - 2 * |a|) :
    Real.sin (a + δ) - Real.sin a ≤ 0 := by
  have h1 := sin_diff_nonneg (a := -a) (δ := -δ) (by linarith) (by rwa [abs_neg])
  have e : -a + -δ = -(a + δ) := by ring
  rw [e, Real.sin_neg, Real.sin_neg] at h1
  linarith

lemma abs_sin_diff_le (a δ : ℝ) : |Real.sin (a + δ) - Real.sin a| ≤ |δ| := by
  rw [Real.sin_sub_sin]
  have e1 : (a + δ - a) / 2 = δ / 2 := by ring
  rw [e1, abs_mul, abs_mul, abs_two]
  have h1 : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
  have h2 := Real.abs_cos_le_one ((a + δ + a) / 2)
  have h3 : |δ / 2| = |δ| / 2 := by rw [abs_div, abs_two]
  have h4 := abs_nonneg (Real.sin (δ / 2))
  have h5 := abs_nonneg (Real.cos ((a + δ + a) / 2))
  nlinarith

lemma sin_diff_ge {a δ e : ℝ} (he : 0 ≤ e) (h1 : -e ≤ δ) (h : |δ| < Real.pi - 2 * |a|) :
    -e ≤ Real.sin (a + δ) - Real.sin a := by
  rcases le_total 0 δ with h0 | h0
  · have := sin_diff_nonneg h0 (lt_of_le_of_lt (le_abs_self δ) h)
    linarith
  · have h2 := (abs_le.mp (abs_sin_diff_le a δ)).1
    rw [abs_of_nonpos h0] at h2
    linarith

lemma sin_diff_le {a δ e : ℝ} (he : 0 ≤ e) (h1 : δ ≤ e) (h : |δ| < Real.pi - 2 * |a|) :
    Real.sin (a + δ) - Real.sin a ≤ e := by
  rcases le_total 0 δ with h0 | h0
  · have h2 := (abs_le.mp (abs_sin_diff_le a δ)).2
    rw [abs_of_nonneg h0] at h2
    linarith
  · have := sin_diff_nonpos h0 (lt_of_le_of_lt (neg_le_abs δ) h)
    linarith

/-! ### A first-exit argument for boxes -/

theorem box_invariant {κ : Type*} [Finite κ] {x x' : κ → ℝ → ℝ} {t₀ lo hi r : ℝ}
    (hx : ∀ k, ∀ t, t₀ ≤ t → HasDerivAt (x k) (x' k t) t)
    (hup : ∀ t, t₀ ≤ t → ∀ L H, H - L < r → (∀ k, x k t ∈ Icc L H) →
      ∀ k, x k t = H → x' k t ≤ 0)
    (hdn : ∀ t, t₀ ≤ t → ∀ L H, H - L < r → (∀ k, x k t ∈ Icc L H) →
      ∀ k, x k t = L → 0 ≤ x' k t)
    (hw : hi - lo < r) (h0 : ∀ k, x k t₀ ∈ Icc lo hi) :
    ∀ t, t₀ ≤ t → ∀ k, x k t ∈ Icc lo hi := by
  intro t₁ ht₁
  -- slightly growing boxes
  have key : ∀ ε, 0 < ε → 2 * ε * (1 + (t₁ - t₀)) < r - (hi - lo) →
      ∀ k, x k t₁ ∈ Icc (lo - ε * (1 + (t₁ - t₀))) (hi + ε * (1 + (t₁ - t₀))) := by
    intro ε hε hsmall
    let s : Set ℝ := {t | ∀ k, x k t ∈ Icc (lo - ε * (1 + (t - t₀))) (hi + ε * (1 + (t - t₀)))}
    have hcont : ∀ k, ContinuousOn (x k) (Icc t₀ t₁) := fun k t ht =>
      (hx k t ht.1).continuousAt.continuousWithinAt
    have hclosed : IsClosed (s ∩ Icc t₀ t₁) := by
      have hs : s ∩ Icc t₀ t₁ = (⋂ k, {t | t ∈ Icc t₀ t₁ ∧ lo - ε * (1 + (t - t₀)) ≤ x k t} ∩
          {t | t ∈ Icc t₀ t₁ ∧ x k t ≤ hi + ε * (1 + (t - t₀))}) ∩ Icc t₀ t₁ := by
        ext t
        simp only [s, mem_inter_iff, mem_ofPred_eq, mem_iInter]
        constructor
        · rintro ⟨h, ht⟩
          exact ⟨fun k => ⟨⟨ht, (h k).1⟩, ⟨ht, (h k).2⟩⟩, ht⟩
        · rintro ⟨h, ht⟩
          exact ⟨fun k => ⟨(h k).1.2, (h k).2.2⟩, ht⟩
      rw [hs]
      refine (isClosed_iInter fun k => ?_).inter isClosed_Icc
      exact (isClosed_Icc.isClosed_le (by fun_prop) (hcont k)).inter
        (isClosed_Icc.isClosed_le (hcont k) (by fun_prop))
    have hsub : Icc t₀ t₁ ⊆ s := by
      refine hclosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
      · intro k
        have := h0 k
        constructor <;> simp only [sub_self, add_zero, mul_one] <;> linarith [this.1, this.2]
      · rintro t ⟨hts, ht⟩
        have hwt : (hi + ε * (1 + (t - t₀))) - (lo - ε * (1 + (t - t₀))) < r := by
          have : ε * (t - t₀) ≤ ε * (t₁ - t₀) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2]) hε.le
          nlinarith
        have hall : ∀ k, ∀ᶠ y in 𝓝[>] t,
            x k y ∈ Icc (lo - ε * (1 + (y - t₀))) (hi + ε * (1 + (y - t₀))) := by
          intro k
          -- a function vanishing or negative at `t`, with negative derivative when it vanishes
          have aux : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' t → f t ≤ 0 →
              (f t = 0 → f' < 0) → ∀ᶠ y in 𝓝[>] t, f y ≤ 0 := by
            intro f f' hf hle hneg
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact ((hf.continuousAt.eventually_lt continuousAt_const hlt).filter_mono
                nhdsWithin_le_nhds).mono fun y hy => le_of_lt hy
            · have h1' : Tendsto (slope f t) (𝓝[>] t) (𝓝 f') :=
                (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf.hasDerivWithinAt
              have h2 := h1'.eventually (eventually_lt_nhds (hneg heq))
              filter_upwards [h2, self_mem_nhdsWithin] with y hy hyt
              have hyt' : 0 < y - t := sub_pos.mpr hyt
              rw [slope_def_field, heq, sub_zero] at hy
              have := (div_neg_iff.mp hy)
              rcases this with h | h
              · linarith [h.2]
              · exact h.1.le
          have hd := hx k t ht.1
          have hlin : HasDerivAt (fun y => ε * (1 + (y - t₀))) ε t := by
            simpa using (((hasDerivAt_id t).sub_const t₀).const_add 1).const_mul ε
          have hU := aux (fun y => x k y - (hi + ε * (1 + (y - t₀)))) (x' k t - ε)
            (hd.sub (hlin.const_add hi)) (by have := (hts k).2; linarith)
            (fun h => by
              have := hup t ht.1 _ _ hwt hts k (by linarith)
              linarith)
          have hL := aux (fun y => (lo - ε * (1 + (y - t₀))) - x k y) (-ε - x' k t)
            ((hlin.const_sub lo).sub hd) (by have := (hts k).1; linarith)
            (fun h => by
              have := hdn t ht.1 _ _ hwt hts k (by linarith)
              linarith)
          filter_upwards [hU, hL] with y h1 h2
          exact ⟨by linarith, by linarith⟩
        exact eventually_all.mpr hall
    exact hsub ⟨ht₁, le_rfl⟩
  -- let `ε → 0`
  intro k
  have hpos : 0 < 1 + (t₁ - t₀) := by linarith
  have lim : ∀ η, 0 < η → lo - η ≤ x k t₁ ∧ x k t₁ ≤ hi + η := by
    intro η hη
    set C := 1 + (t₁ - t₀) with hC
    set μ := min η ((r - (hi - lo)) / 4) with hμ
    have hμ0 : 0 < μ := lt_min hη (by linarith)
    have hμ1 : μ ≤ η := min_le_left _ _
    have hμ2 : μ ≤ (r - (hi - lo)) / 4 := min_le_right _ _
    have e : μ / C * C = μ := div_mul_cancel₀ μ hpos.ne'
    have := key (μ / C) (div_pos hμ0 hpos) (by
      have : 2 * (μ / C) * C = 2 * μ := by rw [mul_assoc, e]
      rw [this]; linarith) k
    rw [e] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  constructor
  · by_contra h
    push Not at h
    have := (lim ((lo - x k t₁) / 2) (by linarith)).1
    linarith
  · by_contra h
    push Not at h
    have := (lim ((x k t₁ - hi) / 2) (by linarith)).2
    linarith

/-! ### The network -/

/-- Data of a lossy network at a synchronous state, written in deviations from it.
`w i j = m i * c i j`, `a i j = θ* i - θ* j + φ i j`, `σ i = √(1 - β i)`. No symmetry is assumed. -/
structure Net (ι : Type*) [Fintype ι] where
  w : ι → ι → ℝ
  a : ι → ι → ℝ
  σ : ι → ℝ
  τ : ι → ℝ
  α : ℝ
  w_nonneg : ∀ i j, 0 ≤ w i j
  angle : ∀ i j, w i j ≠ 0 → |a i j| ≤ α
  σ_nonneg : ∀ i, 0 ≤ σ i
  σ_le : ∀ i, σ i ≤ 1
  τ_pos : ∀ i, 0 < τ i
  /-- the local condition: void when `β i = 1`, i.e. `σ i = 0` -/
  loc : ∀ i, σ i ≠ 0 → τ i * (∑ j, w i j) * (1 + σ i) ^ 2 ≤ 1

variable {ι : Type*} [Fintype ι] (G : Net ι)

namespace Net

/-- `f i - Ω` in terms of the angle deviations. -/
noncomputable def F (ψ : ι → ℝ) (i : ι) : ℝ :=
  -∑ j, G.w i j * (Real.sin (G.a i j + (ψ i - ψ j)) - Real.sin (G.a i j))

/-- `k i = σ i ^ 2 + σ i` -/
def k (i : ι) : ℝ := G.σ i ^ 2 + G.σ i

/-- A solution of the model: `ψ' = (1 - β) v + β F`, `τ v' = F - v`, with `1 - β = σ ^ 2`. -/
structure IsSolution (ψ v : ι → ℝ → ℝ) (t₀ : ℝ) : Prop where
  dψ : ∀ i t, t₀ ≤ t → HasDerivAt (ψ i)
    (G.σ i ^ 2 * v i t + (1 - G.σ i ^ 2) * G.F (fun j => ψ j t) i) t
  dv : ∀ i t, t₀ ≤ t → HasDerivAt (v i) ((G.F (fun j => ψ j t) i - v i t) / G.τ i) t

variable {G}

lemma F_le {ψ : ι → ℝ} {L H e : ℝ} (hw : H - L < Real.pi - 2 * G.α)
    (hψ : ∀ j, ψ j ∈ Icc L H) (i : ι) (he : 0 ≤ e) (h : H - e ≤ ψ i) :
    G.F ψ i ≤ (∑ j, G.w i j) * e := by
  unfold F
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hz : G.w i j = 0
  · simp [hz]
  have ha := G.angle i j hz
  have h1 := hψ i
  have h2 := hψ j
  have h3 : |ψ i - ψ j| < Real.pi - 2 * |G.a i j| := by
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 := sin_diff_ge he (by linarith [h2.2] : -e ≤ ψ i - ψ j) h3
  nlinarith [G.w_nonneg i j]

lemma le_F {ψ : ι → ℝ} {L H e : ℝ} (hw : H - L < Real.pi - 2 * G.α)
    (hψ : ∀ j, ψ j ∈ Icc L H) (i : ι) (he : 0 ≤ e) (h : ψ i ≤ L + e) :
    -((∑ j, G.w i j) * e) ≤ G.F ψ i := by
  unfold F
  rw [Finset.sum_mul, neg_le_neg_iff]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hz : G.w i j = 0
  · simp [hz]
  have ha := G.angle i j hz
  have h1 := hψ i
  have h2 := hψ j
  have h3 : |ψ i - ψ j| < Real.pi - 2 * |G.a i j| := by
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 := sin_diff_le he (by linarith [h2.1] : ψ i - ψ j ≤ e) h3
  exact mul_le_mul_of_nonneg_left h4 (G.w_nonneg i j)

/-- The scalar inequality behind the local condition. -/
lemma local_ineq (i : ι) (hσ : G.σ i ≠ 0) {v e F : ℝ} (he : 0 ≤ e)
    (hv : G.k i * G.τ i * v = e) (hF : F ≤ (∑ j, G.w i j) * e) :
    G.σ i ^ 2 * v + (1 - G.σ i ^ 2) * F + G.k i * G.τ i * ((F - v) / G.τ i) ≤ 0 := by
  have hs : 0 < G.σ i := lt_of_le_of_ne (G.σ_nonneg i) (Ne.symm hσ)
  have ht := G.τ_pos i
  have hl := G.loc i hσ
  set s := G.σ i
  set τ := G.τ i
  set d := ∑ j, G.w i j
  have hk : G.k i = s ^ 2 + s := rfl
  rw [hk] at hv ⊢
  have e1 : (s ^ 2 + s) * τ * ((F - v) / τ) = (s ^ 2 + s) * (F - v) := by
    field_simp
  rw [e1]
  have e2 : s ^ 2 * v + (1 - s ^ 2) * F + (s ^ 2 + s) * (F - v) = (1 + s) * F - s * v := by ring
  rw [e2]
  have hv0 : 0 ≤ v := by
    by_contra h
    push Not at h
    have : (s ^ 2 + s) * τ * v < 0 := mul_neg_of_pos_of_neg (by positivity) h
    linarith
  have h1 : (1 + s) * F ≤ (1 + s) * (d * e) := mul_le_mul_of_nonneg_left hF (by linarith)
  have h2 : (1 + s) * (d * e) = (τ * d * (1 + s) ^ 2) * (s * v) := by rw [← hv]; ring
  have h3 : (τ * d * (1 + s) ^ 2) * (s * v) ≤ 1 * (s * v) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  linarith

/-- **Invariance of the spread.** Let `ψ, v` solve the model and put `z = ψ + k τ v`.  If at time
`t₀` all the `ψ i` and `z i` lie in an interval of width `< π - 2 α`, they stay in it. -/
theorem spread_invariant {ψ v : ι → ℝ → ℝ} {t₀ L H : ℝ} (hsol : G.IsSolution ψ v t₀)
    (hw : H - L < Real.pi - 2 * G.α)
    (hψ : ∀ i, ψ i t₀ ∈ Icc L H)
    (hz : ∀ i, ψ i t₀ + G.k i * G.τ i * v i t₀ ∈ Icc L H) :
    ∀ t, t₀ ≤ t → ∀ i, ψ i t ∈ Icc L H ∧ ψ i t + G.k i * G.τ i * v i t ∈ Icc L H := by
  let x : ι ⊕ ι → ℝ → ℝ := Sum.elim ψ (fun i t => ψ i t + G.k i * G.τ i * v i t)
  let x' : ι ⊕ ι → ℝ → ℝ := Sum.elim
    (fun i t => G.σ i ^ 2 * v i t + (1 - G.σ i ^ 2) * G.F (fun j => ψ j t) i)
    (fun i t => G.σ i ^ 2 * v i t + (1 - G.σ i ^ 2) * G.F (fun j => ψ j t) i
      + G.k i * G.τ i * ((G.F (fun j => ψ j t) i - v i t) / G.τ i))
  have hβ : ∀ i, 0 ≤ 1 - G.σ i ^ 2 := fun i => by nlinarith [G.σ_nonneg i, G.σ_le i]
  have hkpos : ∀ i, G.σ i ≠ 0 → 0 < G.k i * G.τ i := fun i h => by
    have hs : 0 < G.σ i := lt_of_le_of_ne (G.σ_nonneg i) (Ne.symm h)
    have := G.τ_pos i
    unfold k; positivity
  have hψup : ∀ t L' H', H' - L' < Real.pi - 2 * G.α → (∀ k, x k t ∈ Icc L' H') →
      ∀ i, ψ i t = H' → G.σ i ^ 2 * v i t + (1 - G.σ i ^ 2) * G.F (fun j => ψ j t) i ≤ 0 := by
    intro t L' H' hw' hbox i hi
    have hF := F_le (G := G) (ψ := fun j => ψ j t) (e := 0) hw' (fun j => hbox (Sum.inl j)) i le_rfl
      (by simp only [sub_zero]; exact hi.ge)
    rw [mul_zero] at hF
    have h1 : G.σ i ^ 2 * v i t ≤ 0 := by
      by_cases hσ : G.σ i = 0
      · simp [hσ]
      · have h2 : ψ i t + G.k i * G.τ i * v i t ≤ H' := (hbox (Sum.inr i)).2
        have h3 : v i t ≤ 0 := by
          by_contra h
          push Not at h
          have := mul_pos (hkpos i hσ) h
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h3
    have h2 := mul_nonpos_of_nonneg_of_nonpos (hβ i) hF
    linarith
  have hψdn : ∀ t L' H', H' - L' < Real.pi - 2 * G.α → (∀ k, x k t ∈ Icc L' H') →
      ∀ i, ψ i t = L' → 0 ≤ G.σ i ^ 2 * v i t + (1 - G.σ i ^ 2) * G.F (fun j => ψ j t) i := by
    intro t L' H' hw' hbox i hi
    have hF := le_F (G := G) (ψ := fun j => ψ j t) (e := 0) hw' (fun j => hbox (Sum.inl j)) i le_rfl
      (by simp only [add_zero]; exact hi.le)
    rw [mul_zero, neg_zero] at hF
    have h1 : 0 ≤ G.σ i ^ 2 * v i t := by
      by_cases hσ : G.σ i = 0
      · simp [hσ]
      · have h2 : L' ≤ ψ i t + G.k i * G.τ i * v i t := (hbox (Sum.inr i)).1
        have h3 : 0 ≤ v i t := by
          by_contra h
          push Not at h
          have := mul_neg_of_pos_of_neg (hkpos i hσ) h
          linarith
        positivity
    have h2 := mul_nonneg (hβ i) hF
    linarith
  have main := box_invariant (x := x) (x' := x') (t₀ := t₀) (lo := L) (hi := H)
    (r := Real.pi - 2 * G.α)
    (by
      rintro (i | i) t ht
      · exact hsol.dψ i t ht
      · exact (hsol.dψ i t ht).add ((hsol.dv i t ht).const_mul (G.k i * G.τ i)))
    (by
      rintro t - L' H' hw' hbox (i | i) hi
      · exact hψup t L' H' hw' hbox i hi
      · have hi' : ψ i t + G.k i * G.τ i * v i t = H' := hi
        change G.σ i ^ 2 * v i t + (1 - G.σ i ^ 2) * G.F (fun j => ψ j t) i
          + G.k i * G.τ i * ((G.F (fun j => ψ j t) i - v i t) / G.τ i) ≤ 0
        by_cases hσ : G.σ i = 0
        · have hk : G.k i = 0 := by simp [k, hσ]
          rw [hk] at hi' ⊢
          have := hψup t L' H' hw' hbox i (by linarith)
          linarith
        · have he : ψ i t ≤ H' := (hbox (Sum.inl i)).2
          exact local_ineq i hσ (e := H' - ψ i t) (by linarith) (by linarith)
            (F_le (ψ := fun j => ψ j t) hw' (fun j => hbox (Sum.inl j)) i (by linarith) (by linarith)))
    (by
      rintro t - L' H' hw' hbox (i | i) hi
      · exact hψdn t L' H' hw' hbox i hi
      · have hi' : ψ i t + G.k i * G.τ i * v i t = L' := hi
        change 0 ≤ G.σ i ^ 2 * v i t + (1 - G.σ i ^ 2) * G.F (fun j => ψ j t) i
          + G.k i * G.τ i * ((G.F (fun j => ψ j t) i - v i t) / G.τ i)
        by_cases hσ : G.σ i = 0
        · have hk : G.k i = 0 := by simp [k, hσ]
          rw [hk] at hi' ⊢
          have := hψdn t L' H' hw' hbox i (by linarith)
          linarith
        · have he : L' ≤ ψ i t := (hbox (Sum.inl i)).1
          have h1 := le_F (ψ := fun j => ψ j t) hw' (fun j => hbox (Sum.inl j)) i (e := ψ i t - L')
            (by linarith) (by linarith)
          have h2 := local_ineq (G := G) i hσ (v := -v i t) (e := ψ i t - L')
            (F := -G.F (fun j => ψ j t) i) (by linarith) (by linarith) (by linarith)
          have e1 : (-G.F (fun j => ψ j t) i - -v i t) / G.τ i
              = -((G.F (fun j => ψ j t) i - v i t) / G.τ i) := by ring
          rw [e1] at h2
          linarith)
    hw
    (by
      rintro (i | i)
      · exact hψ i
      · exact hz i)
  intro t ht i
  exact ⟨main t ht (Sum.inl i), main t ht (Sum.inr i)⟩

end Net

/-- Meaning of the local condition: with `q = τ d` and `β = 1 - σ²`, the discriminant of
`τ λ² + (1 + β q) λ + d` is `(1 + β q)² - 4 q`; it is nonnegative for all stiffnesses up to `q`
exactly when `q (1 + σ)² ≤ 1`. -/
theorem local_condition_iff {σ q : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : 0 ≤ q) :
    (∀ p ∈ Icc 0 q, 0 ≤ (1 + (1 - σ ^ 2) * p) ^ 2 - 4 * p) ↔ q * (1 + σ) ^ 2 ≤ 1 := by
  have fac : ∀ p : ℝ, (1 + (1 - σ ^ 2) * p) ^ 2 - 4 * p
      = (1 - p * (1 + σ) ^ 2) * (1 - p * (1 - σ) ^ 2) := fun p => by ring
  have hpos : 0 < (1 + σ) ^ 2 := by positivity
  constructor
  · intro h
    by_contra hc
    push Not at hc
    -- a stiffness slightly above the threshold
    obtain ⟨p, hp1, hp2⟩ : ∃ p, 1 / (1 + σ) ^ 2 < p ∧ p < min q (1 / (1 + σ) ^ 2 * (1 + σ)) := by
      refine exists_between (lt_min ?_ ?_)
      · rwa [div_lt_iff₀ hpos]
      · have : 0 < 1 / (1 + σ) ^ 2 := by positivity
        nlinarith
    have hp0 : 0 < p := lt_trans (by positivity) hp1
    have hpq : p < q := lt_of_lt_of_le hp2 (min_le_left _ _)
    have hp3 : p < 1 / (1 + σ) ^ 2 * (1 + σ) := lt_of_lt_of_le hp2 (min_le_right _ _)
    have h1 : 1 < p * (1 + σ) ^ 2 := by rwa [div_lt_iff₀ hpos] at hp1
    have h2 : p * (1 + σ) < 1 := by
      have e : 1 / (1 + σ) ^ 2 * (1 + σ) = 1 / (1 + σ) := by
        field_simp
      rw [e, lt_div_iff₀ (by linarith)] at hp3
      exact hp3
    have h3 : p * (1 - σ) ^ 2 < 1 := by
      have : (1 - σ) ^ 2 ≤ 1 + σ := by nlinarith
      nlinarith
    have h4 := h p ⟨hp0.le, hpq.le⟩
    rw [fac] at h4
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h3)]
  · rintro h p ⟨hp0, hpq⟩
    rw [fac]
    have h1 : p * (1 + σ) ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hpq hpos.le) h
    have h2 : p * (1 - σ) ^ 2 ≤ p * (1 + σ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hp0
    exact mul_nonneg (by linarith) (by linarith)

end InverterBasin

#print axioms InverterBasin.Net.spread_invariant
#print axioms InverterBasin.local_condition_iff
