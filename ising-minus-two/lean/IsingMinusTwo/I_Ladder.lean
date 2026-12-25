import Mathlib
import IsingMinusTwo.I_Threshold

/-!
# Article I — `thm:ladder`: dynamics, limit and the quartic (scalar part)

Notation of the article: `a(T) = T + 2 - 6/(T+1) - 3/T`, `σ = T + 2`,
`φ(x) = (σ - 9/(σ - x))⁻¹`, `α₀ = r(T)`, `α_k = φ(α_{k-1})`, `q(x) = σx² - (σ²-8)x + σ`,
`g(T)` the root of `q` in `(0,1)`.

Formalised here (complete proofs):
* `phi_sub` : `φ(x) - x = q(x)/(σ(σ - x) - 9)`; `qpoly_rT` : `q(r) = -2(T-2) r`.
* `gT_spec` : `q(g) = 0`, `0 < g < r < 1`, `q(x) = σ (x - g)(x - 1/g)`.
* `alpha_gt_g`, `alpha_succ_lt`, `alpha_tendsto` : `α_k` decreases strictly to `g`.
* `alpha_anti_T`, `aT_strictMono`, `gT_anti` : monotonicity in `T`.
* `qpoly_aT` : `q(a(T)) = -3(4T⁴+11T³-26T²-27T-6)/(T²(T+1)²)`.
* `Tinf_spec` : the quartic has a unique root `T_∞` in `(2,∞)`, it lies in
  `(2.0851684, 2.0851685)`, and it is the unique `T > 2` with `a(T) = g(T)`.
* `ladder_thresholds` : for every `k` there is a unique `T_k > 2` with `a(T_k) = α_k(T_k)`,
  and `a(T) > α_k(T) ⇔ T > T_k` (`T > 2`); `T_{k+1} < T_k`, `T_k > T_∞`, `T_k → T_∞`.

Not formalised: the matrix statement `g_{B_k}(T) > 0 ⇔ a(T) > α_k(T)` (cell decomposition of
`TI + A_{B_k} - r D_P`), hence the identification `T_k = T_{B_k}`; the hardness conclusion.
-/

namespace IsingMinusTwo.Ladder

open IsingMinusTwo.Threshold Filter Topology

noncomputable def aT (T : ℝ) : ℝ := T + 2 - 6 / (T + 1) - 3 / T

noncomputable def phi (T x : ℝ) : ℝ := 1 / ((T + 2) - 9 / ((T + 2) - x))

noncomputable def alpha (T : ℝ) : ℕ → ℝ
  | 0 => rT T
  | k + 1 => phi T (alpha T k)

def qpoly (T x : ℝ) : ℝ := (T + 2) * x ^ 2 - ((T + 2) ^ 2 - 8) * x + (T + 2)

def pquart (T : ℝ) : ℝ := 4 * T ^ 4 + 11 * T ^ 3 - 26 * T ^ 2 - 27 * T - 6

noncomputable def gT (T : ℝ) : ℝ :=
  (((T + 2) ^ 2 - 8) - Real.sqrt (((T + 2) ^ 2 - 8) ^ 2 - 4 * (T + 2) ^ 2)) / (2 * (T + 2))

/-! ### `φ` -/

lemma phi_den_pos {T x : ℝ} (hT : 2 ≤ T) (hx : x ≤ 1) : 1 ≤ (T + 2) - 9 / ((T + 2) - x) := by
  have h3 : 3 ≤ (T + 2) - x := by linarith
  have : 9 / ((T + 2) - x) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma phi_mem {T x : ℝ} (hT : 2 ≤ T) (hx : x ≤ 1) : 0 < phi T x ∧ phi T x ≤ 1 := by
  have := phi_den_pos hT hx
  unfold phi
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩

lemma phi_sub {T x : ℝ} (hT : 2 ≤ T) (hx : x ≤ 1) :
    phi T x - x = qpoly T x / ((T + 2) * ((T + 2) - x) - 9) := by
  have h3 : 3 ≤ (T + 2) - x := by linarith
  have hd : 0 < (T + 2) * ((T + 2) - x) - 9 := by nlinarith
  unfold phi qpoly
  rw [show (T + 2) - 9 / ((T + 2) - x) = ((T + 2) * ((T + 2) - x) - 9) / ((T + 2) - x) by
    field_simp]
  field_simp
  ring

/-- `φ` is strictly increasing in `x` on `(-∞, 1]`. -/
lemma phi_strictMono {T x y : ℝ} (hT : 2 ≤ T) (hxy : x < y) (hy : y ≤ 1) : phi T x < phi T y := by
  have hdx := phi_den_pos hT (by linarith : x ≤ 1)
  have hdy := phi_den_pos hT hy
  unfold phi
  apply one_div_lt_one_div_of_lt (by linarith)
  have h1 : 0 < (T + 2) - y := by linarith
  have : 9 / ((T + 2) - x) < 9 / ((T + 2) - y) :=
    div_lt_div_of_pos_left (by norm_num) h1 (by linarith)
  linarith

/-- `φ` is strictly decreasing in `T` (for `x ≤ 1`). -/
lemma phi_anti_T {T T' x : ℝ} (hT : 2 ≤ T) (hTT : T < T') (hx : x ≤ 1) : phi T' x < phi T x := by
  have hd := phi_den_pos hT hx
  unfold phi
  apply one_div_lt_one_div_of_lt (by linarith)
  have h1 : 0 < (T + 2) - x := by linarith
  have : 9 / ((T' + 2) - x) ≤ 9 / ((T + 2) - x) :=
    div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
  linarith

lemma alpha_mem {T : ℝ} (hT : 2 ≤ T) : ∀ k, 0 < alpha T k ∧ alpha T k ≤ 1
  | 0 => ⟨rT_pos hT, rT_le_one hT⟩
  | k + 1 => phi_mem hT (alpha_mem hT k).2

lemma alpha_two : ∀ k, alpha 2 k = 1
  | 0 => rT_two
  | k + 1 => by simp only [alpha, alpha_two k, phi]; norm_num

/-! ### The fixed point `g` -/

lemma qpoly_rT {T : ℝ} (hT : 2 ≤ T) : qpoly T (rT T) = -2 * (T - 2) * rT T := by
  have := rT_quad hT
  unfold qpoly; nlinarith

lemma disc_pos {T : ℝ} (hT : 2 < T) : 0 < ((T + 2) ^ 2 - 8) ^ 2 - 4 * (T + 2) ^ 2 := by
  have : ((T + 2) ^ 2 - 8) ^ 2 - 4 * (T + 2) ^ 2 =
      ((T + 2) - 4) * ((T + 2) + 2) * ((T + 2) + 4) * ((T + 2) - 2) := by ring
  rw [this]
  have h1 : 0 < (T + 2) - 4 := by linarith
  have h2 : 0 < (T + 2) - 2 := by linarith
  have h3 : 0 < (T + 2) + 2 := by linarith
  have h4 : 0 < (T + 2) + 4 := by linarith
  exact mul_pos (mul_pos (mul_pos h1 h3) h4) h2

lemma gT_spec {T : ℝ} (hT : 2 < T) :
    qpoly T (gT T) = 0 ∧ 0 < gT T ∧ gT T < rT T ∧ rT T < 1 ∧
    gT T + 1 / gT T = (T + 2) - 8 / (T + 2) ∧
    ∀ x, qpoly T x = (T + 2) * (x - gT T) * (x - 1 / gT T) := by
  set σ := T + 2 with hσ
  set D := (σ ^ 2 - 8) ^ 2 - 4 * σ ^ 2 with hD
  have hDpos : 0 < D := disc_pos hT
  set s := Real.sqrt D with hs
  have hs2 : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDpos
  have hσ4 : 4 < σ := by linarith
  have hslt : s < σ ^ 2 - 8 := by
    rw [hs, Real.sqrt_lt' (by nlinarith)]; nlinarith
  have hg : gT T = (σ ^ 2 - 8 - s) / (2 * σ) := rfl
  have hgpos : 0 < gT T := by rw [hg]; apply div_pos (by linarith) (by linarith)
  -- product of the roots is 1
  have hprod : gT T * ((σ ^ 2 - 8 + s) / (2 * σ)) = 1 := by
    rw [hg]; field_simp; nlinarith
  have hginv : 1 / gT T = (σ ^ 2 - 8 + s) / (2 * σ) := (eq_one_div_of_mul_eq_one_right hprod).symm
  have hsum : gT T + 1 / gT T = σ - 8 / σ := by
    rw [hginv, hg]; field_simp; ring
  have hfac : ∀ x, qpoly T x = σ * (x - gT T) * (x - 1 / gT T) := by
    intro x
    have e : σ * (x - gT T) * (x - 1 / gT T) =
        σ * x ^ 2 - σ * (gT T + 1 / gT T) * x + σ * (gT T * (1 / gT T)) := by ring
    rw [e, hsum, mul_one_div_cancel hgpos.ne']
    unfold qpoly; rw [← hσ]; field_simp; try ring
  have hq : qpoly T (gT T) = 0 := by rw [hfac]; ring
  -- `r` lies strictly between the roots
  have hr := qpoly_rT hT.le
  have hrpos := rT_pos hT.le
  have hr1 := rT_lt_one hT
  have hqr : qpoly T (rT T) < 0 := by rw [hr]; nlinarith
  have hginv1 : 1 < 1 / gT T := by
    rw [hginv, lt_div_iff₀ (by positivity)]; nlinarith
  have hgr : gT T < rT T := by
    by_contra h; push Not at h
    rw [hfac] at hqr
    have : 0 ≤ σ * (rT T - gT T) * (rT T - 1 / gT T) := by
      apply mul_nonneg_of_nonpos_of_nonpos
      · nlinarith
      · linarith
    linarith
  exact ⟨hq, hgpos, hgr, hr1, hsum, hfac⟩

lemma phi_fix {T : ℝ} (hT : 2 < T) : phi T (gT T) = gT T := by
  obtain ⟨hq, -, hgr, hr1, -⟩ := gT_spec hT
  have := phi_sub hT.le (by linarith : gT T ≤ 1)
  rw [hq, zero_div] at this; linarith

lemma alpha_gt_g {T : ℝ} (hT : 2 < T) : ∀ k, gT T < alpha T k
  | 0 => (gT_spec hT).2.2.1
  | k + 1 => by
    have ih := alpha_gt_g hT k
    have := phi_strictMono hT.le ih (alpha_mem hT.le k).2
    rw [phi_fix hT] at this; exact this

lemma alpha_succ_lt {T : ℝ} (hT : 2 < T) (k : ℕ) : alpha T (k + 1) < alpha T k := by
  obtain ⟨-, hgpos, -, -, -, hfac⟩ := gT_spec hT
  have hg := alpha_gt_g hT k
  have hm := alpha_mem hT.le k
  have hginv1 : 1 < 1 / gT T := by
    have := (gT_spec hT).2.2.1; have := (gT_spec hT).2.2.2.1
    rw [lt_one_div (by norm_num) hgpos]; simp; linarith
  have hq : qpoly T (alpha T k) < 0 := by
    rw [hfac]
    have : 0 < (T + 2) * (alpha T k - gT T) := by
      apply mul_pos (by linarith); linarith
    nlinarith
  have hd : 0 < (T + 2) * ((T + 2) - alpha T k) - 9 := by nlinarith
  have := phi_sub hT.le hm.2
  show phi T (alpha T k) < alpha T k
  have : qpoly T (alpha T k) / ((T + 2) * ((T + 2) - alpha T k) - 9) < 0 := div_neg_of_neg_of_pos hq hd
  linarith

lemma phi_continuousAt {T x : ℝ} (hT : 2 ≤ T) (hx : x ≤ 1) : ContinuousAt (phi T) x := by
  have h1 : (T + 2) - x ≠ 0 := by linarith
  have h2 := phi_den_pos hT hx
  have hc1 : ContinuousAt (fun y => T + 2 - y) x := by fun_prop
  have hc2 : ContinuousAt (fun y => 9 / (T + 2 - y)) x := ContinuousAt.div continuousAt_const hc1 h1
  have hc3 : ContinuousAt (fun y => T + 2 - 9 / (T + 2 - y)) x := continuousAt_const.sub hc2
  exact ContinuousAt.div (f := fun _ => (1 : ℝ)) continuousAt_const hc3
    (ne_of_gt (lt_of_lt_of_le one_pos h2))

/-- `α_k ↓ g`. -/
lemma alpha_tendsto {T : ℝ} (hT : 2 < T) : Tendsto (alpha T) atTop (𝓝 (gT T)) := by
  have hanti : Antitone (alpha T) := antitone_nat_of_succ_le fun k => (alpha_succ_lt hT k).le
  have hbdd : BddBelow (Set.range (alpha T)) := ⟨gT T, by rintro _ ⟨k, rfl⟩; exact (alpha_gt_g hT k).le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ k, alpha T k with hL
  have hLg : gT T ≤ L := le_ciInf fun k => (alpha_gt_g hT k).le
  have hL1 : L ≤ 1 := le_trans (ciInf_le hbdd 0) (alpha_mem hT.le 0).2
  -- `L` is a fixed point of `φ`
  have hfix : phi T L = L := by
    have h1 : Tendsto (fun k => alpha T (k + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => phi T (alpha T k)) atTop (𝓝 (phi T L)) :=
      (phi_continuousAt hT.le hL1).tendsto.comp hlim
    exact tendsto_nhds_unique h2 h1
  obtain ⟨-, hgpos, hgr, hr1, -, hfac⟩ := gT_spec hT
  have hq : qpoly T L = 0 := by
    have := phi_sub hT.le hL1
    rw [hfix, sub_self] at this
    have hd : 0 < (T + 2) * ((T + 2) - L) - 9 := by nlinarith
    rcases div_eq_zero_iff.mp this.symm with h | h
    · exact h
    · linarith
  have hginv1 : 1 < 1 / gT T := by
    rw [lt_one_div (by norm_num) hgpos]; simp; linarith
  rw [hfac] at hq
  have : L = gT T := by
    rcases mul_eq_zero.mp hq with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · linarith
  rw [← this]; exact hlim

/-! ### Monotonicity in `T` -/

lemma aT_strictMono {T T' : ℝ} (hT : 0 < T) (h : T < T') : aT T < aT T' := by
  unfold aT
  have h1 : 6 / (T' + 1) < 6 / (T + 1) := div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  have h2 : 3 / T' < 3 / T := div_lt_div_of_pos_left (by norm_num) hT h
  linarith

lemma alpha_anti_T {T T' : ℝ} (hT : 2 ≤ T) (h : T < T') : ∀ k, alpha T' k < alpha T k
  | 0 => rT_anti hT h
  | k + 1 => by
    have ih := alpha_anti_T hT h k
    have hT' : 2 ≤ T' := by linarith
    calc alpha T' (k + 1) = phi T' (alpha T' k) := rfl
      _ < phi T' (alpha T k) := phi_strictMono hT' ih (alpha_mem hT k).2
      _ < phi T (alpha T k) := phi_anti_T hT h (alpha_mem hT k).2

lemma gT_anti {T T' : ℝ} (hT : 2 < T) (h : T < T') : gT T' < gT T := by
  obtain ⟨-, hg, hgr, hr1, hs, -⟩ := gT_spec hT
  obtain ⟨-, hg', hgr', hr1', hs', -⟩ := gT_spec (by linarith : 2 < T')
  by_contra hc; push Not at hc
  -- `x ↦ x + 1/x` is decreasing on `(0,1)`
  have hle : gT T' + 1 / gT T' ≤ gT T + 1 / gT T := by
    have : gT T' + 1 / gT T' - (gT T + 1 / gT T) =
        (gT T' - gT T) * (gT T' * gT T - 1) / (gT T' * gT T) := by field_simp; ring
    have hn : (gT T' - gT T) * (gT T' * gT T - 1) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      have : gT T' < 1 := by linarith [rT_anti hT.le h]
      nlinarith
    have : (gT T' - gT T) * (gT T' * gT T - 1) / (gT T' * gT T) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hn (by positivity)
    linarith
  have hσ : (T + 2) - 8 / (T + 2) < (T' + 2) - 8 / (T' + 2) := by
    have : 8 / (T' + 2) < 8 / (T + 2) := div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    linarith
  linarith

/-! ### The quartic and `T_∞` -/

lemma qpoly_aT {T : ℝ} (hT : 0 < T) :
    qpoly T (aT T) = -3 * pquart T / (T ^ 2 * (T + 1) ^ 2) := by
  unfold qpoly aT pquart
  field_simp
  ring

lemma pquart_strictMono {T T' : ℝ} (hT : 2 ≤ T) (h : T < T') : pquart T < pquart T' := by
  unfold pquart
  have h0 : 0 < T' - T := by linarith
  have : pquart T' - pquart T = (T' - T) * (4 * (T' ^ 3 + T' ^ 2 * T + T' * T ^ 2 + T ^ 3) +
      11 * (T' ^ 2 + T' * T + T ^ 2) - 26 * (T' + T) - 27) := by unfold pquart; ring
  unfold pquart at this
  have hpos : 0 < 4 * (T' ^ 3 + T' ^ 2 * T + T' * T ^ 2 + T ^ 3) +
      11 * (T' ^ 2 + T' * T + T ^ 2) - 26 * (T' + T) - 27 := by nlinarith
  nlinarith

/-- **`T_∞`**: the quartic `4T⁴+11T³-26T²-27T-6` has exactly one root in `(2,∞)`; it lies in
`(2.0851684, 2.0851685)`, and it is the unique `T > 2` with `a(T) = g(T)`. -/
theorem Tinf_spec : ∃ Tinf : ℝ, (20851684 / 10000000 : ℝ) < Tinf ∧ Tinf < 20851685 / 10000000 ∧
    pquart Tinf = 0 ∧ (∀ T, 2 < T → pquart T = 0 → T = Tinf) ∧ aT Tinf = gT Tinf ∧
    (∀ T, 2 < T → aT T = gT T → T = Tinf) ∧
    (∀ T, 2 < T → (gT T < aT T ↔ Tinf < T)) := by
  have hcont : ContinuousOn pquart (Set.Icc (20851684 / 10000000) (20851685 / 10000000)) := by
    unfold pquart; fun_prop
  have hlo : pquart (20851684 / 10000000) < 0 := by unfold pquart; norm_num
  have hhi : 0 < pquart (20851685 / 10000000) := by unfold pquart; norm_num
  obtain ⟨Tinf, ⟨h1, h2⟩, hz⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hlo.le, hhi.le⟩
  have h1' : (20851684 / 10000000 : ℝ) < Tinf := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hz; linarith
  have h2' : Tinf < 20851685 / 10000000 := by
    rcases h2.lt_or_eq with h | h
    · exact h
    · rw [h] at hz; linarith
  have huniq : ∀ T, 2 < T → pquart T = 0 → T = Tinf := by
    intro T hT hT0
    rcases lt_trichotomy T Tinf with h | h | h
    · have := pquart_strictMono hT.le h; linarith
    · exact h
    · have := pquart_strictMono (by linarith) h; linarith
  have hTinf2 : 2 < Tinf := by linarith
  -- `a(T_∞) = g(T_∞)`
  obtain ⟨-, hg, hgr, hr1, -, hfac⟩ := gT_spec hTinf2
  have haT1 : aT Tinf < 1 := by
    have := aT_strictMono (by linarith) h2'
    have h3 : aT (20851685 / 10000000) < 1 := by unfold aT; norm_num
    linarith
  have haT0 : 0 < aT Tinf := by
    have := aT_strictMono (by norm_num) (show (2 : ℝ) < Tinf by linarith)
    have h3 : (0 : ℝ) < aT 2 := by unfold aT; norm_num
    linarith
  have hginv1 : 1 < 1 / gT Tinf := by
    rw [lt_one_div (by norm_num) hg]; simp; linarith
  have hag : aT Tinf = gT Tinf := by
    have hq := qpoly_aT (show 0 < Tinf by linarith)
    rw [hz] at hq; simp at hq
    rw [hfac] at hq
    rcases mul_eq_zero.mp hq with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · linarith
  -- `a - g` is strictly increasing
  have hmono : ∀ T T', 2 < T → T < T' → aT T - gT T < aT T' - gT T' := by
    intro T T' hT h
    have := aT_strictMono (by linarith) h
    have := gT_anti hT h
    linarith
  refine ⟨Tinf, h1', h2', hz, huniq, hag, fun T hT hTe => ?_, fun T hT => ?_⟩
  · rcases lt_trichotomy T Tinf with h | h | h
    · have := hmono T Tinf hT h; linarith
    · exact h
    · have := hmono Tinf T hTinf2 h; linarith
  · constructor
    · intro hlt
      by_contra hle; push Not at hle
      rcases hle.lt_or_eq with h | h
      · have := hmono T Tinf hT h; linarith
      · rw [h] at hlt; linarith
    · intro h
      have := hmono Tinf T hTinf2 h; linarith

/-! ### The ladder thresholds `T_k` -/

lemma alpha_continuousOn : ∀ k, ContinuousOn (fun T => alpha T k) (Set.Ici 2)
  | 0 => continuous_rT.continuousOn
  | k + 1 => by
    have ih := alpha_continuousOn k
    intro T hT
    have hT2 : (2 : ℝ) ≤ T := hT
    have hm := (alpha_mem hT2 k).2
    have h1 : (T + 2) - alpha T k ≠ 0 := by linarith
    have h2 := phi_den_pos hT2 hm
    have hc1 : ContinuousWithinAt (fun T => T + 2 - alpha T k) (Set.Ici 2) T :=
      (continuousWithinAt_id.add continuousWithinAt_const).sub (ih T hT)
    have hc2 : ContinuousWithinAt (fun T => 9 / (T + 2 - alpha T k)) (Set.Ici 2) T :=
      ContinuousWithinAt.div continuousWithinAt_const hc1 h1
    have hc3 : ContinuousWithinAt (fun T => T + 2 - 9 / (T + 2 - alpha T k)) (Set.Ici 2) T :=
      (continuousWithinAt_id.add continuousWithinAt_const).sub hc2
    exact ContinuousWithinAt.div (f := fun _ => (1 : ℝ)) continuousWithinAt_const hc3
      (ne_of_gt (lt_of_lt_of_le one_pos h2))

/-- **`thm:ladder`, scalar part.** For every `k` there is a unique `T_k > 2` with
`a(T_k) = α_k(T_k)`; for `T > 2`, `a(T) > α_k(T) ⇔ T > T_k`; moreover `T_{k+1} < T_k`,
`T_k > T_∞`, and `T_k → T_∞`. -/
theorem ladder_thresholds :
    ∃ Tk : ℕ → ℝ, (∀ k, 2 < Tk k ∧ aT (Tk k) = alpha (Tk k) k ∧
        ∀ T, 2 < T → (alpha T k < aT T ↔ Tk k < T)) ∧
      StrictAnti Tk ∧
      ∃ Tinf : ℝ, (20851684 / 10000000 : ℝ) < Tinf ∧ Tinf < 20851685 / 10000000 ∧
        pquart Tinf = 0 ∧ (∀ k, Tinf < Tk k) ∧ Tendsto Tk atTop (𝓝 Tinf) := by
  -- `F_k(T) = a(T) - α_k(T)` is strictly increasing on `[2,∞)`
  have hmono : ∀ k T T', 2 ≤ T → T < T' → aT T - alpha T k < aT T' - alpha T' k := by
    intro k T T' hT h
    have := aT_strictMono (by linarith) h
    have := alpha_anti_T hT h k
    linarith
  have hex : ∀ k, ∃ T, 2 < T ∧ aT T = alpha T k := by
    intro k
    have hpos : ∀ T ∈ Set.Icc (2 : ℝ) 3, (0 : ℝ) < T := fun T hT => by linarith [hT.1]
    have h1 : ContinuousOn (fun T : ℝ => 6 / (T + 1)) (Set.Icc 2 3) :=
      ContinuousOn.div (f := fun _ => (6 : ℝ)) (g := fun T : ℝ => T + 1) continuousOn_const
        (continuousOn_id.add continuousOn_const) (fun T hT => ne_of_gt (by linarith [hpos T hT]))
    have h2 : ContinuousOn (fun T : ℝ => 3 / T) (Set.Icc 2 3) :=
      ContinuousOn.div (f := fun _ => (3 : ℝ)) (g := fun T : ℝ => T) continuousOn_const
        continuousOn_id (fun T hT => ne_of_gt (hpos T hT))
    have ha : ContinuousOn (fun T : ℝ => T + 2 - 6 / (T + 1) - 3 / T) (Set.Icc (2 : ℝ) 3) :=
      ((continuousOn_id.add continuousOn_const).sub h1).sub h2
    have e : (fun T => aT T - alpha T k) = fun T => (T + 2 - 6 / (T + 1) - 3 / T) - alpha T k := by
      funext T; simp only [aT]
    have hcont : ContinuousOn (fun T => aT T - alpha T k) (Set.Icc 2 3) := by
      rw [e]; exact ha.sub ((alpha_continuousOn k).mono fun T hT => hT.1)
    have h2 : aT 2 - alpha 2 k < 0 := by rw [alpha_two]; norm_num [aT]
    have h3 : 0 < aT 3 - alpha 3 k := by
      have := (alpha_mem (by norm_num : (2 : ℝ) ≤ 3) k).2
      have h3' : aT 3 = 5 / 2 := by norm_num [aT]
      rw [h3']; linarith
    obtain ⟨T, ⟨hT2, hT3⟩, hz⟩ := intermediate_value_Icc (by norm_num) hcont ⟨h2.le, h3.le⟩
    refine ⟨T, ?_, by simp at hz; linarith⟩
    rcases hT2.lt_or_eq with h | h
    · exact h
    · rw [← h] at hz; simp at hz; linarith
  choose Tk hTk2 hTkz using hex
  have hchar : ∀ k T, 2 < T → (alpha T k < aT T ↔ Tk k < T) := by
    intro k T hT
    constructor
    · intro hlt
      by_contra hle; push Not at hle
      rcases hle.lt_or_eq with h | h
      · have := hmono k T (Tk k) hT.le h; rw [hTkz k] at this; linarith
      · rw [h, hTkz k] at hlt; linarith
    · intro h
      have := hmono k (Tk k) T (hTk2 k).le h; rw [hTkz k] at this; linarith
  obtain ⟨Tinf, hi1, hi2, hiz, -, hag, -, hgchar⟩ := Tinf_spec
  have hTinf2 : 2 < Tinf := by linarith
  refine ⟨Tk, fun k => ⟨hTk2 k, hTkz k, hchar k⟩, ?_, Tinf, hi1, hi2, hiz, ?_, ?_⟩
  · -- strictly decreasing
    refine strictAnti_nat_of_succ_lt fun k => ?_
    have h1 : alpha (Tk k) (k + 1) < aT (Tk k) := by
      rw [hTkz k]; exact alpha_succ_lt (hTk2 k) k
    exact (hchar (k + 1) (Tk k) (hTk2 k)).mp h1
  · intro k
    have : gT (Tk k) < aT (Tk k) := by rw [hTkz k]; exact alpha_gt_g (hTk2 k) k
    exact (hgchar _ (hTk2 k)).mp this
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set T := Tinf + ε / 2 with hTdef
    have hT2 : 2 < T := by linarith
    have hgT : gT T < aT T := (hgchar T hT2).mpr (by linarith)
    have hlim := alpha_tendsto hT2
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨K, hK⟩ := hlim (aT T - gT T) (by linarith)
    refine ⟨K, fun k hk => ?_⟩
    have hk' := hK k hk
    rw [Real.dist_eq, abs_lt] at hk'
    have hlt : alpha T k < aT T := by linarith
    have h1 := (hchar k T hT2).mp hlt
    have h2 : Tinf < Tk k := by
      have : gT (Tk k) < aT (Tk k) := by rw [hTkz k]; exact alpha_gt_g (hTk2 k) k
      exact (hgchar _ (hTk2 k)).mp this
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith


/-! ### `cor:numbers` (a): the five-clique threshold `T_*` -/

def quint (T : ℝ) : ℝ := 2 * T ^ 5 - 36 * T ^ 3 + 35 * T ^ 2 + 42 * T + 9

lemma Ta_identity {T : ℝ} (hT : 0 < T) :
    T * aT T - aT T ^ 2 - 1 = -quint T / (T ^ 2 * (T + 1) ^ 2) := by
  unfold aT quint; field_simp; ring

/-- `x² - Tx + 1 = (x - r)(x - 1/r)`. -/
lemma quad_factor {T : ℝ} (hT : 2 ≤ T) (x : ℝ) :
    x ^ 2 - T * x + 1 = (x - rT T) * (x - 1 / rT T) := by
  have h := rT_quad hT
  have hr := rT_pos hT
  have hsum : rT T + 1 / rT T = T := by field_simp; nlinarith
  have e : (x - rT T) * (x - 1 / rT T) = x ^ 2 - (rT T + 1 / rT T) * x + 1 := by
    field_simp; ring
  rw [e, hsum]

/-- **`cor:numbers` (a), scalar part.** Let `T_0` be the threshold `k = 0` of
`ladder_thresholds` (`a(T) > r(T) ⇔ T > T_0`; for `B_0` this is the condition of the article
for `g_{B_0}(T) > 0`). Then `T_0` is a root of `2T⁵ - 36T³ + 35T² + 42T + 9` lying in
`(2.09823273, 2.09823274)`. -/
theorem five_clique_threshold : ∃ T0 : ℝ, 2 < T0 ∧ aT T0 = rT T0 ∧
    (∀ T, 2 < T → (rT T < aT T ↔ T0 < T)) ∧ quint T0 = 0 ∧
    (209823273 / 100000000 : ℝ) < T0 ∧ T0 < 209823274 / 100000000 := by
  obtain ⟨Tk, hTk, -, -⟩ := ladder_thresholds
  obtain ⟨h2, hz, hchar⟩ := hTk 0
  refine ⟨Tk 0, h2, hz, fun T hT => hchar T hT, ?_, ?_, ?_⟩
  · have hq := Ta_identity (show 0 < Tk 0 by linarith)
    have : Tk 0 * aT (Tk 0) - aT (Tk 0) ^ 2 - 1 = 0 := by
      rw [hz]; have := rT_quad h2.le; simp only [alpha] at this ⊢; linarith
    rw [this] at hq
    have hden : 0 < Tk 0 ^ 2 * (Tk 0 + 1) ^ 2 := by positivity
    have := (div_eq_zero_iff.mp hq.symm)
    rcases this with h | h
    · linarith
    · linarith
  · -- at `T₁ = 2.09823273`, `a(T₁) < r(T₁)`
    set T1 : ℝ := 209823273 / 100000000 with hT1
    have hT12 : (2 : ℝ) < T1 := by norm_num [hT1]
    by_contra hle; push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have hlt' := (hchar T1 hT12).mpr hlt
      have hq := Ta_identity (show (0 : ℝ) < T1 by linarith)
      have hquint : 0 < quint T1 := by norm_num [quint, hT1]
      have hneg : T1 * aT T1 - aT T1 ^ 2 - 1 < 0 := by
        rw [hq]; apply div_neg_of_neg_of_pos (by linarith) (by positivity)
      have hfac := quad_factor hT12.le (aT T1)
      have ha1 : aT T1 < 1 := by norm_num [aT, hT1]
      have hr1 := rT_lt_one hT12
      have hrpos := rT_pos hT12.le
      have hinv : 1 < 1 / rT T1 := one_lt_one_div hrpos hr1
      simp only [alpha] at hlt'
      have h1 : 0 < aT T1 - rT T1 := by linarith
      have hp := mul_pos h1 (show 0 < 1 / rT T1 - aT T1 by linarith)
      have e : (aT T1 - rT T1) * (aT T1 - 1 / rT T1) = -((aT T1 - rT T1) * (1 / rT T1 - aT T1)) := by
        ring
      have hlt0 : aT T1 ^ 2 - T1 * aT T1 + 1 < 0 := by rw [hfac, e]; linarith
      linarith
    · have := Ta_identity (show (0 : ℝ) < T1 by linarith)
      have hquint : 0 < quint T1 := by norm_num [quint, hT1]
      have h0 : T1 * aT T1 - aT T1 ^ 2 - 1 = 0 := by
        rw [← heq, hz]; have := rT_quad h2.le; simp only [alpha] at this ⊢; linarith
      rw [h0] at this
      have hden : 0 < T1 ^ 2 * (T1 + 1) ^ 2 := by positivity
      rcases div_eq_zero_iff.mp this.symm with h | h <;> linarith
  · -- at `T₂ = 2.09823274`, `a(T₂) > r(T₂)`
    set T2 : ℝ := 209823274 / 100000000 with hT2
    have hT22 : (2 : ℝ) < T2 := by norm_num [hT2]
    apply (hchar T2 hT22).mp
    simp only [alpha]
    have hq := Ta_identity (show (0 : ℝ) < T2 by linarith)
    have hquint : quint T2 < 0 := by norm_num [quint, hT2]
    have hpos : 0 < T2 * aT T2 - aT T2 ^ 2 - 1 := by
      rw [hq]; apply div_pos (by linarith) (by positivity)
    have hfac := quad_factor hT22.le (aT T2)
    have ha1 : aT T2 < 1 := by norm_num [aT, hT2]
    have hr1 := rT_lt_one hT22
    have hrpos := rT_pos hT22.le
    have hinv : 1 < 1 / rT T2 := one_lt_one_div hrpos hr1
    by_contra hc; push Not at hc
    have hp := mul_nonneg (show 0 ≤ rT T2 - aT T2 by linarith)
      (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt hc (lt_trans hr1 hinv))))
    have e : (aT T2 - rT T2) * (aT T2 - 1 / rT T2) = (rT T2 - aT T2) * (1 / rT T2 - aT T2) := by
      ring
    have hge0 : 0 ≤ aT T2 ^ 2 - T2 * aT T2 + 1 := by rw [hfac, e]; exact hp
    linarith

end IsingMinusTwo.Ladder

#print axioms IsingMinusTwo.Ladder.Tinf_spec
#print axioms IsingMinusTwo.Ladder.ladder_thresholds
#print axioms IsingMinusTwo.Ladder.qpoly_aT
#print axioms IsingMinusTwo.Ladder.five_clique_threshold
