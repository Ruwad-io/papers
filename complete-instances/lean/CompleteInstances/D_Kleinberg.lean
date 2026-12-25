/-
# Article D — `thm:kleinberg` proved (no longer an explicit hypothesis)

`KleinbergHyp` (`D_Sigma`): `(1/d) log₂ tc₂(d) → b = log₂ 3 − 2/3`.

It is deduced here from two theorems of the Lean 4 library `PaperLib` (google-deepmind/formal-papers,
Apache 2.0), ported in `CompleteInstances/Ext/PaperLib/` (see `Ext/README-EXT.md`):
* `ZMod.not_exists_tricolored_sumFree_above_exponent` (slice-rank upper bound, Ellenberg–Gijswijt /
  Blasiak et al. / Kleinberg): no tri-coloured sum-free family in `𝔽_p^n` of size
  `≥ p^{(1 − c_p + ε) n}`;
* `ZMod.exists_tricolored_sumFree_ge_rpow` (Kleinberg–Sawin–Speyer + Pebody + Norin lower bound):
  for `n` large there is one of size `≥ p^{(1 − c_p − ε) n}`;
where `c_p = ZMod.capSetExponent p = 1 − log α_p / log p`,
`α_p = inf_{0<x<1} x^{−(p−1)/3} Σ_{j<p} x^j`.

What is proved here: `α_2 = 3 · 2^{−2/3}` (so `1 − c_2 = b`), the dictionary between `PaperLib`'s
indexed families and our `tcp 2 d`, and the limit. No new hypothesis.
-/
import CompleteInstances.D_Sigma
import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.TricoloredSumFree

open Finset Filter Topology

namespace CompleteInstances

/-! ## `α_2 = 3 · 2^{-2/3}` -/

/-- `s = 2^{1/3}`. -/
noncomputable def s2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma s2_pos : 0 < s2 := Real.rpow_pos_of_pos (by norm_num) _

lemma s2_cube : s2 ^ 3 = 2 := by
  unfold s2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma cube_root_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- The value of the function at `x ∈ (0,1)`, written with `t = x^{1/3}`. -/
lemma alpha2_eval {x : ℝ} (hx : 0 < x) :
    x ^ (-(((2 : ℕ) : ℝ) - 1) / 3) * ∑ j ∈ Finset.range 2, x ^ j =
      (1 + (x ^ ((1 : ℝ) / 3)) ^ 3) / x ^ ((1 : ℝ) / 3) := by
  rw [cube_root_cube hx.le]
  have : (-(((2 : ℕ) : ℝ) - 1) / 3) = -((1 : ℝ) / 3) := by norm_num
  rw [this, Real.rpow_neg hx.le]
  simp [Finset.sum_range_succ]
  ring

lemma alpha2_lower {t : ℝ} (ht : 0 < t) : 3 / s2 ^ 2 ≤ (1 + t ^ 3) / t := by
  have hs := s2_pos
  have h3 := s2_cube
  rw [div_le_div_iff₀ (by positivity) ht]
  -- `s²(1 + t³) − 3t = s² (t − 1/s)² (t + 2/s)`, i.e. `s(1+t³)s − 3t ≥ 0` with `s³ = 2`
  have key : s2 ^ 2 * (1 + t ^ 3) - 3 * t =
      (s2 * t - 1) ^ 2 * (s2 * t + 2) / s2 := by
    field_simp
    nlinarith [h3]
  have : 0 ≤ (s2 * t - 1) ^ 2 * (s2 * t + 2) / s2 := by positivity
  nlinarith [key, this]

theorem alphaCapSet_two : ZMod.alphaCapSet 2 = 3 / s2 ^ 2 := by
  rw [ZMod.alphaCapSet_def]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    show (1 / 2 : ℝ) ^ (-(((2 : ℕ) : ℝ) - 1) / 3) * ∑ j ∈ Finset.range 2, (1 / 2 : ℝ) ^ j = _
    rw [alpha2_eval (by norm_num)]
    have hs := s2_pos
    have h3 := s2_cube
    have ht : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) = 1 / s2 := by
      unfold s2
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    rw [ht]
    field_simp
    nlinarith [h3]
  · rintro y ⟨x, hx, rfl⟩
    show 3 / s2 ^ 2 ≤ x ^ (-(((2 : ℕ) : ℝ) - 1) / 3) * ∑ j ∈ Finset.range 2, x ^ j
    rw [alpha2_eval hx.1]
    exact alpha2_lower (Real.rpow_pos_of_pos hx.1 _)

/-- `1 − c_2 = log₂ 3 − 2/3`. -/
theorem one_sub_capSetExponent_two : 1 - ZMod.capSetExponent 2 = Real.logb 2 3 - 2 / 3 := by
  rw [ZMod.capSetExponent_def, alphaCapSet_two]
  have hs := s2_pos
  have hl : Real.log s2 = Real.log 2 / 3 := by
    unfold s2; rw [Real.log_rpow (by norm_num)]; ring
  have h2 : Real.log 2 ≠ 0 := by positivity
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow, hl, Real.logb]
  push_cast
  field_simp
  ring

/-! ## Dictionary with `PaperLib`'s indexed families -/

/-- Our tri-coloured sum-free sets give `PaperLib`'s indexed families. -/
lemma isTCFam_of_isTC {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset (G × G × G)}
    (h : IsTC S) :
    ∀ i j k : Fin S.card, (S.equivFin.symm i : G × G × G).1 + (S.equivFin.symm j : G × G × G).2.1 +
      (S.equivFin.symm k : G × G × G).2.2 = 0 ↔ i = j ∧ j = k := by
  intro i j k
  rw [h _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2 _ (S.equivFin.symm k).2]
  simp only [← Subtype.ext_iff, S.equivFin.symm.apply_eq_iff_eq]

variable {d : ℕ}

/-- Upper bound: `tc₂(d) < 2^{(b+ε)d}` for `d ≥ 1`. -/
theorem tcp_two_lt {ε : ℝ} (hε : 0 < ε) (hd : 1 ≤ d) :
    (tcp 2 d : ℝ) < (2 : ℝ) ^ ((Real.logb 2 3 - 2 / 3 + ε) * d) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hS, hcard⟩ := exists_tcG (G := V 2 d)
  apply PaperLib.ZMod.not_exists_tricolored_sumFree_above_exponent (p := 2) (n := d) Nat.prime_two hd hε
  refine ⟨S.card, fun i => (S.equivFin.symm i : V 2 d × V 2 d × V 2 d).1,
    fun i => (S.equivFin.symm i : V 2 d × V 2 d × V 2 d).2.1,
    fun i => (S.equivFin.symm i : V 2 d × V 2 d × V 2 d).2.2, isTCFam_of_isTC hS, ?_⟩
  rw [one_sub_capSetExponent_two]
  have : (S.card : ℝ) = tcp 2 d := by rw [hcard]; rfl
  rw [this]; push_cast; exact hcon

/-- Lower bound: `tc₂(d) ≥ 2^{(b−ε)d}` for `d` large. -/
theorem tcp_two_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ d, N₀ ≤ d → (2 : ℝ) ^ ((Real.logb 2 3 - 2 / 3 - ε) * d) ≤ tcp 2 d := by
  obtain ⟨N₀, hN⟩ := PaperLib.ZMod.exists_tricolored_sumFree_ge_rpow (p := 2) hε
  refine ⟨N₀, fun d hd => ?_⟩
  obtain ⟨m, x, y, z, hxyz, hm⟩ := hN (n := d) hd
  rw [one_sub_capSetExponent_two] at hm
  push_cast at hm
  have hfam : IsTCFam x y z := hxyz
  obtain ⟨hinj, hTC⟩ := isTC_image_iff.1 hfam
  have hle := le_tcG hTC
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hle
  calc _ ≤ (m : ℝ) := hm
    _ ≤ tcp 2 d := by exact_mod_cast hle

/-- **`thm:kleinberg`** (`KleinbergHyp`), now a theorem. -/
theorem kleinberg : KleinbergHyp := by
  unfold KleinbergHyp
  set b := Real.logb 2 3 - 2 / 3
  have key : ∀ ε > 0, ∀ᶠ d : ℕ in atTop,
      b - ε ≤ Real.logb 2 (tcp 2 d) / d ∧ Real.logb 2 (tcp 2 d) / d ≤ b + ε := by
    intro ε hε
    obtain ⟨N₀, hN⟩ := tcp_two_ge hε
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with d hd
    have hd1 : 1 ≤ d := le_of_max_le_right hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have htc : (0 : ℝ) < tcp 2 d := by exact_mod_cast (one_le_tcp (p := 2) d)
    constructor
    · rw [le_div_iff₀ hdpos]
      have h := hN d (le_of_max_le_left hd)
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    · rw [div_le_iff₀ hdpos]
      have h := (tcp_two_lt hε hd1).le
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) htc h
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨N, hN⟩ := (key (δ / 2) (by positivity)).exists_forall_of_atTop
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := hN d hd
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `thm:main`(a), last clause, unconditionally: `σ_2 = log₂ 3 − 2/3`. -/
theorem sigma_two : sigma 2 = Real.logb 2 3 - 2 / 3 :=
  (main_a (p := 2)).2.2.2.2.2 rfl kleinberg

end CompleteInstances

#print axioms CompleteInstances.kleinberg
#print axioms CompleteInstances.sigma_two
