import RosslerNewhouse.Tangency

/-!
# The hypotheses of `Tangency.lean` are compatible

`witness` is a model that satisfies all the hypotheses `Hyp` of Proposition `pr:tang`. The leaves
are horizontal segments whose heights form a Cantor set of size `5.2e-55`, the return map is a
quadratic map near the fold, the stable leaves are vertical, and the thick set has two holes of
width `1e-87`. So the hypotheses do not contradict each other, and Proposition `pr:thick` is not
empty in this model. This says nothing about the Rössler system: there the hypotheses are the
facts verified by computer and the lemmas of the paper.
-/

open Set Filter Topology

namespace RosslerNewhouse.Tangency

open Gap

/-! ### The middle-third Cantor set -/

/-- The digit `2` or `0`. -/
noncomputable def digit (c : Bool) : ℝ := if c then 2 else 0

/-- The number with the ternary digits `digit (φ 0), digit (φ 1), …`. -/
noncomputable def cantor (φ : Sym) : ℝ := ∑' i, digit (φ i) * (1 / 3) ^ (i + 1)

lemma digit_nonneg (c : Bool) : 0 ≤ digit c := by cases c <;> norm_num [digit]

lemma digit_le (c : Bool) : digit c ≤ 2 := by cases c <;> norm_num [digit]

lemma hasSum_two : HasSum (fun i : ℕ => (2 : ℝ) * (1 / 3) ^ (i + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (2 / 3)
  convert h using 1
  · ext i; rw [pow_succ]; ring
  · norm_num

lemma summable_cantor (φ : Sym) : Summable fun i => digit (φ i) * (1 / 3 : ℝ) ^ (i + 1) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (digit_nonneg _) (by positivity))
    (fun i => mul_le_mul_of_nonneg_right (digit_le _) (by positivity)) hasSum_two.summable

lemma cantor_nonneg (φ : Sym) : 0 ≤ cantor φ :=
  tsum_nonneg fun _ => mul_nonneg (digit_nonneg _) (by positivity)

lemma cantor_le (φ : Sym) : cantor φ ≤ 1 := by
  rw [← hasSum_two.tsum_eq]
  exact (summable_cantor φ).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right (digit_le _) (by positivity)) hasSum_two.summable

lemma cantor_false : cantor (fun _ => false) = 0 := by simp [cantor, digit]

lemma cantor_true : cantor (fun _ => true) = 1 := by
  simpa [cantor, digit] using hasSum_two.tsum_eq

lemma continuous_cantor : Continuous cantor := by
  refine continuous_tsum (u := fun i : ℕ => (2 : ℝ) * (1 / 3) ^ (i + 1)) (fun i => ?_)
    hasSum_two.summable fun i φ => ?_
  · have : Continuous fun φ : Sym => digit (φ i) :=
      (continuous_of_discreteTopology (f := digit)).comp (continuous_apply i)
    exact this.mul continuous_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (digit_nonneg _) (by positivity))]
    exact mul_le_mul_of_nonneg_right (digit_le _) (by positivity)

/-- The left end of the node given by the first `n` symbols of `ω`. -/
noncomputable def pre (ω : Sym) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, digit (ω i) * (1 / 3) ^ (i + 1)

lemma cantor_child {ω η : Sym} {n : ℕ} {c : Bool} (h : η ∈ child ω n c) :
    cantor η = pre ω n + digit c * (1 / 3) ^ (n + 1) +
      (1 / 3) ^ (n + 1) * cantor (fun i => η (i + (n + 1))) := by
  have h1 := (summable_cantor η).sum_add_tsum_nat_add (n + 1)
  rw [cantor, ← h1, Finset.sum_range_succ, h.2]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h.1 i (Finset.mem_range.1 hi)]
  · rw [cantor, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [show i + (n + 1) + 1 = (i + 1) + (n + 1) by ring, pow_add _ (i + 1)]
    ring

/-- The leaf of the child `c` whose other symbols are all equal to `d`. -/
def ext (ω : Sym) (n : ℕ) (c d : Bool) : Sym :=
  fun i => if i < n then ω i else if i = n then c else d

lemma ext_mem (ω : Sym) (n : ℕ) (c d : Bool) : ext ω n c d ∈ child ω n c :=
  ⟨fun i hi => by simp [ext, hi], by simp [ext]⟩

lemma cantor_ext (ω : Sym) (n : ℕ) (c d : Bool) : cantor (ext ω n c d) =
    pre ω n + digit c * (1 / 3) ^ (n + 1) + (1 / 3) ^ (n + 1) * cantor (fun _ => d) := by
  rw [cantor_child (ext_mem ω n c d)]
  congr 3
  ext i
  simp [ext, show ¬ i + (n + 1) < n by omega, show i + (n + 1) ≠ n by omega]

lemma isLeast_child (ω : Sym) (n : ℕ) (c : Bool) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsLeast ((fun φ => κ * cantor φ) '' child ω n c)
      (κ * (pre ω n + digit c * (1 / 3) ^ (n + 1))) := by
  refine ⟨⟨ext ω n c false, ext_mem ω n c false, ?_⟩, ?_⟩
  · simp only [cantor_ext, cantor_false, mul_zero, add_zero]
  · rintro _ ⟨η, hη, rfl⟩
    simp only [cantor_child hη]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have := mul_nonneg (show (0 : ℝ) ≤ (1 / 3) ^ (n + 1) by positivity)
      (cantor_nonneg fun i => η (i + (n + 1)))
    linarith

lemma isGreatest_child (ω : Sym) (n : ℕ) (c : Bool) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsGreatest ((fun φ => κ * cantor φ) '' child ω n c)
      (κ * (pre ω n + digit c * (1 / 3) ^ (n + 1) + (1 / 3) ^ (n + 1))) := by
  refine ⟨⟨ext ω n c true, ext_mem ω n c true, ?_⟩, ?_⟩
  · simp only [cantor_ext, cantor_true, mul_one]
  · rintro _ ⟨η, hη, rfl⟩
    simp only [cantor_child hη]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have := mul_le_mul_of_nonneg_left (cantor_le fun i => η (i + (n + 1)))
      (show (0 : ℝ) ≤ (1 / 3) ^ (n + 1) by positivity)
    linarith

lemma cantor_injective : Function.Injective cantor := by
  classical
  intro φ ψ h
  by_contra hne
  have hex : ∃ i, φ i ≠ ψ i := Function.ne_iff.1 hne
  set n := Nat.find hex with hn
  have h1 : ∀ i < n, φ i = ψ i := fun i hi => not_not.1 (Nat.find_min hex hi)
  have h2 : φ n ≠ ψ n := Nat.find_spec hex
  have m1 : φ ∈ child φ n (φ n) := ⟨fun _ _ => rfl, rfl⟩
  have m2 : ψ ∈ child φ n (ψ n) := ⟨fun i hi => (h1 i hi).symm, rfl⟩
  rw [cantor_child m1, cantor_child m2] at h
  have p : (0 : ℝ) < (1 / 3) ^ (n + 1) := by positivity
  have q1 := cantor_nonneg fun i => φ (i + (n + 1))
  have q2 := cantor_nonneg fun i => ψ (i + (n + 1))
  have q3 := cantor_le fun i => φ (i + (n + 1))
  have q4 := cantor_le fun i => ψ (i + (n + 1))
  generalize (cantor fun i => φ (i + (n + 1))) = x at h q1 q3
  generalize (cantor fun i => ψ (i + (n + 1))) = y at h q2 q4
  generalize (1 / 3 : ℝ) ^ (n + 1) = q at h p
  cases h3 : φ n <;> cases h4 : ψ n <;> rw [h3, h4] at h h2 <;>
    simp only [digit, ne_eq, not_true_eq_false, Bool.false_eq_true, ite_true, ite_false] at h h2 <;>
    nlinarith

/-! ### A thick set with two holes -/

lemma hole_cases {x₀ a a' b b' x₁ e e' : ℝ} (h1 : a < a') (h3 : b < b')
    (h : IsHole (Icc x₀ a ∪ Icc a' b ∪ Icc b' x₁) e e') (h2 : a' ≤ b) (h4 : b' ≤ x₁) :
    (e = a ∧ e' = a') ∨ (e = b ∧ e' = b') := by
  obtain ⟨he, he', hlt, hgap⟩ := h
  -- a point strictly between `e` and `e'` is not in the set
  have key : ∀ s, e < s → s < e' → s ∉ Icc x₀ a ∪ Icc a' b ∪ Icc b' x₁ := by
    intro s hs1 hs2 hs
    rcases hgap s hs with h | h <;> linarith
  -- `e` is the right end of its component
  have right_end : ∀ {p q : ℝ}, Icc p q ⊆ Icc x₀ a ∪ Icc a' b ∪ Icc b' x₁ →
      e ∈ Icc p q → e = q := by
    intro p q hsub hepq
    by_contra hne
    have h5 : e < q := lt_of_le_of_ne hepq.2 hne
    have h6 : e < min q e' := lt_min h5 hlt
    refine key ((e + min q e') / 2) (by linarith) ?_ (hsub ⟨by linarith [hepq.1], ?_⟩)
    · linarith [min_le_right q e']
    · linarith [min_le_left q e']
  have s1 : Icc x₀ a ⊆ Icc x₀ a ∪ Icc a' b ∪ Icc b' x₁ := fun x hx => Or.inl (Or.inl hx)
  have s2 : Icc a' b ⊆ Icc x₀ a ∪ Icc a' b ∪ Icc b' x₁ := fun x hx => Or.inl (Or.inr hx)
  have s3 : Icc b' x₁ ⊆ Icc x₀ a ∪ Icc a' b ∪ Icc b' x₁ := fun x hx => Or.inr hx
  rcases he with (he | he) | he
  · left
    have h5 := right_end s1 he
    refine ⟨h5, ?_⟩
    rcases hgap a' (s2 ⟨le_rfl, h2⟩) with h | h
    · linarith
    · rcases he' with (h' | h') | h'
      · linarith [h'.2]
      · exact le_antisymm h h'.1
      · linarith [h'.1]
  · right
    have h5 := right_end s2 he
    refine ⟨h5, ?_⟩
    rcases hgap b' (s3 ⟨le_rfl, h4⟩) with h | h
    · linarith
    · rcases he' with (h' | h') | h'
      · linarith [h'.2]
      · linarith [h'.2]
      · exact le_antisymm h h'.1
  · exfalso
    have h5 := right_end s3 he
    rcases he' with (h' | h') | h'
    · linarith [h'.2]
    · linarith [h'.2]
    · linarith [h'.2]

/-- The model. -/
noncomputable def witness : Model where
  ys := 0
  yT := 0
  uT := 0
  L φ _ := 5.2e-55 * cantor φ
  Y y r := 0.8 * y ^ 2 + 0.585 * r
  U y _ := -1e-14 * y
  b _ _ := 0.585
  β _ _ := 0
  K := Icc (-1e-50) (-1e-54) ∪ Icc (-1e-54 + 1e-87) 1e-54 ∪ Icc (1e-54 + 1e-87) 1e-50
  Xm := -1e-50
  Xp := 1e-50
  g s _ := s
  g' _ _ := 0
  g'' _ _ := 0
  Ty _ t := 1.6 * t
  Tu _ _ := -1e-14
  Ay _ _ := 1.6
  Au _ _ := 0
  birth _ _ := 0
  pos _ s := 1e48 * s
  vel _ _ := 1e48

lemma witness_hole {e e' : ℝ} (h : IsHole witness.K e e') :
    (e = -1e-54 ∧ e' = -1e-54 + 1e-87) ∨ (e = 1e-54 ∧ e' = 1e-54 + 1e-87) :=
  hole_cases (by norm_num) (by norm_num) h (by norm_num) (by norm_num)

lemma witness_thin : witness.ThinSet where
  cont := by
    have : Continuous fun p : Sym × ℝ => 5.2e-55 * cantor p.1 :=
      continuous_const.mul (continuous_cantor.comp continuous_fst)
    exact this.continuousOn
  disj φ ψ hne y _ h := hne (cantor_injective (mul_left_cancel₀ (by norm_num) h))
  ratio ω n c y _ h := by
    have hκ : (0 : ℝ) ≤ 5.2e-55 := by norm_num
    have hp : (0 : ℝ) < (1 / 3) ^ (n + 1) := by positivity
    cases c with
    | true =>
      exfalso
      have h1 : (5.2e-55 : ℝ) * cantor (ext ω n true false) <
          5.2e-55 * cantor (ext ω n false true) :=
        h _ (ext_mem ω n true false) _ (ext_mem ω n false true)
      have h2 := lt_of_mul_lt_mul_left h1 hκ
      rw [cantor_ext, cantor_ext, cantor_false, cantor_true] at h2
      norm_num [digit] at h2
    | false =>
      have m1 := isLeast_child ω n false hκ
      have m2 := isGreatest_child ω n false hκ
      have m3 := isLeast_child ω n true hκ
      have m4 := isGreatest_child ω n true hκ
      change 6.7e-29 * (sInf ((fun φ => 5.2e-55 * cantor φ) '' child ω n true) -
          sSup ((fun φ => 5.2e-55 * cantor φ) '' child ω n false)) ≤
          sSup ((fun φ => 5.2e-55 * cantor φ) '' child ω n false) -
          sInf ((fun φ => 5.2e-55 * cantor φ) '' child ω n false) ∧
        6.7e-29 * (sInf ((fun φ => 5.2e-55 * cantor φ) '' child ω n true) -
          sSup ((fun φ => 5.2e-55 * cantor φ) '' child ω n false)) ≤
          sSup ((fun φ => 5.2e-55 * cantor φ) '' child ω n true) -
          sInf ((fun φ => 5.2e-55 * cantor φ) '' child ω n true)
      rw [m1.csInf_eq, m2.csSup_eq, m3.csInf_eq, m4.csSup_eq]
      generalize (1 / 3 : ℝ) ^ (n + 1) = q at hp
      generalize pre ω n = P
      norm_num [digit]
      constructor <;> linarith
  size y _ := by
    have h1 : IsLeast (range fun φ => (5.2e-55 : ℝ) * cantor φ) 0 := by
      refine ⟨⟨fun _ => false, by simp [cantor_false]⟩, ?_⟩
      rintro _ ⟨φ, rfl⟩
      exact mul_nonneg (by norm_num) (cantor_nonneg φ)
    have h2 : IsGreatest (range fun φ => (5.2e-55 : ℝ) * cantor φ) 5.2e-55 := by
      refine ⟨⟨fun _ => true, by simp [cantor_true]⟩, ?_⟩
      rintro _ ⟨φ, rfl⟩
      exact mul_le_of_le_one_right (by norm_num) (cantor_le φ)
    change 5.0e-55 ≤ sSup (range fun φ => (5.2e-55 : ℝ) * cantor φ) -
        sInf (range fun φ => (5.2e-55 : ℝ) * cantor φ) ∧
      sSup (range fun φ => (5.2e-55 : ℝ) * cantor φ) -
        sInf (range fun φ => (5.2e-55 : ℝ) * cantor φ) ≤ 5.3e-55
    rw [h1.csInf_eq, h2.csSup_eq]
    norm_num
  logLip φ ψ _ y _ y' _ := by
    simp only [witness, sub_self, abs_zero]
    positivity

lemma witness_stable : witness.StableLeaves where
  compact := (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
  cont := continuous_fst.continuousOn
  through _ _ := rfl
  disj s _ t _ := by
    rcases eq_or_ne s t with h | h
    · exact Or.inr fun _ _ => h
    · exact Or.inl fun _ _ => h
  deriv _ _ _ _ := hasDerivWithinAt_const _ _ _
  deriv2 _ _ _ _ := hasDerivWithinAt_const _ _ _
  slope _ _ _ _ := by simp [witness]
  curv _ _ _ _ := by norm_num [witness]

lemma witness_holes : witness.Holes where
  deriv n s _ := by simpa [witness] using (hasDerivAt_id s).const_mul (1e48 : ℝ)
  subset := by
    rintro s ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;>
      norm_num [witness] at h1 h2 ⊢ <;> linarith
  length e e' h := by
    rcases witness_hole h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [witness, abs_le]
  growth _ _ _ _ _ := by norm_num [witness]
  right_arc e e' f f' hU hV hUV _ := by
    rcases witness_hole hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases witness_hole hV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at hUV
    · refine ⟨1e-87, by norm_num, by norm_num, ?_, ?_, ?_⟩
      · refine le_trans ?_ (le_abs_self _); norm_num [witness]
      · intro s _ s' _; norm_num [witness]
      · intro u _; norm_num [witness]
    · norm_num at hUV
    · norm_num at hUV
  left_arc e e' f f' hU hV hUV _ := by
    rcases witness_hole hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases witness_hole hV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at hUV
    · refine ⟨0, by norm_num, by norm_num, ?_, ?_, ?_⟩
      · refine le_trans ?_ (le_abs_self _); norm_num [witness]
      · intro s _ s' _; norm_num [witness]
      · intro u _; norm_num [witness]
    · norm_num at hUV
    · norm_num at hUV
  width e e' h u _ := by
    rcases witness_hole h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [witness]

lemma witness_fold : witness.Fold where
  contY := by
    have : Continuous fun p : ℝ × ℝ => (0.8 : ℝ) * p.1 ^ 2 + 0.585 * p.2 := by fun_prop
    exact this.continuousOn
  contU := by
    have : Continuous fun p : ℝ × ℝ => (-1e-14 : ℝ) * p.1 := by fun_prop
    exact this.continuousOn
  derivY y _ r _ := by
    simpa [witness] using ((hasDerivAt_id r).const_mul (0.585 : ℝ)).const_add (0.8 * y ^ 2)
  derivU y _ r _ := hasDerivAt_const _ _
  beta _ _ _ _ := by norm_num [witness]
  form := ⟨0.585, by constructor <;> norm_num, fun _ _ _ _ _ _ => by norm_num [witness]⟩
  startU φ := by norm_num [witness]
  startY φ := by
    have h1 := cantor_nonneg φ
    have h2 := cantor_le φ
    change |(0.8 : ℝ) * 0 ^ 2 + 0.585 * (5.2e-55 * cantor φ) - 0| ≤ 4e-55
    rw [abs_le]
    constructor <;> norm_num <;> linarith
  tangY φ t _ := by
    have h := (((hasDerivAt_pow 2 t).const_mul (0.8 : ℝ)).add_const
      (0.585 * (5.2e-55 * cantor φ))).hasDerivWithinAt (s := win)
    simp only [witness, zero_add]
    exact h.congr_deriv (by norm_num; ring)
  tangU φ t _ := by
    have h := ((hasDerivAt_id t).const_mul (-1e-14 : ℝ)).hasDerivWithinAt (s := win)
    simp only [witness, zero_add]
    simpa using h
  accY φ t _ := by
    have h := ((hasDerivAt_id t).const_mul (1.6 : ℝ)).hasDerivWithinAt (s := win)
    simpa [witness] using h
  accU φ t _ := hasDerivWithinAt_const _ _ _
  Ay_mem _ _ _ := by constructor <;> norm_num [witness]
  Au_le _ _ _ := by norm_num [witness]
  Tu_le _ _ _ := by norm_num [witness, abs_le]
  T_ne _ _ _ _ := by norm_num [witness]
  small _ _ _ := by norm_num [witness, Model.Delta']

lemma witness_ends : witness.Ends where
  left_mem := Or.inl (Or.inl ⟨le_rfl, by norm_num [witness]⟩)
  right_mem := Or.inr ⟨by norm_num [witness], le_rfl⟩
  left := by norm_num [witness]
  right := by norm_num [witness]

/-- The model satisfies all the hypotheses of Proposition `pr:tang`. -/
theorem witness_hyp : witness.Hyp :=
  ⟨witness_thin, witness_stable, witness_holes, witness_fold, witness_ends⟩

/-- The hypotheses are compatible with the existence of two different holes. -/
theorem hyp_consistent : ∃ D : Model, D.Hyp ∧ ∃ e e' f f', IsHole D.K e e' ∧ IsHole D.K f f' ∧
    e' < f := by
  refine ⟨witness, witness_hyp, -1e-54, -1e-54 + 1e-87, 1e-54, 1e-54 + 1e-87, ?_, ?_, by norm_num⟩
  · refine ⟨Or.inl (Or.inl ⟨by norm_num, le_rfl⟩), Or.inl (Or.inr ⟨le_rfl, by norm_num⟩),
      by norm_num, ?_⟩
    rintro s ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h2
    · exact Or.inr h1
    · refine Or.inr (le_trans ?_ h1); norm_num
  · refine ⟨Or.inl (Or.inr ⟨by norm_num, le_rfl⟩), Or.inr ⟨le_rfl, by norm_num⟩, by norm_num, ?_⟩
    rintro s ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · refine Or.inl (h2.trans ?_); norm_num
    · exact Or.inl h2
    · exact Or.inr h1

end RosslerNewhouse.Tangency
