import HenonNewhouse.Recursion

/-!
# Uniform growth, and the recursion for the contracted direction

This file contains the parts of Lemma 5.7 (label `le:healthy`), Lemma 6.1 (`le:growth`) and Lemma
9.1 (`le:contr`) that do not depend on the plane geometry of the leaves.

An orbit is cut into *pieces* of three kinds, as in the proof of Lemma 6.1: trips outside `Z`;
blocks that start at `|D| ≥ 2.54e-4`, or at a point with `σ(E(F(q))) ∉ [0.27, 0.46]`; and blocks
that start on a line at distance at most `d₀` from its fold. The starts of the blocks of the third
kind are the *arrivals*. "We cut the orbit at every arrival, also if it is not a stop." The facts
(C2), (C3), (C6), (C8) on the pieces are the hypotheses; the lengths of the tangent vectors are
positive real numbers `f t`.
-/

open Finset

namespace HenonNewhouse.Growth

/-- The three kinds of pieces of an orbit. -/
inductive Kind
  /-- a trip outside `Z` -/
  | trip
  /-- a block that starts at `|D| ≥ 2.54e-4` -/
  | block
  /-- a block that starts on a line, at distance at most `d₀` from its fold -/
  | line
  deriving DecidableEq

/-! ### Pieces -/

lemma mul_le_one_aux {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy0 hx).trans hy

lemma exists_piece {s : ℕ → ℕ} {K p : ℕ} (hp : p < K) {j : ℕ} (h1 : s p ≤ j) (h2 : j ≤ s K) :
    ∃ q, p ≤ q ∧ q < K ∧ s q ≤ j ∧ j ≤ s (q + 1) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | h
    · rcases le_total j (s K) with h3 | h3
      · obtain ⟨q, a, b, c, d⟩ := ih h h3
        exact ⟨q, a, by omega, c, d⟩
      · exact ⟨K, h.le, by omega, h3, h2⟩
    · subst h
      exact ⟨p, le_rfl, by omega, h1, h2⟩

lemma mono_of_lt {s : ℕ → ℕ} {K : ℕ} (hs : ∀ k < K, s k < s (k + 1)) {p q : ℕ} (hpq : p ≤ q)
    (hq : q ≤ K) : s p ≤ s q := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q _ ih => exact (ih (by omega)).trans (hs q (by omega)).le

/-! ### Condition (H1) for old vectors: Lemma 5.7 (label `le:healthy`) -/

/-- The numbers of condition (H1) of Definition 3.5 (label `de:healthy`): `G_k = 10` for `k ≤ 13`
and `G_k = 10^(6 + 4⌊k/22⌋)` for `k ≥ 14`. -/
def G (k : ℕ) : ℝ := if k ≤ 13 then 10 else 10 ^ (6 + 4 * (k / 22))

/-- "`8200 · 5900^⌊k/22⌋ ≤ G_k`" for `k ≥ 20`. -/
theorem past_le_G {k : ℕ} (hk : 20 ≤ k) : (8200 : ℝ) * 5900 ^ (k / 22) ≤ G k := by
  rw [G, ite_eq_right (by omega), pow_add, pow_mul]
  gcongr <;> norm_num

/-- "The quotient is at most `G_{k-j} · 5900^⌊j/22⌋ ≤ G_k`, because `5900 < 10⁴`." Here `i = k - j`.
-/
theorem G_mul_le {i j : ℕ} (h : 20 ≤ i + j) : G i * 5900 ^ (j / 22) ≤ G (i + j) := by
  have h1 : (5900 : ℝ) ^ (j / 22) ≤ 10 ^ (4 * (j / 22)) := by
    rw [pow_mul]; gcongr; norm_num
  rw [G, G, ite_eq_right (show ¬ i + j ≤ 13 by omega)]
  split_ifs with h2
  · calc (10 : ℝ) * 5900 ^ (j / 22) ≤ 10 ^ 1 * 10 ^ (4 * (j / 22)) := by
          rw [pow_one]; gcongr
      _ = 10 ^ (1 + 4 * (j / 22)) := (pow_add _ _ _).symm
      _ ≤ 10 ^ (6 + 4 * ((i + j) / 22)) := pow_le_pow_right₀ (by norm_num) (by omega)
  · calc (10 : ℝ) ^ (6 + 4 * (i / 22)) * 5900 ^ (j / 22)
        ≤ 10 ^ (6 + 4 * (i / 22)) * 10 ^ (4 * (j / 22)) := by gcongr
      _ = 10 ^ (6 + 4 * (i / 22) + 4 * (j / 22)) := (pow_add _ _ _).symm
      _ ≤ 10 ^ (6 + 4 * ((i + j) / 22)) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The computation in the proof of **Lemma 5.7** (label `le:healthy`), for vectors at least 20
steps old. "A piece ends with a vector at least as long as at its start, except for some stops after
at least 22 steps, where the vector is divided by at most 5900" (`hend`). For the piece that
contains the time `t` (`hin`): "if the piece ends with a stop, the vector `k` steps earlier is at
most 8200 times the vector at this stop"; "if the piece ends with a trip, the point is healthy when
it leaves `Z`, and no vector becomes shorter during the trip", so the vector is at most `G_i` times
the vector at the end of the piece, `i` steps later. The conclusion is condition (H1) for
`k ≥ 20`. -/
theorem healthy_old {f : ℕ → ℝ} {s : ℕ → ℕ} {m : ℕ} (hpos : ∀ t, 0 < f t)
    (hs : ∀ k < m, s k < s (k + 1))
    (hin : ∀ k < m, ∀ t, s k ≤ t → t ≤ s (k + 1) → f t ≤ 8200 * f (s (k + 1)) ∨
      f t ≤ G (s (k + 1) - t) * f (s (k + 1)))
    (hend : ∀ k < m, f (s k) ≤ f (s (k + 1)) ∨
      (s k + 22 ≤ s (k + 1) ∧ f (s k) ≤ 5900 * f (s (k + 1))))
    {t : ℕ} (ht : s 0 ≤ t) (htm : t ≤ s m) (hk : 20 ≤ s m - t) :
    f t ≤ G (s m - t) * f (s m) := by
  have hb : ∀ l ≤ m, ∀ p ≤ l, ∃ q, 22 * q ≤ s l - s p ∧ f (s p) ≤ 5900 ^ q * f (s l) := by
    intro l
    induction l with
    | zero => intro _ p hp; exact ⟨0, by simp, by rw [Nat.le_zero.1 hp]; simp⟩
    | succ l ih =>
      intro hl p hp
      rcases Nat.le_succ_iff.1 hp with h | h
      · obtain ⟨q, h1, h2⟩ := ih (by omega) p h
        have h3 := mono_of_lt hs h (by omega)
        have h4 := hs l (by omega)
        rcases hend l (by omega) with h5 | ⟨h5, h6⟩
        · exact ⟨q, by omega, h2.trans (by gcongr)⟩
        · refine ⟨q + 1, by omega, h2.trans ?_⟩
          rw [pow_succ, mul_assoc]
          gcongr
      · subst h
        exact ⟨0, by simp, by simp⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  obtain ⟨p, -, hp, h1, h2⟩ := exists_piece hm ht htm
  obtain ⟨q, h3, h4⟩ := hb m le_rfl (p + 1) (by omega)
  have h5 : q ≤ (s m - t) / 22 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  rcases hin p hp t h1 h2 with h6 | h6
  swap
  · have h7 : s (p + 1) ≤ s m := mono_of_lt hs (by omega) le_rfl
    have h8 : q ≤ (s m - s (p + 1)) / 22 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
    have h9 : 0 ≤ G (s (p + 1) - t) := by unfold G; split_ifs <;> positivity
    have h10 := G_mul_le (i := s (p + 1) - t) (j := s m - s (p + 1)) (by omega)
    rw [show s (p + 1) - t + (s m - s (p + 1)) = s m - t by omega] at h10
    calc f t ≤ G (s (p + 1) - t) * f (s (p + 1)) := h6
      _ ≤ G (s (p + 1) - t) * (5900 ^ q * f (s m)) := by gcongr
      _ ≤ G (s (p + 1) - t) * (5900 ^ ((s m - s (p + 1)) / 22) * f (s m)) := by
          have := (hpos (s m)).le
          gcongr
          norm_num
      _ = G (s (p + 1) - t) * 5900 ^ ((s m - s (p + 1)) / 22) * f (s m) := by ring
      _ ≤ G (s m - t) * f (s m) := mul_le_mul_of_nonneg_right h10 (hpos _).le
  calc f t ≤ 8200 * f (s (p + 1)) := h6
    _ ≤ 8200 * (5900 ^ q * f (s m)) := by gcongr
    _ ≤ 8200 * (5900 ^ ((s m - t) / 22) * f (s m)) := by
        have := (hpos (s m)).le
        gcongr
        norm_num
    _ = 8200 * 5900 ^ ((s m - t) / 22) * f (s m) := by ring
    _ ≤ G (s m - t) * f (s m) := mul_le_mul_of_nonneg_right (past_le_G hk) (hpos _).le

/-! ### Number of arrivals -/

/-- The number of arrivals among the starts of the pieces `k + 1, …, l`. -/
def arrivals (kind : ℕ → Kind) (k l : ℕ) : ℕ := ((Ioc k l).filter fun i => kind i = .line).card

variable {kind : ℕ → Kind}

lemma arrivals_self (k : ℕ) : arrivals kind k k = 0 := by simp [arrivals]

lemma arrivals_add {k l m : ℕ} (h1 : k ≤ l) (h2 : l ≤ m) :
    arrivals kind k l + arrivals kind l m = arrivals kind k m := by
  unfold arrivals
  rw [← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc h1 h2]
  refine disjoint_filter_filter (disjoint_left.2 fun i hi hi' => ?_)
  have := (mem_Ioc.1 hi).2
  have := (mem_Ioc.1 hi').1
  omega

lemma arrivals_eq_one {k l : ℕ} (hkl : k < l) (hl : kind l = .line)
    (h : ∀ i, k < i → i < l → kind i ≠ .line) : arrivals kind k l = 1 := by
  unfold arrivals
  rw [card_eq_one]
  refine ⟨l, ?_⟩
  ext i
  simp only [mem_filter, mem_Ioc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra h4
    exact h i h1 (by omega) h3
  · rintro rfl
    exact ⟨⟨hkl, le_rfl⟩, hl⟩

/-- The arrival before the arrival `l`. -/
lemma exists_prev {k l : ℕ} (hkl : k < l) (hk : kind k = .line) :
    ∃ p, k ≤ p ∧ p < l ∧ kind p = .line ∧ ∀ i, p < i → i < l → kind i ≠ .line := by
  have hne : ((Ico k l).filter fun i => kind i = .line).Nonempty :=
    ⟨k, by simp [hkl, hk]⟩
  have hmem := max'_mem _ hne
  simp only [mem_filter, mem_Ico] at hmem
  refine ⟨_, hmem.1.1, hmem.1.2, hmem.2, fun i h1 h2 h3 => ?_⟩
  have := le_max' ((Ico k l).filter fun i => kind i = .line) i
    (by simp only [mem_filter, mem_Ico]; exact ⟨⟨by omega, h2⟩, h3⟩)
  omega

/-- The first arrival at or after `p`. -/
lemma exists_first {p q : ℕ} (h : ∃ i, p ≤ i ∧ i < q ∧ kind i = .line) :
    ∃ k, p ≤ k ∧ k < q ∧ kind k = .line ∧ ∀ i, p ≤ i → i < k → kind i ≠ .line := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2,
    fun i h1 h2 h3 => Nat.find_min h h2 ⟨h1, h2.trans (Nat.find_spec h).2.1, h3⟩⟩

/-- The arrival number `r` after the arrival `k`. -/
lemma exists_nth {k l r : ℕ} (hk : kind k = .line) (hl : kind l = .line) (hkl : k ≤ l)
    (hr : r ≤ arrivals kind k l) :
    ∃ p, k ≤ p ∧ p ≤ l ∧ kind p = .line ∧ arrivals kind k p = r := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases hr.eq_or_lt with h | h
    · exact ⟨l, hkl, le_rfl, hl, h.symm⟩
    · have h1 : k < l := by
        rcases hkl.eq_or_lt with h2 | h2
        · subst h2; rw [arrivals_self] at h; omega
        · exact h2
      obtain ⟨p, a, b, c, d⟩ := exists_prev h1 hk
      have h2 := arrivals_add (kind := kind) a b.le
      rw [arrivals_eq_one b hl d] at h2
      obtain ⟨p', a', b', c', d'⟩ := ih p b c a (by omega)
      exact ⟨p', a', by omega, c', d'⟩

/-! ### The rate `ν₀` -/

/-- The number
`ν₀ = min_{t' ≥ 1} max(ln(1.89·1.25), ln(1.25 C) + t'/10)/(t' + 36)` of the proof of
Lemma 6.1 (label `le:growth`); here `t' = t + 1`. -/
@[irreducible] noncomputable def nu0 (C : ℝ) : ℝ :=
  ⨅ t : ℕ, max (Real.log (1.89 * 1.25)) (Real.log (1.25 * C) + ((t : ℝ) + 1) / 10) /
    ((t : ℝ) + 1 + 36)

lemma log_pos' : 0 < Real.log (1.89 * 1.25) := Real.log_pos (by norm_num)

lemma nu0_le (C : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    nu0 C * (x + 36) ≤ max (Real.log (1.89 * 1.25)) (Real.log (1.25 * C) + (x : ℝ) / 10) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hx
  have hb : BddBelow (Set.range fun t : ℕ =>
      max (Real.log (1.89 * 1.25)) (Real.log (1.25 * C) + ((t : ℝ) + 1) / 10) /
        ((t : ℝ) + 1 + 36)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact div_nonneg (log_pos'.le.trans (le_max_left _ _)) (by positivity)
  have h := ciInf_le hb t
  rw [← nu0] at h
  rw [le_div_iff₀ (by positivity)] at h
  push_cast
  exact h

lemma iInf_pos_aux {A b : ℝ} (hA0 : 0 < A) :
    0 < ⨅ t : ℕ, max A (b + ((t : ℝ) + 1) / 10) / ((t : ℝ) + 1 + 36) := by
  have h0 : 0 < min (A / (20 * |b| + 37)) (1 / 740) := by positivity
  refine lt_of_lt_of_le h0 (le_ciInf fun t => ?_)
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rcases le_total (t : ℝ) (20 * |b|) with h | h
  · refine (min_le_left _ _).trans ?_
    refine div_le_div₀ (hA0.le.trans (le_max_left _ _)) (le_max_left _ _) (by positivity) ?_
    linarith
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 := le_max_right A (b + ((t : ℝ) + 1) / 10)
    have h2 := neg_abs_le b
    linarith

/-- "`ν₀ > 0`". -/
theorem nu0_pos (C : ℝ) : 0 < nu0 C := by
  unfold nu0
  exact iInf_pos_aux log_pos'

/-- "`ν₀ < 1/10` because `C ≤ 1`". The bound `C ≤ 1` follows from the definition of `C` in (C2)(2):
take `n = 0`. -/
theorem nu0_lt {C : ℝ} (hC : 0 < C) (hC1 : C ≤ 1) : nu0 C < 1 / 10 := by
  have h := nu0_le C le_rfl
  have h1 : Real.log (1.89 * 1.25) ≤ 1.4 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h2 : Real.log (1.25 * C) ≤ 0.25 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h3 : max (Real.log (1.89 * 1.25)) (Real.log (1.25 * C) + ((1 : ℕ) : ℝ) / 10) ≤ 1.4 := by
    refine max_le h1 ?_
    norm_num at h2 ⊢
    linarith
  have h4 := h.trans h3
  norm_num at h4 ⊢
  linarith

/-- "A trip followed by such a block has a factor at least `e^{ν₀ t}`", where `t` is the number of
its steps. Here the trip has `x` steps, and the block has at most 36 steps and a factor at least
`1.25`. -/
lemma exp_nu0_le {C : ℝ} (hC : 0 < C) {x : ℕ} (hx : 1 ≤ x) :
    Real.exp (nu0 C * (x + 36)) ≤ 1.25 * max 1.89 (C * Real.exp (x / 10)) := by
  refine (Real.exp_le_exp.2 (nu0_le C hx)).trans ?_
  rcases le_total (Real.log (1.89 * 1.25)) (Real.log (1.25 * C) + (x : ℝ) / 10) with h | h
  · rw [max_eq_right h, Real.exp_add, Real.exp_log (by positivity), mul_assoc]
    gcongr
    exact le_max_right _ _
  · rw [max_eq_left h, Real.exp_log (by norm_num), mul_comm]
    gcongr
    exact le_max_left _ _

/-! ### Uniform growth -/

/-- The decomposition of an orbit into pieces, for Lemma 6.1 (label `le:growth`). The orbit is
followed from the time `s 0` to the time `s K`; the piece `k < K` goes from the time `s k` to the
time `s (k+1)`, and `f t` is the length of the tangent vector at time `t`. The growth over the whole
last piece is not used, because this piece can be interrupted. -/
structure Decomp (C B : ℝ) (f : ℕ → ℝ) (K : ℕ) (s : ℕ → ℕ) (kind : ℕ → Kind) : Prop where
  /-- Tangent vectors are not zero. -/
  pos : ∀ t, 0 < f t
  /-- The pieces have positive lengths. -/
  lt : ∀ k < K, s k < s (k + 1)
  /-- `B` bounds the norm of `DF⁻¹` on the compact set `F(Q)`: "this costs a constant factor". -/
  step : ∀ t < s K, f t ≤ B * f (t + 1)
  /-- (C2)(2): "If the orbit stays outside `Z`, the vector grows at least like `C e^{n/10}`"; and
  "(C2) holds from every time of the trip on". -/
  trip_growth : ∀ k < K, kind k = .trip → ∀ i j, s k ≤ i → i ≤ j → j ≤ s (k + 1) →
    C * Real.exp (((j : ℝ) - i) / 10) * f i ≤ f j
  /-- (C2)(2): "At the arrival in `Z` the vector is at least `1.89` times longer than at any earlier
  time of the trip". -/
  trip_end : ∀ k, k + 1 < K → kind k = .trip → 1.89 * f (s k) ≤ f (s (k + 1))
  /-- A trip ends in `Z`, where a block starts. -/
  trip_next : ∀ k, k + 1 < K → kind k = .trip → kind (k + 1) ≠ .trip
  /-- (C3)(1): "The point leaves `Z` after at most 36 steps." -/
  block_len : ∀ k < K, kind k = .block → s (k + 1) ≤ s k + 36
  /-- (C3)(1): "its vector has grown by a factor at least `1.25`" when the point leaves `Z`, and by
  "a factor at least `2.46`" at an earlier arrival. -/
  block_end : ∀ k, k + 1 < K → kind k = .block → 1.25 * f (s k) ≤ f (s (k + 1))
  /-- A block of the second kind ends outside `Z` or at an arrival, because "we cut the orbit at
  every arrival". -/
  block_next : ∀ k, k + 1 < K → kind k = .block → kind (k + 1) ≠ .block
  /-- (C6)(1): "The point leaves `Z` after at most 57 steps." -/
  line_len : ∀ k < K, kind k = .line → s (k + 1) ≤ s k + 57
  /-- (C8) for `k = 5`: five consecutive arrivals "multiply the vector by at least `Y₅/d₀ > 4`". -/
  gain : ∀ k l, k < l → l < K → kind k = .line → kind l = .line → arrivals kind k l = 5 →
    1.3e-3 / 3e-4 * f (s k) ≤ f (s l)

section growth

variable {C B : ℝ} {f : ℕ → ℝ} {K : ℕ} {s : ℕ → ℕ}

lemma comp_growth {c d r u v x y z : ℝ} (hd : 0 ≤ d) (h1 : c * Real.exp (r * u) * x ≤ y)
    (h2 : d * Real.exp (r * v) * y ≤ z) : c * d * Real.exp (r * (u + v)) * x ≤ z := by
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1
    (mul_nonneg hd (Real.exp_pos (r * v)).le)).trans h2)
  rw [mul_add, Real.exp_add]; ring

/-- The constant lost inside one piece. -/
@[irreducible] noncomputable def c1 (C B : ℝ) : ℝ := C * (B⁻¹) ^ 57 * Real.exp (-5.7)

lemma c1_pos (hC : 0 < C) (hB : 1 ≤ B) : 0 < c1 C B := by
  have : 0 < B := by linarith
  unfold c1; positivity

lemma c1_le (hC1 : C ≤ 1) (hB : 1 ≤ B) : c1 C B ≤ 1 := by
  have h1 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
  have h2 : (B⁻¹) ^ 57 ≤ 1 := pow_le_one₀ (by positivity) h1
  have h3 : Real.exp (-5.7) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  unfold c1
  exact mul_le_one_aux (mul_le_one_aux hC1 (by positivity) h2) (Real.exp_pos _).le h3

lemma back (h : Decomp C B f K s kind) (hB : 1 ≤ B) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s K) :
    f i ≤ B ^ (j - i) * f j := by
  have hB0 : 0 < B := by linarith
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    rw [Nat.succ_sub hij, pow_succ, mul_assoc]
    gcongr
    exact h.step j (by omega)

/-- "If `i` is in a block, at most 57 steps remain ..., and this costs a constant factor. If `i` is
in a trip, (C2) holds from every time of the trip on." -/
lemma inside (h : Decomp C B f K s kind) (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) {r : ℝ}
    (hr : r ≤ 1 / 10) {k : ℕ} (hk : k < K) {i j : ℕ} (hi : s k ≤ i) (hij : i ≤ j)
    (hj : j ≤ s (k + 1)) : c1 C B * Real.exp (r * ((j : ℝ) - i)) * f i ≤ f j := by
  have hB0 : 0 < B := by linarith
  have hji : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 hij)
  have hfi := h.pos i
  have key : s (k + 1) ≤ s k + 57 → c1 C B * Real.exp (r * ((j : ℝ) - i)) * f i ≤ f j := by
    intro hlen
    have h1 : j - i ≤ 57 := by omega
    have h2 := back h hB hij (hj.trans (mono_of_lt h.lt (by omega) le_rfl))
    have h3 : f i ≤ B ^ 57 * f j :=
      h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB h1) (h.pos j).le)
    have h4 : (j : ℝ) - i ≤ 57 := by
      have : (j : ℝ) ≤ i + 57 := by exact_mod_cast (by omega : j ≤ i + 57)
      linarith
    have h5 : Real.exp (-5.7) * Real.exp (r * ((j : ℝ) - i)) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have : r * ((j : ℝ) - i) ≤ 1 / 10 * 57 :=
        (mul_le_mul_of_nonneg_right hr hji).trans (by gcongr)
      norm_num at this ⊢
      linarith
    calc c1 C B * Real.exp (r * ((j : ℝ) - i)) * f i
        = C * (Real.exp (-5.7) * Real.exp (r * ((j : ℝ) - i))) * ((B⁻¹) ^ 57 * f i) := by
          unfold c1; ring
      _ ≤ 1 * 1 * ((B⁻¹) ^ 57 * f i) := by gcongr
      _ ≤ 1 * 1 * ((B⁻¹) ^ 57 * (B ^ 57 * f j)) := by gcongr
      _ = f j := by
          rw [← mul_assoc ((B⁻¹) ^ 57), ← mul_pow, inv_mul_cancel₀ hB0.ne']; simp
  rcases hkind : kind k with _ | _ | _
  · refine le_trans ?_ (h.trip_growth k hk hkind i j hi hij hj)
    refine mul_le_mul_of_nonneg_right ?_ hfi.le
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC.le
    · unfold c1
      have h1 : (B⁻¹) ^ 57 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hB)
      have h3 : Real.exp (-5.7) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      rw [mul_assoc]
      exact mul_le_of_le_one_right hC.le (mul_le_one_aux h1 (Real.exp_pos _).le h3)
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (hr.trans (by norm_num)) hji
  · exact key (by have := h.block_len k hk hkind; omega)
  · exact key (h.line_len k hk hkind)

/-- The constant lost on a sequence of trips and blocks of the second kind. -/
@[irreducible] noncomputable def c2 (C : ℝ) : ℝ := Real.exp (-(36 * nu0 C)) / 1.25

lemma c2_pos (C : ℝ) : 0 < c2 C := by unfold c2; positivity

lemma c2_le (C : ℝ) : c2 C ≤ 1 := by
  have := nu0_pos C
  have : Real.exp (-(36 * nu0 C)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold c2
  rw [div_le_one (by norm_num)]
  linarith

/-- "And then only trips and blocks of the second kind." Growth on such a sequence of pieces. -/
lemma gap (h : Decomp C B f K s kind) (hC : 0 < C) {m k : ℕ} (hmk : m ≤ k) (hk : k < K)
    (hno : ∀ i, m ≤ i → i < k → kind i ≠ .line) :
    c2 C * Real.exp (nu0 C * ((s k : ℝ) - s m)) * f (s m) ≤ f (s k) := by
  have hν := nu0_pos C
  have hfm := h.pos (s m)
  set a := Real.exp (-(36 * nu0 C)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a * Real.exp (nu0 C * 36) = 1 := by
    rw [ha, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have key : (m < k ∧ kind (k - 1) = .trip ∧
        a * Real.exp (nu0 C * ((s k : ℝ) + 36 - s m)) * f (s m) ≤ 1.25 * f (s k)) ∨
      ((m = k ∨ kind (k - 1) = .block) ∧
        a * Real.exp (nu0 C * ((s k : ℝ) - s m)) * f (s m) ≤ f (s k)) := by
    induction k, hmk using Nat.le_induction with
    | base =>
      right
      refine ⟨Or.inl rfl, ?_⟩
      rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      refine mul_le_of_le_one_left hfm.le (Real.exp_le_one_iff.2 (by linarith))
    | succ k hmk ih =>
      have ih := ih (by omega) fun i h1 h2 => hno i h1 (by omega)
      have hsk : (s k : ℝ) + 1 ≤ s (k + 1) := by exact_mod_cast h.lt k (by omega)
      have hfk := h.pos (s k)
      rw [Nat.add_sub_cancel]
      rcases hkind : kind k with _ | _ | _
      · left
        refine ⟨by omega, rfl, ?_⟩
        rcases ih with ⟨h1, h2, -⟩ | ⟨-, h2⟩
        · have := h.trip_next (k - 1) (by omega) h2
          rw [Nat.sub_add_cancel (by omega)] at this
          exact absurd hkind this
        · have hx : 1 ≤ s (k + 1) - s k := by have := h.lt k (by omega); omega
          have h3 := exp_nu0_le hC hx
          have e1 : ((s (k + 1) - s k : ℕ) : ℝ) = (s (k + 1) : ℝ) - s k :=
            Nat.cast_sub (h.lt k (by omega)).le
          rw [e1] at h3
          have h4 : max 1.89 (C * Real.exp (((s (k + 1) : ℝ) - s k) / 10)) * f (s k) ≤
              f (s (k + 1)) := by
            rcases max_choice 1.89 (C * Real.exp (((s (k + 1) : ℝ) - s k) / 10)) with h5 | h5
            · rw [h5]; exact h.trip_end k hk hkind
            · rw [h5]
              exact h.trip_growth k (by omega) hkind _ _ le_rfl (h.lt k (by omega)).le le_rfl
          calc a * Real.exp (nu0 C * ((s (k + 1) : ℝ) + 36 - s m)) * f (s m)
              = Real.exp (nu0 C * ((s (k + 1) : ℝ) - s k + 36)) *
                  (a * Real.exp (nu0 C * ((s k : ℝ) - s m)) * f (s m)) := by
                have : nu0 C * ((s (k + 1) : ℝ) + 36 - s m) =
                  nu0 C * ((s (k + 1) : ℝ) - s k + 36) + nu0 C * ((s k : ℝ) - s m) := by ring
                rw [this, Real.exp_add]; ring
            _ ≤ (1.25 * max 1.89 (C * Real.exp (((s (k + 1) : ℝ) - s k) / 10))) * f (s k) := by
                gcongr
            _ ≤ 1.25 * f (s (k + 1)) := by rw [mul_assoc]; gcongr
      · right
        refine ⟨Or.inr rfl, ?_⟩
        have h3 := h.block_end k hk hkind
        have h4 : (s (k + 1) : ℝ) ≤ s k + 36 := by
          exact_mod_cast h.block_len k (by omega) hkind
        rcases ih with ⟨h1, h2, h5⟩ | ⟨h1 | h1, h2⟩
        · refine le_trans ?_ (h5.trans h3)
          gcongr
        · subst h1
          refine le_trans ?_ h3
          have : a * Real.exp (nu0 C * ((s (m + 1) : ℝ) - s m)) ≤ 1.25 := by
            refine le_trans ?_ (by norm_num : (1 : ℝ) ≤ 1.25)
            rw [← ha1]
            gcongr
            linarith
          gcongr
        · rcases hmk.eq_or_lt with h5 | h5
          · subst h5
            refine le_trans ?_ h3
            have : a * Real.exp (nu0 C * ((s (m + 1) : ℝ) - s m)) ≤ 1.25 := by
              refine le_trans ?_ (by norm_num : (1 : ℝ) ≤ 1.25)
              rw [← ha1]
              gcongr
              linarith
            gcongr
          · have := h.block_next (k - 1) (by omega) h1
            rw [Nat.sub_add_cancel (by omega)] at this
            exact absurd hkind this
      · exact absurd hkind (hno k hmk (by omega))
  have e : c2 C * Real.exp (nu0 C * ((s k : ℝ) - s m)) * f (s m) =
      a * Real.exp (nu0 C * ((s k : ℝ) - s m)) * f (s m) / 1.25 := by unfold c2; ring
  rw [e, div_le_iff₀ (by norm_num), mul_comm (f (s k))]
  rcases key with ⟨-, -, h1⟩ | ⟨-, h1⟩
  · refine le_trans ?_ h1
    gcongr
    linarith
  · have := h.pos (s k)
    linarith

/-- The constant `C₂`: "between two arrivals separated by `t` steps without another arrival the
vector is multiplied by at least `C₂ e^{ν₀ t}`". -/
@[irreducible] noncomputable def C2 (C B : ℝ) : ℝ := c1 C B * c2 C

lemma C2_pos (hC : 0 < C) (hB : 1 ≤ B) : 0 < C2 C B := by
  unfold C2; exact mul_pos (c1_pos hC hB) (c2_pos C)

lemma c2_lt (C : ℝ) : c2 C < 1 := by
  have := nu0_pos C
  have : Real.exp (-(36 * nu0 C)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold c2
  rw [div_lt_one (by norm_num)]
  linarith

lemma C2_lt (hC1 : C ≤ 1) (hB : 1 ≤ B) : C2 C B < 1 := by
  unfold C2
  exact (mul_le_of_le_one_left (c2_pos C).le (c1_le hC1 hB)).trans_lt (c2_lt C)

lemma consecutive (h : Decomp C B f K s kind) (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) {k l : ℕ}
    (hkl : k < l) (hl : l < K) (hno : ∀ i, k < i → i < l → kind i ≠ .line) :
    C2 C B * Real.exp (nu0 C * ((s l : ℝ) - s k)) * f (s k) ≤ f (s l) := by
  have h1 := inside h hC hC1 hB (nu0_lt hC hC1).le (k := k) (by omega) le_rfl
    (h.lt k (by omega)).le le_rfl
  have h2 := gap h hC (m := k + 1) (k := l) hkl hl fun i a b => hno i (by omega) b
  have h3 := comp_growth (c2_pos C).le h1 h2
  unfold C2
  rwa [show (s (k + 1) : ℝ) - s k + ((s l : ℝ) - s (k + 1)) = s l - s k by ring] at h3

/-- The factor over `N` consecutive arrivals is at least `C₂^N e^{ν₀ t}`. -/
lemma chain (h : Decomp C B f K s kind) (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) {k l : ℕ}
    (hkl : k ≤ l) (hl : l < K) (hk : kind k = .line) (hl' : kind l = .line) :
    C2 C B ^ arrivals kind k l * Real.exp (nu0 C * ((s l : ℝ) - s k)) * f (s k) ≤ f (s l) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases hkl.eq_or_lt with h1 | h1
    · subst h1; simp [arrivals_self]
    · obtain ⟨p, a, b, c, d⟩ := exists_prev h1 hk
      have h2 := arrivals_add (kind := kind) a b.le
      rw [arrivals_eq_one b hl' d] at h2
      have h3 := comp_growth (C2_pos hC hB).le (ih p b a (by omega) c)
        (consecutive h hC hC1 hB b hl d)
      rw [← h2, pow_succ]
      rwa [show (s p : ℝ) - s k + ((s l : ℝ) - s p) = s l - s k by ring] at h3

/-- The rate `ν = ν₀ ln 4/(ln 4 + 5 ln(1/C₂))`. -/
@[irreducible] noncomputable def nu (C B : ℝ) : ℝ :=
  nu0 C * Real.log 4 / (Real.log 4 + 5 * Real.log (1 / C2 C B))

lemma log_inv_C2_pos (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) : 0 < Real.log (1 / C2 C B) :=
  Real.log_pos ((one_lt_div (C2_pos hC hB)).2 (C2_lt hC1 hB))

lemma nu_pos (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) : 0 < nu C B := by
  have h1 := log_inv_C2_pos hC hC1 hB
  have h2 := nu0_pos C
  have h3 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold nu; positivity

lemma nu_le (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) : nu C B ≤ nu0 C := by
  have h1 := log_inv_C2_pos hC hC1 hB
  have h2 := nu0_pos C
  have h3 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold nu
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos h2 h1]

/-- "If they take `t` steps, the factor is at least `max(4, C₂⁵ e^{ν₀ t}) ≥ e^{ν t}`." -/
theorem exp_nu_le (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) (t : ℝ) :
    Real.exp (nu C B * t) ≤ max 4 (C2 C B ^ 5 * Real.exp (nu0 C * t)) := by
  have hL := log_inv_C2_pos hC hC1 hB
  have hν0 := nu0_pos C
  have hν := nu_pos hC hC1 hB
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC2 := C2_pos hC hB
  rcases le_total (nu C B * t) (Real.log 4) with h | h
  · refine le_max_of_le_left ?_
    calc Real.exp (nu C B * t) ≤ Real.exp (Real.log 4) := Real.exp_le_exp.2 h
      _ = 4 := Real.exp_log (by norm_num)
  · refine le_max_of_le_right ?_
    have e : C2 C B ^ 5 = Real.exp (-(5 * Real.log (1 / C2 C B))) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.log_rpow hC2,
        Real.exp_log (by positivity)]
      norm_cast
    rw [e, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hdef : nu C B * (Real.log 4 + 5 * Real.log (1 / C2 C B)) = nu0 C * Real.log 4 := by
      unfold nu; field_simp
    -- `(ν₀ - ν) ν t ≥ (ν₀ - ν) ln 4 = 5 ν ln(1/C₂)`
    have h8 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 (nu_le hC hC1 hB))
    have h9 : nu C B * (5 * Real.log (1 / C2 C B)) ≤ nu C B * ((nu0 C - nu C B) * t) := by
      linarith
    have h10 := le_of_mul_le_mul_left h9 hν
    linarith

/-- "In between we make groups of five arrivals. At most four arrivals remain, and they cost at
worst `C₂⁴`." -/
lemma groups (h : Decomp C B f K s kind) (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) {k l : ℕ}
    (hkl : k ≤ l) (hl : l < K) (hk : kind k = .line) (hl' : kind l = .line) :
    C2 C B ^ 4 * Real.exp (nu C B * ((s l : ℝ) - s k)) * f (s k) ≤ f (s l) := by
  have hC2 := C2_pos hC hB
  obtain ⟨N, hN⟩ : ∃ N, arrivals kind k l = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing k with
  | _ N ih =>
    have hfk := h.pos (s k)
    rcases le_or_gt N 4 with h4 | h4
    · refine le_trans ?_ (chain h hC hC1 hB hkl hl hk hl')
      have h1 : C2 C B ^ 4 ≤ C2 C B ^ arrivals kind k l :=
        pow_le_pow_of_le_one hC2.le (C2_lt hC1 hB).le (by omega)
      have h2 : (0 : ℝ) ≤ (s l : ℝ) - s k :=
        sub_nonneg.2 (Nat.cast_le.2 (mono_of_lt h.lt hkl (by omega)))
      have h3 := nu_le hC hC1 hB
      gcongr
    · obtain ⟨p, a, b, c, d⟩ := exists_nth (r := 5) hk hl' hkl (by omega)
      have hkp : k < p := by
        rcases a.eq_or_lt with h1 | h1
        · subst h1; rw [arrivals_self] at d; omega
        · exact h1
      have h1 : Real.exp (nu C B * ((s p : ℝ) - s k)) * f (s k) ≤ f (s p) := by
        refine (mul_le_mul_of_nonneg_right (exp_nu_le hC hC1 hB _) hfk.le).trans ?_
        have h2 := h.gain k p hkp (by omega) hk c d
        have h3 := chain h hC hC1 hB a (by omega) hk c
        rw [d] at h3
        rcases max_choice 4 (C2 C B ^ 5 * Real.exp (nu0 C * ((s p : ℝ) - s k))) with h5 | h5
        · rw [h5]
          refine le_trans ?_ h2
          gcongr
          norm_num
        · rw [h5]; exact h3
      have h2 := arrivals_add (kind := kind) a b
      have h3 := ih (arrivals kind p l) (by omega) b c rfl
      have h5 := comp_growth (c := 1) (by positivity) (by rw [one_mul]; exact h1) h3
      rw [one_mul] at h5
      rwa [show (s p : ℝ) - s k + ((s l : ℝ) - s p) = s l - s k by ring] at h5

lemma weaken {c c' r r' u x y : ℝ} (hc : c ≤ c') (hc0 : 0 ≤ c') (hr : r ≤ r') (hu : 0 ≤ u)
    (hx : 0 ≤ x) (h : c' * Real.exp (r' * u) * x ≤ y) : c * Real.exp (r * u) * x ≤ y := by
  refine le_trans ?_ h
  gcongr

/-- **Lemma 6.1** (label `le:growth`), the first bound. There are `C₁ ≥ 1` and `ν > 0`, which depend
only on the constant `C` of (C2) and on a bound `B` for the norm of `DF⁻¹`, such that
`|DF^j v| ≥ C₁⁻¹ e^{ν (j-i)} |DF^i v|` for all `i ≤ j` in the interval of times covered by the
decomposition. The curvature bound `κ`, the angle `θ` and the stable manifolds of the lemma are not
treated here. -/
theorem uniform_growth (hC : 0 < C) (hC1 : C ≤ 1) (hB : 1 ≤ B) :
    ∃ C₁ ≥ (1 : ℝ), ∃ ν > (0 : ℝ), ∀ (f : ℕ → ℝ) (K : ℕ) (s : ℕ → ℕ) (kind : ℕ → Kind),
      Decomp C B f K s kind → ∀ i j : ℕ, s 0 ≤ i → i ≤ j → j ≤ s K →
        C₁⁻¹ * Real.exp (ν * ((j : ℝ) - i)) * f i ≤ f j := by
  have p1 := c1_pos hC hB
  have p2 := c2_pos C
  have p3 := C2_pos hC hB
  have q1 := c1_le hC1 hB
  have q2 := c2_le C
  have q3 := (C2_lt hC1 hB).le
  have hν := nu_pos hC hC1 hB
  have hν' := nu_le hC hC1 hB
  have hν10 := (nu0_lt hC hC1).le
  -- constants
  set b := c2 C * C2 C B ^ 4 * c1 C B * c2 C with hb
  have hb0 : 0 < b := by positivity
  have hb2 : b ≤ c2 C := by
    have : c2 C * C2 C B ^ 4 * c1 C B ≤ 1 :=
      mul_le_one_aux (mul_le_one_aux q2 (by positivity) (pow_le_one₀ p3.le q3)) p1.le q1
    exact mul_le_of_le_one_left p2.le this
  set c := c1 C B * b * c1 C B with hc
  have hc0 : 0 < c := by positivity
  have hb1 : b ≤ 1 := hb2.trans q2
  have hc1 : c ≤ c1 C B := mul_le_of_le_one_left p1.le (mul_le_one_aux q1 hb0.le hb1)
  refine ⟨c⁻¹, (one_le_inv₀ hc0).2 (hc1.trans q1), nu C B, hν, ?_⟩
  intro f K s kind h i j hi hij hj
  rw [inv_inv]
  have hsub : ∀ {p q : ℕ}, p ≤ q → (0 : ℝ) ≤ (q : ℝ) - p := fun h =>
    sub_nonneg.2 (Nat.cast_le.2 h)
  -- from the start of a piece to the start of a later piece
  have hbd : ∀ p q, p ≤ q → q < K →
      b * Real.exp (nu C B * ((s q : ℝ) - s p)) * f (s p) ≤ f (s q) := by
    intro p q hpq hq
    have hgap : ∀ {m k : ℕ}, m ≤ k → k < K → (∀ i, m ≤ i → i < k → kind i ≠ .line) →
        c2 C * Real.exp (nu C B * ((s k : ℝ) - s m)) * f (s m) ≤ f (s k) := fun h1 h2 h3 =>
      weaken le_rfl p2.le hν' (hsub (mono_of_lt h.lt h1 (by omega))) (h.pos _).le
        (gap h hC h1 h2 h3)
    by_cases hex : ∃ i, p ≤ i ∧ i < q ∧ kind i = .line
    · obtain ⟨k, a1, a2, a3, a4⟩ := exists_first hex
      obtain ⟨l, b1, b2, b3, b4⟩ := exists_prev a2 a3
      have h1 := hgap a1 (by omega) a4
      have h2 := groups h hC hC1 hB b1 (by omega) a3 b3
      have h3 := inside h hC hC1 hB (hν'.trans hν10) (k := l) (by omega) le_rfl
        (h.lt l (by omega)).le le_rfl
      have h4 := hgap (m := l + 1) (k := q) b2 hq fun i c d => b4 i (by omega) d
      have h5 := comp_growth p2.le (comp_growth p1.le (comp_growth (by positivity) h1 h2) h3) h4
      rwa [show (s k : ℝ) - s p + ((s l : ℝ) - s k) + ((s (l + 1) : ℝ) - s l) +
        ((s q : ℝ) - s (l + 1)) = s q - s p by ring] at h5
    · push Not at hex
      exact weaken hb2 p2.le le_rfl (hsub (mono_of_lt h.lt hpq (by omega))) (h.pos _).le
        (hgap hpq hq hex)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    obtain rfl : i = j := by omega
    simpa using mul_le_of_le_one_left (h.pos i).le (hc1.trans q1)
  obtain ⟨p, -, hp, h1, h2⟩ := exists_piece hK hi (hij.trans hj)
  rcases le_total j (s (p + 1)) with h3 | h3
  · exact weaken hc1 p1.le le_rfl (hsub hij) (h.pos _).le
      (inside h hC hC1 hB (hν'.trans hν10) hp h1 hij h3)
  · rcases Nat.lt_or_ge (p + 1) K with hp1 | hp1
    · obtain ⟨q, h4, h5, h6, h7⟩ := exists_piece hp1 h3 hj
      have a1 := inside h hC hC1 hB (hν'.trans hν10) hp h1 h2 le_rfl
      have a2 := hbd (p + 1) q h4 h5
      have a3 := inside h hC hC1 hB (hν'.trans hν10) h5 le_rfl h6 h7
      have a4 := comp_growth p1.le (comp_growth hb0.le a1 a2) a3
      rwa [show (s (p + 1) : ℝ) - i + ((s q : ℝ) - s (p + 1)) + ((j : ℝ) - s q) = j - i by
        ring] at a4
    · obtain rfl : p + 1 = K := by omega
      obtain rfl : j = s (p + 1) := le_antisymm hj h3
      exact weaken hc1 p1.le le_rfl (hsub hij) (h.pos _).le
        (inside h hC hC1 hB (hν'.trans hν10) hp h1 hij le_rfl)

end growth

/-! ### The linear forms of Lemma 9.1 (label `le:contr`) -/

section forms

/-- Euclidean length of the vector `(x, y)`. -/
noncomputable def len (x y : ℝ) : ℝ := √(x ^ 2 + y ^ 2)

lemma len_nonneg (x y : ℝ) : 0 ≤ len x y := Real.sqrt_nonneg _

lemma len_sq (x y : ℝ) : len x y ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)

lemma len_pos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < len x y := by
  refine Real.sqrt_pos.2 ?_
  rcases h with h | h <;> positivity

/-- "Let `ω_j` be the linear form that vanishes on `v_j` and satisfies `ω_j(h_j) = 1`. Its norm is
`|v_j|/|h_j ∧ v_j|`." The form is `(x, y) ↦ p x + q y`. -/
theorem norm_form {h₁ h₂ v₁ v₂ p q : ℝ} (h0 : h₁ * v₂ - h₂ * v₁ ≠ 0) (hw : p * h₁ + q * h₂ = 1)
    (hv : p * v₁ + q * v₂ = 0) : len p q = len v₁ v₂ / |h₁ * v₂ - h₂ * v₁| := by
  have e1 : p * (h₁ * v₂ - h₂ * v₁) = v₂ := by linear_combination v₂ * hw - h₂ * hv
  have e2 : q * (h₁ * v₂ - h₂ * v₁) = -v₁ := by linear_combination -v₁ * hw + h₁ * hv
  have h1 : 0 < |h₁ * v₂ - h₂ * v₁| := abs_pos.2 h0
  rw [eq_div_iff h1.ne', ← abs_of_nonneg (len_nonneg p q), ← abs_mul,
    ← abs_of_nonneg (len_nonneg v₁ v₂)]
  rw [← sq_eq_sq_iff_abs_eq_abs, mul_pow, len_sq, len_sq]
  linear_combination (p * (h₁ * v₂ - h₂ * v₁) + v₂) * e1 +
    (q * (h₁ * v₂ - h₂ * v₁) - v₁) * e2

/-- "Let `β_j` be the value of `ω_j` on a unit vector orthogonal to `h_j`, so that
`|ω_j| ≤ 1/|h_j| + |β_j|`." The unit vector is `(-h₂, h₁)/|h|`. -/
theorem norm_form_le {h₁ h₂ p q : ℝ} (hh : h₁ ≠ 0 ∨ h₂ ≠ 0) (hw : p * h₁ + q * h₂ = 1) :
    len p q ≤ 1 / len h₁ h₂ + |(-p * h₂ + q * h₁) / len h₁ h₂| := by
  have hl := len_pos hh
  have hs := len_sq h₁ h₂
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : len p q ^ 2 = (1 / len h₁ h₂) ^ 2 + |(-p * h₂ + q * h₁) / len h₁ h₂| ^ 2 := by
    rw [sq_abs, div_pow, div_pow, ← add_div, len_sq, eq_div_iff (by positivity), hs]
    linear_combination (p * h₁ + q * h₂ + 1) * hw
  rw [e]
  have : 0 ≤ 1 / len h₁ h₂ * |(-p * h₂ + q * h₁) / len h₁ h₂| := by positivity
  linarith [add_sq (1 / len h₁ h₂) |(-p * h₂ + q * h₁) / len h₁ h₂|]

/-- **Equation (11)** (label `eq:beta`). The matrix `((a, b), (c, d))` is `DF^{j-i}`, with norm at
most `N`; the vector `h' = (h₁', h₂')` is the image of `h`, and `ω = ω' ∘ DF^{j-i}`. Then
`|β| ≤ N/|h'| + |det| (|h|/|h'|) |β'|`. In the paper `|det| = 0.3^{j-i}`. -/
theorem beta_step {a b c d h₁ h₂ p q N : ℝ} (hN : ∀ x y, len (a * x + b * y) (c * x + d * y) ≤
    N * len x y) (hh : h₁ ≠ 0 ∨ h₂ ≠ 0)
    (hw : p * (a * h₁ + b * h₂) + q * (c * h₁ + d * h₂) = 1) :
    |(-(p * a + q * c) * h₂ + (p * b + q * d) * h₁) / len h₁ h₂| ≤
      N / len (a * h₁ + b * h₂) (c * h₁ + d * h₂) +
      |a * d - b * c| * (len h₁ h₂ / len (a * h₁ + b * h₂) (c * h₁ + d * h₂)) *
        |(-p * (c * h₁ + d * h₂) + q * (a * h₁ + b * h₂)) /
          len (a * h₁ + b * h₂) (c * h₁ + d * h₂)| := by
  set k₁ := a * h₁ + b * h₂ with hk₁
  set k₂ := c * h₁ + d * h₂ with hk₂
  have hr := len_pos hh
  have hrs := len_sq h₁ h₂
  set r := len h₁ h₂ with hrdef
  have hk : k₁ ≠ 0 ∨ k₂ ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hw
    norm_num at hw
  have hl := len_pos hk
  have hls := len_sq k₁ k₂
  set l := len k₁ k₂ with hldef
  -- the image `(X, Y)` of the vector `(-h₂, h₁)`
  set X := -a * h₂ + b * h₁ with hX
  set Y := -c * h₂ + d * h₁ with hY
  have hXY : len X Y ≤ N * r := by
    have h1 := hN (-h₂) h₁
    have h2 : len (-h₂) h₁ = r := by
      rw [hrdef]; unfold len; congr 1; ring
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [hX, hY]; congr 1 <;> ring
  have hdot : |k₁ * X + k₂ * Y| ≤ l * len X Y := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hl.le (len_nonneg _ _))
    rw [mul_pow, hls, len_sq]
    nlinarith [sq_nonneg (k₁ * Y - k₂ * X)]
  have hdet : k₁ * Y - k₂ * X = (a * d - b * c) * r ^ 2 := by
    rw [hrs, hk₁, hk₂, hX, hY]; ring
  have key : (-(p * a + q * c) * h₂ + (p * b + q * d) * h₁) / r =
      (k₁ * X + k₂ * Y) / (l ^ 2 * r) +
        (a * d - b * c) * (r / l) * ((-p * k₂ + q * k₁) / l) := by
    have e1 : p * l ^ 2 = k₁ - k₂ * (-p * k₂ + q * k₁) := by
      rw [hls]; linear_combination k₁ * hw
    have e2 : q * l ^ 2 = k₂ + k₁ * (-p * k₂ + q * k₁) := by
      rw [hls]; linear_combination k₂ * hw
    have e3 : (p * X + q * Y) * l ^ 2 =
        k₁ * X + k₂ * Y + (a * d - b * c) * r ^ 2 * (-p * k₂ + q * k₁) := by
      linear_combination X * e1 + Y * e2 + (-p * k₂ + q * k₁) * hdet
    have e4 : -(p * a + q * c) * h₂ + (p * b + q * d) * h₁ = p * X + q * Y := by
      rw [hX, hY]; ring
    rw [e4]
    field_simp
    linear_combination e3
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · rw [abs_div, abs_of_pos (by positivity : 0 < l ^ 2 * r), div_le_div_iff₀ (by positivity) hl]
    calc |k₁ * X + k₂ * Y| * l ≤ l * (N * r) * l := by gcongr; exact hdot.trans (by gcongr)
      _ = N * (l ^ 2 * r) := by ring
  · rw [abs_mul, abs_mul, abs_of_pos (div_pos hr hl)]

/-- "As `v_n` is vertical and the slope of `h_n` is at most `1/4`, we have
`|β_n| ≤ 1/(4|h_n|)`." -/
theorem beta_last {h₁ h₂ p : ℝ} (hw : p * h₁ + 0 * h₂ = 1) (hs : |h₂| ≤ 1 / 4 * |h₁|) :
    |(-p * h₂ + 0 * h₁) / len h₁ h₂| ≤ 1 / (4 * len h₁ h₂) := by
  have h1 : h₁ ≠ 0 := by rintro rfl; norm_num at hw
  have hl := len_pos (Or.inl h1 : h₁ ≠ 0 ∨ h₂ ≠ 0)
  have h2 : p = 1 / h₁ := by field_simp; linarith
  have h3 : |-p * h₂ + 0 * h₁| ≤ 1 / 4 := by
    rw [zero_mul, add_zero, h2, abs_mul, abs_neg, abs_div, abs_one, one_div_mul_eq_div,
      div_le_iff₀ (abs_pos.2 h1)]
    exact hs
  rw [abs_div, abs_of_pos hl, div_le_div_iff₀ hl (by positivity)]
  nlinarith

end forms

/-! ### The estimate of Lemma 9.1 (label `le:contr`) -/

open Recursion in
/-- The situation of Lemma 9.1 (label `le:contr`). The orbit is cut into `m` pieces from the time
`s 0 = 142` to the time `s m = n`, which is an arrival. "As in the proof of Lemma 6.1, we also cut
the orbit at every arrival." `h j` is the length of the vector `h_j`, `β j` the number `|β_j|`,
`W j` the norm of the form `ω_j`, that is `0.3^{1-j} |v_j|`, and `N k` the bound of (C2)(4) for the
norm of `DF^k`. -/
structure Contr (h β W N : ℕ → ℝ) (m : ℕ) (s : ℕ → ℕ) (kind : ℕ → Kind) : Prop where
  /-- `h_j ≠ 0`. -/
  h_pos : ∀ j, 0 < h j
  /-- `β j` is an absolute value. -/
  β_nonneg : ∀ j, 0 ≤ β j
  /-- The pieces have positive lengths. -/
  lt : ∀ k < m, s k < s (k + 1)
  /-- "`|ω_j| ≤ 1/|h_j| + |β_j|`"; see `norm_form_le`. -/
  W_le : ∀ j, s 0 ≤ j → j ≤ s m → W j ≤ 1 / h j + β j
  /-- Equation (11) (label `eq:beta`); see `beta_step`. -/
  beta : ∀ i j, s 0 ≤ i → i < j → j ≤ s m →
    β i ≤ N (j - i) / h j + 0.3 ^ (j - i) * (h i / h j) * β j
  /-- "`|β_n| ≤ 1/(4|h_n|)`"; see `beta_last`. -/
  beta_end : β (s m) ≤ 1 / (4 * h (s m))
  /-- `N_k` is a bound for a norm. -/
  N_nonneg : ∀ k, 0 ≤ N k
  /-- (C2)(4): "`N₁ ≤ 4.1`". -/
  N_one : N 1 ≤ 4.1
  /-- (C2)(4): "`N_k ≤ 1.43e20` for `k ≤ 57`". -/
  N_le : ∀ k, 1 ≤ k → k ≤ 57 → N k ≤ 1.43e20
  /-- (C2)(4): "`Σ_{k ≤ 57} N_k ≤ 2.6e20`". -/
  N_sum : ∑ k ∈ Icc 1 57, N k ≤ 2.6e20
  /-- `N_k` bounds the norm of `DF^k`. -/
  norm : ∀ i j, s 0 ≤ i → i < j → j ≤ s m → h j ≤ N (j - i) * h i
  /-- `DF⁻¹` has norm at most `4.1/0.3`, because `|det DF| = 0.3` and `|DF| ≤ 4.1`. -/
  norm_inv : ∀ j, s 0 ≤ j → j < s m → h j ≤ 4.1 / 0.3 * h (j + 1)
  /-- (C12)(2): "At the times 140 to 142 the image is in `|x| > 0.5`", so the orbit is on a trip. -/
  first : kind 0 = .trip
  /-- "`q` is ... at distance at most `d₀` from the fold of a line at time `n`". -/
  last : kind m = .line
  /-- A trip ends in `Z`, where a block starts. -/
  trip_next : ∀ k < m, kind k = .trip → kind (k + 1) ≠ .trip
  /-- (C2)(2): "At the arrival in `Z` the vector is at least `1.89` times longer than at any earlier
  time of the trip". -/
  trip_max : ∀ k < m, kind k = .trip → ∀ j, s k ≤ j → j ≤ s (k + 1) → h j ≤ h (s (k + 1))
  /-- (C2)(2): "If a vector in the cone has length 1, the sum of the inverses of the lengths of its
  images until the next arrival in `Z` is at most `22.1`." -/
  trip_sum : ∀ k < m, kind k = .trip → ∀ j, s k ≤ j → j ≤ s (k + 1) →
    ∑ l ∈ Icc j (s (k + 1)), h j / h l ≤ 22.1
  /-- "Then `e - i ≤ 57`." -/
  block_len : ∀ k < m, kind k ≠ .trip → s (k + 1) ≤ s k + 57
  /-- "For `i ≤ j < e` we have `|h_j| ≤ min(8200, (4.1/0.3)^{e-j}) |h_e|` by (C3) and (C6)"; the
  second bound is a consequence of `norm_inv`. -/
  block_max : ∀ k < m, kind k ≠ .trip → ∀ j, s k ≤ j → j ≤ s (k + 1) → h j ≤ 8200 * h (s (k + 1))
  /-- "All blocks, except the one that starts at the first of them, start at `|D| ≥ 2.54e-4` and
  multiply the vector by at least `1.25`." -/
  block_end : ∀ k < m, kind k = .block → 1.25 * h (s k) ≤ h (s (k + 1))
  /-- (C6)(3): "When the point leaves `Z`, its vector has grown by a factor at least `1.3`."
  Otherwise the block ends at a passage, and "if the block starts on a line and ends at a passage,
  then `e - i ≥ 22`": see (C6)(5), "a point with `d ≥ δ` does not arrive at `|D| < 1e-3` before step
  22". -/
  line_end : ∀ k < m, kind k = .line → 1.3 * h (s k) ≤ h (s (k + 1)) ∨
    (kind (k + 1) = .line ∧ s k + 22 ≤ s (k + 1))
  /-- (C8), first arrival: "the growth factor is at least `2.8 d Θ`", which is at least `1/162.4`,
  since `d ≥ δ`; see `one_div_lt`. -/
  gain_one : ∀ k l, k < l → l ≤ m → kind k = .line → kind l = .line → arrivals kind k l = 1 →
    h (s k) ≤ 162.4 * h (s l)
  /-- (C8): `g_k d ≥ Y_k` with `d ≤ d₀`, for the `k`-th arrival, `1 ≤ k ≤ 14`. -/
  gain : ∀ k l, k < l → l ≤ m → kind k = .line → kind l = .line → 1 ≤ arrivals kind k l →
    arrivals kind k l ≤ 14 → Y (arrivals kind k l) * h (s k) ≤ d0 * h (s l)

/-- "`1/(2.8 δ Θ) < 162.4`", with `δ = 2e-8` and `Θ = 1.10e5`. -/
theorem one_div_lt : 1 / (2.8 * 2e-8 * Recursion.Theta) < 162.4 := by norm_num [Recursion.Theta]

/-- `B_* := 2.4e22`. -/
def Bstar : ℝ := 2.4e22

/-- "The worst case is the first one, where the right-hand side of `eq:beta` gives
`162.4 · 1.43e20 + 0.3²² · 162.4² B_* < B_*`." -/
theorem Bstar_ineq : 162.4 * 1.43e20 + 0.3 ^ 22 * 162.4 ^ 2 * Bstar < Bstar := by norm_num [Bstar]

/-- "the first terms add up to at most `4.1 · 22.1²/(0.7 |h_i|) < 3000/|h_i|`". -/
theorem trip_const : 4.1 * 22.1 ^ 2 / 0.7 < (3000 : ℝ) := by norm_num

section contr

variable {h β W N : ℕ → ℝ} {m : ℕ} {s : ℕ → ℕ}

/-- "If we use `eq:beta` step by step on the trip". Here `j` is any time of the trip, and `L` the
number of steps already made. -/
lemma trip_step (H : Contr h β W N m s kind) {k : ℕ} (hk : k < m) (ht : kind k = .trip) {j : ℕ}
    (hj : s k ≤ j) (L : ℕ) (hL : j + L ≤ s (k + 1)) :
    h j * β j ≤ 4.1 * 22.1 ^ 2 / 0.7 * (1 - 0.3 ^ L) +
      h j * 0.3 ^ L * (h j / h (j + L)) * β (j + L) := by
  have hs0 : s 0 ≤ s k := mono_of_lt H.lt (Nat.zero_le _) hk.le
  have hsm : s (k + 1) ≤ s m := mono_of_lt H.lt hk le_rfl
  have hr : ∀ i, j + i ≤ s (k + 1) → h j / h (j + i) ≤ 22.1 := by
    intro i hi
    refine le_trans ?_ (H.trip_sum k hk ht j hj (by omega))
    exact single_le_sum (f := fun l => h j / h l) (fun l _ => (div_pos (H.h_pos _) (H.h_pos _)).le)
      (mem_Icc.2 ⟨by omega, hi⟩)
  induction L with
  | zero => simp [(H.h_pos j).ne']
  | succ L ih =>
    refine (ih (by omega)).trans ?_
    have h1 := H.beta (j + L) (j + L + 1) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, pow_one] at h1
    have p0 := H.h_pos j
    have p1 := H.h_pos (j + L)
    have p2 := H.h_pos (j + L + 1)
    have r1 := hr L (by omega)
    have r2 := hr (L + 1) (by omega)
    rw [← add_assoc] at r2 ⊢
    have h2 : h j * 0.3 ^ L * (h j / h (j + L)) * β (j + L) ≤ h j * 0.3 ^ L * (h j / h (j + L)) *
        (4.1 / h (j + L + 1) + 0.3 * (h (j + L) / h (j + L + 1)) * β (j + L + 1)) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
      have := H.N_one
      gcongr
    have e : h j * 0.3 ^ L * (h j / h (j + L)) *
        (4.1 / h (j + L + 1) + 0.3 * (h (j + L) / h (j + L + 1)) * β (j + L + 1)) =
        4.1 * 0.3 ^ L * ((h j / h (j + L)) * (h j / h (j + L + 1))) +
          h j * 0.3 ^ (L + 1) * (h j / h (j + L + 1)) * β (j + L + 1) := by
      rw [pow_succ]; field_simp
    rw [e] at h2
    have h3 : (h j / h (j + L)) * (h j / h (j + L + 1)) ≤ 22.1 * 22.1 := by gcongr
    have h4 : 4.1 * 0.3 ^ L * ((h j / h (j + L)) * (h j / h (j + L + 1))) ≤
        4.1 * 0.3 ^ L * (22.1 * 22.1) := by gcongr
    have e2 : 4.1 * 22.1 ^ 2 / 0.7 * (1 - (0.3 : ℝ) ^ (L + 1)) =
        4.1 * 22.1 ^ 2 / 0.7 * (1 - 0.3 ^ L) + 4.1 * 0.3 ^ L * (22.1 * 22.1) := by
      rw [pow_succ]; ring
    rw [e2]
    linarith

lemma trip_beta (H : Contr h β W N m s kind) {k : ℕ} (hk : k < m) (ht : kind k = .trip)
    (hx : h (s (k + 1)) * β (s (k + 1)) ≤ Bstar) {j : ℕ} (hj : s k ≤ j) (hj' : j ≤ s (k + 1)) :
    h j * β j ≤ 3000 + 0.3 ^ (s (k + 1) - j) * (h j / h (s (k + 1))) * Bstar := by
  have h1 := trip_step H hk ht hj (s (k + 1) - j) (by omega)
  rw [show j + (s (k + 1) - j) = s (k + 1) by omega] at h1
  have p0 := H.h_pos j
  have p1 := H.h_pos (s (k + 1))
  have h2 : h j / h (s (k + 1)) ≤ 1 := (div_le_one p1).2 (H.trip_max k hk ht j hj hj')
  have h3 : (0 : ℝ) < 0.3 ^ (s (k + 1) - j) := by positivity
  have h4 : 4.1 * 22.1 ^ 2 / 0.7 * (1 - (0.3 : ℝ) ^ (s (k + 1) - j)) ≤ 3000 := by
    have h5 := trip_const
    have h6 : 1 - (0.3 : ℝ) ^ (s (k + 1) - j) ≤ 1 := by linarith
    exact (mul_le_of_le_one_right (by norm_num) h6).trans h5.le
  refine h1.trans (add_le_add h4 ?_)
  calc h j * 0.3 ^ (s (k + 1) - j) * (h j / h (s (k + 1))) * β (s (k + 1))
      = 0.3 ^ (s (k + 1) - j) * (h j / h (s (k + 1))) *
          ((h j / h (s (k + 1))) * (h (s (k + 1)) * β (s (k + 1)))) := by field_simp
    _ ≤ 0.3 ^ (s (k + 1) - j) * (h j / h (s (k + 1))) * (1 * Bstar) := by
        have := H.β_nonneg (s (k + 1))
        gcongr
    _ = _ := by rw [one_mul]

/-- "By induction from the time `n` backwards we obtain `|h_i||β_i| ≤ B_* := 2.4e22` at the starts
and ends of all blocks after time 142, and at time 142." -/
theorem beta_bound (H : Contr h β W N m s kind) {k : ℕ} (hk : k ≤ m) :
    h (s k) * β (s k) ≤ Bstar := by
  induction hr : m - k generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    have p := H.h_pos (s k)
    refine (mul_le_mul_of_nonneg_left H.beta_end p.le).trans ?_
    rw [show h (s k) * (1 / (4 * h (s k))) = 1 / 4 by field_simp]
    norm_num [Bstar]
  | succ r ih =>
    have hkm : k < m := by omega
    have hx := ih (k := k + 1) (by omega) (by omega)
    have p0 := H.h_pos (s k)
    have p1 := H.h_pos (s (k + 1))
    have hlt := H.lt k hkm
    have hG : (0 : ℝ) < Bstar := by norm_num [Bstar]
    by_cases ht : kind k = .trip
    · refine (trip_beta H hkm ht hx le_rfl hlt.le).trans ?_
      have h2 : h (s k) / h (s (k + 1)) ≤ 1 :=
        (div_le_one p1).2 (H.trip_max k hkm ht _ le_rfl hlt.le)
      have h3 : (0.3 : ℝ) ^ (s (k + 1) - s k) ≤ 0.3 ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 : 0.3 ^ (s (k + 1) - s k) * (h (s k) / h (s (k + 1))) * Bstar ≤
          0.3 ^ 1 * 1 * Bstar := by
        gcongr
      refine (add_le_add_right h4 _).trans ?_
      norm_num [Bstar]
    · have hlen := H.block_len k hkm ht
      have h1 := H.beta (s k) (s (k + 1)) (mono_of_lt H.lt (Nat.zero_le _) hk) hlt
        (mono_of_lt H.lt hkm le_rfl)
      have hN := H.N_le (s (k + 1) - s k) (by omega) (by omega)
      set q := h (s k) / h (s (k + 1)) with hq
      have hq0 : 0 < q := div_pos p0 p1
      have h2 : h (s k) * β (s k) ≤
          1.43e20 * q + 0.3 ^ (s (k + 1) - s k) * q ^ 2 * (h (s (k + 1)) * β (s (k + 1))) := by
        refine (mul_le_mul_of_nonneg_left h1 p0.le).trans ?_
        have e : h (s k) * (N (s (k + 1) - s k) / h (s (k + 1)) +
            0.3 ^ (s (k + 1) - s k) * q * β (s (k + 1))) = N (s (k + 1) - s k) * q +
            0.3 ^ (s (k + 1) - s k) * q ^ 2 * (h (s (k + 1)) * β (s (k + 1))) := by
          rw [hq]; field_simp
        rw [e]
        gcongr
      have h3 : h (s k) * β (s k) ≤ 1.43e20 * q + 0.3 ^ (s (k + 1) - s k) * q ^ 2 * Bstar :=
        h2.trans (by gcongr)
      have hcase : q ≤ 1 ∨ (s k + 22 ≤ s (k + 1) ∧ q ≤ 162.4) := by
        rcases hkind : kind k with _ | _ | _
        · exact absurd hkind ht
        · left
          rw [hq, div_le_one p1]
          have := H.block_end k hkm hkind
          linarith
        · rcases H.line_end k hkm hkind with h4 | ⟨h4, h5⟩
          · left
            rw [hq, div_le_one p1]
            linarith
          · right
            refine ⟨h5, ?_⟩
            rw [hq, div_le_iff₀ p1]
            exact H.gain_one k (k + 1) (by omega) hkm hkind h4
              (arrivals_eq_one (by omega) h4 (by omega))
      rcases hcase with h4 | ⟨h4, h5⟩
      · have h6 : (0.3 : ℝ) ^ (s (k + 1) - s k) ≤ 0.3 ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h7 : 1.43e20 * q + 0.3 ^ (s (k + 1) - s k) * q ^ 2 * Bstar ≤
            1.43e20 * 1 + 0.3 ^ 1 * 1 ^ 2 * Bstar := by gcongr
        refine h3.trans (h7.trans ?_)
        norm_num [Bstar]
      · have h6 : (0.3 : ℝ) ^ (s (k + 1) - s k) ≤ 0.3 ^ 22 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h7 : 1.43e20 * q + 0.3 ^ (s (k + 1) - s k) * q ^ 2 * Bstar ≤
            1.43e20 * 162.4 + 0.3 ^ 22 * 162.4 ^ 2 * Bstar := by gcongr
        refine h3.trans (h7.trans ?_)
        have := Bstar_ineq
        linarith

lemma sum_reflect_le {g : ℕ → ℝ} (hg : ∀ q, 0 ≤ g q) {a e : ℕ} (hae : e ≤ a + 57) :
    ∑ j ∈ Ico a e, g (e - j) ≤ ∑ q ∈ Icc 1 57, g q := by
  rw [← sum_image (f := g) (g := fun j => e - j) (s := Ico a e)]
  · refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => hg _
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    have := mem_Ico.1 hj
    exact mem_Icc.2 ⟨by omega, by omega⟩
  · intro i hi j hj hij
    have h1 := mem_Ico.1 hi
    have h2 := mem_Ico.1 hj
    simp only at hij
    omega

/-- `Σ_{k ≥ 1} min(8200 · 0.3^k, 4.1^k) ≤ 184.72`. -/
lemma sum_min_le : ∑ q ∈ Icc 1 57, min (8200 * 0.3 ^ q) ((4.1 : ℝ) ^ q) ≤ 184.72 := by
  have key : ∀ n, ∑ q ∈ Icc 1 (n + 3), min (8200 * 0.3 ^ q) ((4.1 : ℝ) ^ q) ≤
      184.72 - 8200 * 0.3 ^ (n + 4) / 0.7 := by
    intro n
    induction n with
    | zero =>
      have : ∑ q ∈ Icc 1 (0 + 3), min (8200 * 0.3 ^ q) ((4.1 : ℝ) ^ q) ≤
          ∑ q ∈ Icc 1 (0 + 3), (4.1 : ℝ) ^ q := sum_le_sum fun _ _ => min_le_right _ _
      refine this.trans ?_
      norm_num [sum_Icc_succ_top]
    | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by ring, sum_Icc_succ_top (by omega)]
      refine (add_le_add ih (min_le_left _ _)).trans (le_of_eq ?_)
      rw [show n + 3 + 1 = n + 4 by ring, show n + 1 + 4 = (n + 4) + 1 by ring, pow_succ]
      ring
  refine (key 54).trans ?_
  have : (0 : ℝ) ≤ 8200 * 0.3 ^ (54 + 4) / 0.7 := by positivity
  linarith

/-- "For `i ≤ j < e` the sum of `|ω_j|` is at most
`(2 Σ_{k ≤ 57} N_k + B_* Σ_{k ≥ 1} min(8200 · 0.3^k, 4.1^k))/|h_e|`." -/
lemma block_W (H : Contr h β W N m s kind) {k : ℕ} (hk : k < m) (ht : kind k ≠ .trip) :
    ∑ j ∈ Ico (s k) (s (k + 1)), W j ≤ (2 * 2.6e20 + 184.72 * Bstar) / h (s (k + 1)) := by
  have hs0 : s 0 ≤ s k := mono_of_lt H.lt (Nat.zero_le _) hk.le
  have hsm : s (k + 1) ≤ s m := mono_of_lt H.lt hk le_rfl
  have hlen := H.block_len k hk ht
  have p1 := H.h_pos (s (k + 1))
  have hG : (0 : ℝ) < Bstar := by norm_num [Bstar]
  have hx := beta_bound H (k := k + 1) hk
  set e := s (k + 1) with he
  have hinv : ∀ q, q ≤ e - s k → h (e - q) ≤ (4.1 / 0.3) ^ q * h e := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      have h1 := H.norm_inv (e - (q + 1)) (by omega) (by omega)
      rw [show e - (q + 1) + 1 = e - q by omega] at h1
      refine h1.trans ?_
      rw [pow_succ, mul_comm ((4.1 / 0.3 : ℝ) ^ q), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
  have hW : ∀ j ∈ Ico (s k) e, W j ≤
      (2 * N (e - j) + min (8200 * 0.3 ^ (e - j)) (4.1 ^ (e - j)) * Bstar) / h e := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have p0 := H.h_pos j
    have a1 := H.W_le j (by omega) (by omega)
    have a2 := H.beta j e (by omega) hj2 hsm
    have a3 : 1 / h j ≤ N (e - j) / h e := by
      rw [div_le_div_iff₀ p0 p1, one_mul]
      exact H.norm j e (by omega) hj2 hsm
    have a4 : 0.3 ^ (e - j) * (h j / h e) ≤ min (8200 * 0.3 ^ (e - j)) (4.1 ^ (e - j)) := by
      refine le_min ?_ ?_
      · have : h j / h e ≤ 8200 := (div_le_iff₀ p1).2 (H.block_max k hk ht j hj1 hj2.le)
        rw [mul_comm (8200 : ℝ)]
        gcongr
      · have h1 := hinv (e - j) (by omega)
        rw [show e - (e - j) = j by omega] at h1
        have h2 : h j / h e ≤ (4.1 / 0.3) ^ (e - j) := (div_le_iff₀ p1).2 h1
        calc 0.3 ^ (e - j) * (h j / h e) ≤ 0.3 ^ (e - j) * (4.1 / 0.3) ^ (e - j) := by gcongr
          _ = 4.1 ^ (e - j) := by rw [← mul_pow]; norm_num
    have a5 : β e ≤ Bstar / h e := by rw [le_div_iff₀ p1, mul_comm]; exact hx
    have a6 : 0.3 ^ (e - j) * (h j / h e) * β e ≤
        min (8200 * 0.3 ^ (e - j)) (4.1 ^ (e - j)) * (Bstar / h e) := by
      have := H.β_nonneg e
      gcongr
    rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith
  refine (sum_le_sum hW).trans ?_
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ p1.le
  have hg : ∀ q, 0 ≤ 2 * N q + min (8200 * 0.3 ^ q) ((4.1 : ℝ) ^ q) * Bstar := fun q => by
    have := H.N_nonneg q
    positivity
  refine (sum_reflect_le hg (by omega)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  have h1 := H.N_sum
  have h2 := sum_min_le
  gcongr

/-- "The sum over the following trip is at most `(3000 · 22.1 + 22.1 + 0.43 B_*)/|h_e|`", where `e`
is the start of the trip. -/
lemma trip_W (H : Contr h β W N m s kind) {k : ℕ} (hk : k < m) (ht : kind k = .trip) :
    ∑ j ∈ Ico (s k) (s (k + 1)), W j ≤ (3000 * 22.1 + 22.1 + 0.43 * Bstar) / h (s k) := by
  have hs0 : s 0 ≤ s k := mono_of_lt H.lt (Nat.zero_le _) hk.le
  have hsm : s (k + 1) ≤ s m := mono_of_lt H.lt hk le_rfl
  have p0 := H.h_pos (s k)
  have p1 := H.h_pos (s (k + 1))
  have hlt := H.lt k hk
  have hG : (0 : ℝ) < Bstar := by norm_num [Bstar]
  have hx := beta_bound H (k := k + 1) hk
  set e := s (k + 1) with he
  have hW : ∀ j ∈ Ico (s k) e, W j ≤ 3001 / h (s k) * (h (s k) / h j) +
      0.3 ^ (e - j) * (Bstar / h (s k)) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have q0 := H.h_pos j
    have a1 := H.W_le j (by omega) (by omega)
    have a2 := trip_beta H hk ht hx hj1 hj2.le
    have a3 : β j ≤ 3000 / h j + 0.3 ^ (e - j) * (Bstar / h e) := by
      have h1 : β j = h j * β j / h j := by field_simp
      rw [h1]
      refine (div_le_div_of_nonneg_right a2 q0.le).trans (le_of_eq ?_)
      rw [← he]
      field_simp
    have a4 : Bstar / h e ≤ Bstar / h (s k) :=
      div_le_div_of_nonneg_left hG.le p0 (H.trip_max k hk ht _ le_rfl hlt.le)
    have a5 : 0.3 ^ (e - j) * (Bstar / h e) ≤ 0.3 ^ (e - j) * (Bstar / h (s k)) := by gcongr
    have e1 : 3001 / h (s k) * (h (s k) / h j) = 1 / h j + 3000 / h j := by field_simp; norm_num
    rw [e1]
    linarith
  refine (sum_le_sum hW).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  have h1 : ∑ j ∈ Ico (s k) e, h (s k) / h j ≤ 22.1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun j _ _ => ?_)
      (H.trip_sum k hk ht (s k) le_rfl hlt.le)
    exact (div_pos p0 (H.h_pos j)).le
  have h2 : ∑ j ∈ Ico (s k) e, (0.3 : ℝ) ^ (e - j) ≤ 0.43 := by
    have key : ∀ n : ℕ, ∑ j ∈ range n, (0.3 : ℝ) ^ (j + 1) ≤ 0.43 := by
      intro n
      simp only [pow_succ]
      rw [← sum_mul, geom_sum_eq (by norm_num)]
      have : (0 : ℝ) ≤ 0.3 ^ n := by positivity
      rw [div_mul_eq_mul_div, div_le_iff_of_neg (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (key (e - s k))
    rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 1
    omega
  have h3 : 3001 / h (s k) * ∑ j ∈ Ico (s k) e, h (s k) / h j ≤ 3001 / h (s k) * 22.1 := by gcongr
  have h4 : (∑ j ∈ Ico (s k) e, (0.3 : ℝ) ^ (e - j)) * (Bstar / h (s k)) ≤
      0.43 * (Bstar / h (s k)) := by gcongr
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  field_simp
  ring

/-- "Together this is less than `5e24/|h_e|`." -/
theorem block_trip_const :
    2 * 2.6e20 + 184.72 * Bstar + (3000 * 22.1 + 22.1 + 0.43 * Bstar) < 5e24 := by norm_num [Bstar]

/-- The sum of `1/|h_e|` over the ends `e` of the blocks among the first `k` pieces. -/
noncomputable def ends (h : ℕ → ℝ) (s : ℕ → ℕ) (kind : ℕ → Kind) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, if kind i = .trip then 0 else 1 / h (s (i + 1))

/-- The sum of `1/|h_a|` over the arrivals `a` among the first `k` pieces. -/
noncomputable def arr (h : ℕ → ℝ) (s : ℕ → ℕ) (kind : ℕ → Kind) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, if kind (i + 1) = .line then 1 / h (s (i + 1)) else 0

/-- The sum of the norms `|ω_j|` before the time `s k`, by the sum over the blocks. The first trip,
which starts at time 142, is counted with the weight `1/|h₁₄₂|`. -/
lemma sum_W_le (H : Contr h β W N m s kind) {k : ℕ} (hk : k ≤ m) :
    ∑ j ∈ Ico (s 0) (s k), W j ≤ 5e24 * (1 / h (s 0) + ends h s kind k) ∧
      ((k = 0 ∨ kind (k - 1) ≠ .trip) → ∑ j ∈ Ico (s 0) (s k), W j ≤
        5e24 * (1 / h (s 0) + ends h s kind k) -
          (3000 * 22.1 + 22.1 + 0.43 * Bstar) / h (s k)) := by
  have hc := block_trip_const
  have hG : (0 : ℝ) < Bstar := by norm_num [Bstar]
  induction k with
  | zero =>
    have p0 := H.h_pos (s 0)
    have h1 : (3000 * 22.1 + 22.1 + 0.43 * Bstar) / h (s 0) ≤ 5e24 * (1 / h (s 0)) := by
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ p0.le
      norm_num [Bstar]
    have h2 : 0 ≤ 1 / h (s 0) := by positivity
    simp only [Ico_self, sum_empty, ends, range_zero, add_zero]
    refine ⟨by positivity, fun _ => by linarith⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have p1 := H.h_pos (s (k + 1))
    have hs0 : s 0 ≤ s k := mono_of_lt H.lt (Nat.zero_le _) (by omega)
    have e1 : ∑ j ∈ Ico (s 0) (s (k + 1)), W j =
        ∑ j ∈ Ico (s 0) (s k), W j + ∑ j ∈ Ico (s k) (s (k + 1)), W j :=
      (sum_Ico_consecutive _ hs0 (H.lt k (by omega)).le).symm
    have e2 : ends h s kind (k + 1) = ends h s kind k +
        if kind k = .trip then 0 else 1 / h (s (k + 1)) := by
      unfold ends; rw [sum_range_succ]
    rw [e1, e2, Nat.add_sub_cancel]
    by_cases ht : kind k = .trip
    · rw [ite_eq_left ht, add_zero]
      have h1 := trip_W H (by omega) ht
      have h2 := ih2 (by
        rcases Nat.eq_zero_or_pos k with h3 | h3
        · exact Or.inl h3
        · right; intro h4
          have := H.trip_next (k - 1) (by omega) h4
          rw [Nat.sub_add_cancel h3] at this
          exact this ht)
      refine ⟨by linarith, fun h3 => ?_⟩
      rcases h3 with h3 | h3
      · omega
      · exact absurd ht h3
    · rw [ite_eq_right ht]
      have h1 := block_W H (by omega) ht
      have h2 : (2 * 2.6e20 + 184.72 * Bstar) / h (s (k + 1)) +
          (3000 * 22.1 + 22.1 + 0.43 * Bstar) / h (s (k + 1)) ≤ 5e24 * (1 / h (s (k + 1))) := by
        rw [← add_div, mul_one_div]
        exact div_le_div_of_nonneg_right hc.le p1.le
      have h3 : 0 ≤ (3000 * 22.1 + 22.1 + 0.43 * Bstar) / h (s (k + 1)) := by positivity
      constructor
      · linarith
      · intro _; linarith

/-- "Between two of these times all blocks, except the one that starts at the first of them, start
at `|D| ≥ 2.54e-4` and multiply the vector by at least `1.25`." So the sum over the ends of the
blocks is controlled by the sum over the arrivals. (The paper has the constant 6 instead of 5.) -/
lemma ends_le (H : Contr h β W N m s kind) {k : ℕ} (hk : k ≤ m) :
    ends h s kind k + 4 / h (s k) ≤ 4 / h (s 0) + 5 * arr h s kind k := by
  induction k with
  | zero => simp [ends, arr]
  | succ k ih =>
    have ih := ih (by omega)
    have p0 := H.h_pos (s k)
    have p1 := H.h_pos (s (k + 1))
    have e1 : ends h s kind (k + 1) = ends h s kind k +
        if kind k = .trip then 0 else 1 / h (s (k + 1)) := by
      unfold ends; rw [sum_range_succ]
    have e2 : arr h s kind (k + 1) = arr h s kind k +
        if kind (k + 1) = .line then 1 / h (s (k + 1)) else 0 := by
      unfold arr; rw [sum_range_succ]
    have h0 : 0 ≤ (if kind (k + 1) = .line then 1 / h (s (k + 1)) else 0) := by
      split_ifs <;> positivity
    rw [e1, e2]
    have grow : 1.25 * h (s k) ≤ h (s (k + 1)) → 1 / h (s (k + 1)) + 4 / h (s (k + 1)) ≤
        4 / h (s k) := by
      intro h1
      rw [← add_div, div_le_div_iff₀ p1 p0]
      linarith
    rcases hkind : kind k with _ | _ | _
    · have h1 : 4 / h (s (k + 1)) ≤ 4 / h (s k) :=
        div_le_div_of_nonneg_left (by norm_num) p0
          (H.trip_max k (by omega) hkind _ le_rfl (H.lt k (by omega)).le)
      rw [ite_eq_left rfl]
      linarith
    · have h1 := grow (H.block_end k (by omega) hkind)
      rw [ite_eq_right (by simp)]
      linarith
    · rw [ite_eq_right (by simp)]
      rcases H.line_end k (by omega) hkind with h1 | ⟨h1, -⟩
      · have h2 := grow (by linarith)
        linarith
      · rw [ite_eq_left h1]
        have : 0 ≤ 4 / h (s k) := by positivity
        have e3 : 4 / h (s (k + 1)) = 4 * (1 / h (s (k + 1))) := by ring
        linarith

open Recursion in
/-- (C8) for all numbers of arrivals: for `k ≥ 15`, `Y_k = Y_{k-9} Y₉/d₀`, "where `Y_k` is defined
for `k ≥ 15` as in Section 8.8" (label `ss:old`). -/
theorem gain_all (H : Contr h β W N m s kind) {k l : ℕ} (hkl : k < l) (hl : l ≤ m)
    (hk : kind k = .line) (hl' : kind l = .line) (hr : 1 ≤ arrivals kind k l) :
    Y (arrivals kind k l) * h (s k) ≤ d0 * h (s l) := by
  obtain ⟨r, hr'⟩ : ∃ r, arrivals kind k l = r := ⟨_, rfl⟩
  induction r using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rcases le_or_gt r 14 with h1 | h1
    · exact H.gain k l hkl hl hk hl' hr (by omega)
    · obtain ⟨p, a, b, c, d⟩ := exists_nth (r := r - 9) hk hl' hkl.le (by omega)
      have h2 := arrivals_add (kind := kind) a b
      have hkp : k < p := by
        rcases a.eq_or_lt with h3 | h3
        · subst h3; rw [arrivals_self] at d; omega
        · exact h3
      have hpl : p < l := by
        rcases b.eq_or_lt with h3 | h3
        · subst h3; omega
        · exact h3
      have h9 : arrivals kind p l = 9 := by omega
      have h3 := ih (r - 9) (by omega) hkp (by omega) c (by omega) d
      have h4 := H.gain p l hpl hl c hl' (by omega) (by omega)
      rw [h9] at h4
      rw [d] at h3
      rw [hr']
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 15 ≤ r by omega)
      rw [show q + 15 - 9 = q + 6 by omega] at h3
      have e9 : Y 9 = 720 := by norm_num [Y]
      have e : Y (q + 15) = Y (q + 6) * 720 / d0 := by rw [Y]
      have hd : (0 : ℝ) < d0 := by norm_num [d0]
      rw [e9] at h4
      rw [e]
      have h5 : Y (q + 6) * 720 / d0 * h (s k) = 720 / d0 * (Y (q + 6) * h (s k)) := by ring
      rw [h5]
      calc 720 / d0 * (Y (q + 6) * h (s k)) ≤ 720 / d0 * (d0 * h (s p)) := by gcongr
        _ = 720 * h (s p) := by field_simp
        _ ≤ _ := h4

/-- The weight of the `r`-th arrival after the first one: `162.4` for `r = 1`, and `d₀/Y_r` for
`r ≥ 2`. -/
noncomputable def weight (r : ℕ) : ℝ := if r ≤ 1 then 162.4 else Recursion.d0 / Recursion.Y r

lemma weight_nonneg (r : ℕ) : 0 ≤ weight r := by
  unfold weight
  split_ifs with h
  · norm_num
  · exact div_nonneg (by norm_num [Recursion.d0]) (Recursion.Y_pos (by omega)).le

/-- "`162.4 + d₀ Σ_{k ≥ 2} 1/Y_k`" is at most `1496.7`. -/
lemma sum_weight_le (M : ℕ) : ∑ r ∈ Icc 1 M, weight r ≤ 1496.7 := by
  have hsub : Icc 1 M ⊆ Icc 1 9 ∪ (range M).image (· + 10) := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_Icc.1 hk
    rcases le_or_gt k 9 with h | h
    · exact mem_union_left _ (mem_Icc.2 ⟨h1, h⟩)
    · exact mem_union_right _ (mem_image.2 ⟨k - 10, by simp; omega, by omega⟩)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => weight_nonneg _).trans ?_
  have hdis : Disjoint (Icc 1 9) ((range M).image (· + 10)) := by
    rw [disjoint_left]
    intro k hk hk'
    obtain ⟨j, -, rfl⟩ := mem_image.1 hk'
    have := (mem_Icc.1 hk).2
    omega
  rw [sum_union hdis, sum_image (fun a _ b _ h => by simpa using h)]
  have h1 : ∑ x ∈ range M, weight (x + 10) ≤ 3e-4 / 1.4e4 * (13 / 3) := by
    have h2 : ∀ x ∈ range M, weight (x + 10) ≤ 3e-4 / 1.4e4 * (1 / 1.3 : ℝ) ^ x := by
      intro x _
      unfold weight
      rw [ite_eq_right (by omega)]
      refine (div_le_div_of_nonneg_left (by norm_num [Recursion.d0]) (by positivity)
        (Recursion.Y_ge x)).trans (le_of_eq ?_)
      rw [Recursion.d0, one_div_pow, div_mul_div_comm, mul_one]
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (Recursion.geom_le M) (by norm_num)
  have h2 : ∑ x ∈ Icc 1 9, weight x ≤ 1496.65 := by
    norm_num [sum_Icc_succ_top, weight, Recursion.Y, Recursion.d0]
  norm_num at h1 h2 ⊢
  linarith

/-- "Then `|h_{a₁}| ≥ |h₁₄₂|`, `|h_{a₂}| ≥ |h_{a₁}|/162.4`, and
`|h_{a_{k+1}}| ≥ |h_{a₁}| Y_k/d₀` for `k ≥ 2`, by (C8)." Hence the sum of `1/|h_a|` over all
arrivals is at most `(1 + 162.4 + d₀ Σ_{k ≥ 2} 1/Y_k)/|h₁₄₂|`. -/
lemma arr_le (H : Contr h β W N m s kind) : arr h s kind m ≤ 1497.7 / h (s 0) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h1 | h1
    · have h2 := H.first
      have h3 := H.last
      rw [h1, h2] at h3
      cases h3
    · exact h1
  have p0 := H.h_pos (s 0)
  -- the first arrival
  obtain ⟨a, a1, a2, a3, a4⟩ := exists_first (kind := kind) (p := 0) (q := m + 1)
    ⟨m, by omega, by omega, H.last⟩
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h1 | h1
    · rw [h1, H.first] at a3; cases a3
    · exact h1
  have hgrow : ∀ k ≤ a, h (s 0) ≤ h (s k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have p := H.h_pos (s k)
      rcases hkind : kind k with _ | _ | _
      · exact H.trip_max k (by omega) hkind _ le_rfl (H.lt k (by omega)).le
      · have := H.block_end k (by omega) hkind
        linarith
      · exact absurd hkind (a4 k (by omega) (by omega))
  have pa := H.h_pos (s a)
  have ha := hgrow a le_rfl
  -- the arrivals as a finite set
  have e1 : arr h s kind m = ∑ i ∈ (Icc 1 m).filter (fun i => kind i = .line), 1 / h (s i) := by
    unfold arr
    rw [sum_filter, ← sum_image (f := fun i => if kind i = .line then 1 / h (s i) else 0)
      (g := fun i => i + 1) (s := range m) (fun i _ j _ hij => by simpa using hij)]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_image, mem_range, mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
  have e2 : (Icc 1 m).filter (fun i => kind i = .line) =
      insert a ((Ioc a m).filter fun i => kind i = .line) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_insert, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_trichotomy i a with h4 | h4 | h4
      · exact absurd h3 (a4 i (by omega) h4)
      · exact Or.inl h4
      · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by omega, by omega⟩, a3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  rw [e1, e2, sum_insert (by simp)]
  have hinj : Set.InjOn (arrivals kind a)
      ((Ioc a m).filter fun i => kind i = .line : Finset ℕ) := by
    have aux : ∀ i j, a < i → i < j → kind j = .line → arrivals kind a i < arrivals kind a j := by
      intro i j hi hij hj
      have h1 := arrivals_add (kind := kind) hi.le hij.le
      have h2 : 0 < arrivals kind i j := by
        unfold arrivals
        exact card_pos.2 ⟨j, by simp [hij, hj]⟩
      omega
    intro i hi j hj hij
    simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at hi hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · have := aux i j hi.1.1 h1 hj.2; omega
    · exact h1
    · have := aux j i hj.1.1 h1 hi.2; omega
  have h1 : ∑ i ∈ (Ioc a m).filter (fun i => kind i = .line), 1 / h (s i) ≤
      ∑ i ∈ (Ioc a m).filter (fun i => kind i = .line), weight (arrivals kind a i) / h (s a) := by
    refine sum_le_sum fun i hi => ?_
    simp only [mem_filter, mem_Ioc] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have p := H.h_pos (s i)
    have hr : 1 ≤ arrivals kind a i := by
      unfold arrivals
      exact card_pos.2 ⟨i, by simp [h1, h3]⟩
    unfold weight
    split_ifs with h4
    · rw [div_le_div_iff₀ p pa, one_mul]
      exact H.gain_one a i h1 h2 a3 h3 (by omega)
    · have h5 := gain_all H h1 h2 a3 h3 hr
      have hY := Recursion.Y_pos hr
      rw [div_div, div_le_div_iff₀ p (by positivity), one_mul]
      exact h5
  have h2 : ∑ i ∈ (Ioc a m).filter (fun i => kind i = .line), weight (arrivals kind a i) ≤
      1496.7 := by
    rw [← sum_image (f := weight) hinj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 1 (arrivals kind a m)) ?_
      fun _ _ _ => weight_nonneg _) (sum_weight_le _)
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hr
    simp only [mem_filter, mem_Ioc] at hi
    refine mem_Icc.2 ⟨?_, ?_⟩
    · unfold arrivals
      exact card_pos.2 ⟨i, by simp [hi.1.1, hi.2]⟩
    · have := arrivals_add (kind := kind) hi.1.1.le hi.1.2
      omega
  rw [← sum_div] at h1
  have h3 : 1 / h (s a) ≤ 1 / h (s 0) := one_div_le_one_div_of_le p0 ha
  have h4 : (∑ i ∈ (Ioc a m).filter (fun i => kind i = .line), weight (arrivals kind a i)) /
      h (s a) ≤ 1496.7 / h (s 0) := by
    refine (div_le_div_of_nonneg_right h2 pa.le).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) p0 ha
  have e3 : 1497.7 / h (s 0) = 1 / h (s 0) + 1496.7 / h (s 0) := by rw [← add_div]; norm_num
  rw [e3]
  linarith

/-- "So the sum of `1/|h_e|` over all blocks is at most ... `9100/|h₁₄₂|`." -/
theorem ends_le_const (H : Contr h β W N m s kind) :
    1 / h (s 0) + ends h s kind m ≤ 9100 / h (s 0) := by
  have h1 := ends_le H le_rfl
  have h2 := arr_le H
  have p0 := H.h_pos (s 0)
  have pm := H.h_pos (s m)
  have h3 : 0 ≤ 4 / h (s m) := by positivity
  have h4 : 0 < 1 / h (s 0) := by positivity
  have e1 : 9100 / h (s 0) = 9100 * (1 / h (s 0)) := by ring
  have e2 : 1497.7 / h (s 0) = 1497.7 * (1 / h (s 0)) := by ring
  have e3 : 4 / h (s 0) = 4 * (1 / h (s 0)) := by ring
  rw [e1]
  rw [e2] at h2
  rw [e3] at h1
  generalize 1 / h (s 0) = u at *
  norm_num at h2 ⊢
  linarith

/-- **Lemma 9.1** (label `le:contr`), the inequality. "Then `Σ_{j=142}^{n} 0.3^{1-j} |v_j| ≤ 0.03`."
Here `W j` is `0.3^{1-j} |v_j|`, `s 0 = 142`, `s m = n`, and (C12)(3) gives `|h₁₄₂| ≥ 1.74e30`. "The
last term, for `j = n`, is at most `1.25/|h_n|` and is contained in this margin." -/
theorem sum_contracted_le (H : Contr h β W N m s kind) (h142 : 1.74e30 ≤ h (s 0)) :
    ∑ j ∈ Icc (s 0) (s m), W j ≤ 0.03 := by
  have hs : s 0 ≤ s m := mono_of_lt H.lt (Nat.zero_le _) le_rfl
  have p0 := H.h_pos (s 0)
  have pm := H.h_pos (s m)
  have h1 := (sum_W_le H le_rfl).1
  have h2 := ends_le_const H
  have h3 := arr_le H
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h1 | h1
    · have h2 := H.first
      have h3 := H.last
      rw [h1, h2] at h3
      cases h3
    · exact h1
  have h4 : 1 / h (s m) ≤ arr h s kind m := by
    unfold arr
    have := single_le_sum (f := fun i => if kind (i + 1) = .line then 1 / h (s (i + 1)) else 0)
      (s := range m) (a := m - 1) (fun i _ => by
        have := H.h_pos (s (i + 1))
        split_ifs <;> positivity) (mem_range.2 (by omega))
    simp only [Nat.sub_add_cancel hm, H.last, ite_true] at this
    exact this
  have h5 : W (s m) ≤ 1.25 * (1 / h (s m)) := by
    refine (H.W_le (s m) hs le_rfl).trans ((add_le_add_right H.beta_end _).trans (le_of_eq ?_))
    field_simp
    norm_num
  have h6 : 1 / h (s 0) ≤ 1 / 1.74e30 := one_div_le_one_div_of_le (by norm_num) h142
  have e : ∑ j ∈ Icc (s 0) (s m), W j = ∑ j ∈ Ico (s 0) (s m), W j + W (s m) := by
    rw [← insert_right_Ico hs, sum_insert (by simp), add_comm]
  have e1 : 9100 / h (s 0) = 9100 * (1 / h (s 0)) := by ring
  have e2 : 1497.7 / h (s 0) = 1497.7 * (1 / h (s 0)) := by ring
  rw [e]
  rw [e1] at h2
  rw [e2] at h3
  generalize 1 / h (s 0) = u at *
  generalize 1 / h (s m) = u' at *
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  linarith

end contr

end HenonNewhouse.Growth
