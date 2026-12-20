-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/TricoloredSumFree/MaxEntropyTriple.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.SliceRank

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Order.IntermediateValue

/-!
# Distributions on Sum-Constrained Triples with Maximum-Entropy Marginals

This module establishes the discrete Pebody--Norin marginal existence theorem for probability
distributions on triples $(a, b, c) \in \{0, 1, \dots, m\}^3$ satisfying $a + b + c = m$, and
applies it to the maximum-entropy exponential family achieving the prime cap-set exponent
`ZMod.alphaCapSet p`. All theorems in this module are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Combinatorics.Additive.TricoloredSumFree.latticeWeight`: nonnegative integer
  lattice-path weight $W_{a, b}(x, y) = \binom{x + y}{x} \binom{a + b - x - y}{a - x}$.

## Main results

* `PaperLib.Combinatorics.Additive.TricoloredSumFree.sum_latticeWeight_diag`,
  `PaperLib.Combinatorics.Additive.TricoloredSumFree.sum_latticeWeight_right`,
  `PaperLib.Combinatorics.Additive.TricoloredSumFree.sum_latticeWeight_left`: diagonal, column,
  and row sum identities for `latticeWeight`.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.not_exists_zero_prefixSum_of_pos_triple`:
  discrete Norin prefix-sum contradiction lemma for functions with strictly positive triple sums
  and nonnegative prefix sums.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_nonneg_prefixSum_shift`: existence of
  a linear shift $g(j) = f(j) - 2 \alpha (3 j - m)$ with nonnegative prefix sums whenever $f$ has
  nonnegative triple sums on $a + b + c = m$.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_tripleDist_of_antitone`: discrete
  Pebody--Norin marginal existence theorem for antitone probability distributions on
  $\{0, \dots, m\}$ with mean $m / 3$.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_maxEntropy_tripleDist`: existence of
  a symmetric-marginal triple distribution on $\{0, \dots, p - 1\}^3$ supported on
  $a + b + c = p - 1$ whose marginal Shannon entropy equals $\log \alpha_p$.

## References

* R. Kleinberg, W. F. Sawin, and D. E. Speyer, *The growth rate of tri-colored sum-free sets*,
  Discrete Anal. (2018), paper 12, 10 pp., doi:10.19086/da.3734.
* L. Pebody, *Proof of a conjecture of Kleinberg--Sawin--Speyer*, Discrete Anal. (2018),
  paper 13, 7 pp., doi:10.19086/da.3735.
* S. Norin, *A distribution on triples with maximum entropy marginal*, Forum Math. Sigma 7
  (2019), e46, 12 pp., doi:10.1017/fms.2019.41.

## Source correspondence

* `def:tsf-met-weight` ↔ `latticeWeight`
* `lem:tsf-met-weight-sums` ↔ `sum_latticeWeight_diag`, `sum_latticeWeight_right`,
  `sum_latticeWeight_left`
* `lem:tsf-met-prefix-contra` ↔ `not_exists_zero_prefixSum_of_pos_triple`
* `thm:tsf-met-shift` ↔ `exists_nonneg_prefixSum_shift`
* `thm:tsf-met-norin` ↔ `exists_tripleDist_of_antitone`
* `thm:tsf-met-gibbs` ↔ `exists_maxEntropy_tripleDist`
-/

public section

namespace PaperLib.Combinatorics.Additive.TricoloredSumFree

open scoped BigOperators

/-! ### Symmetric lattice-path binomial weights -/

/-- Nonnegative integer lattice-path weight
$W_{a, b}(x, y) = \binom{x + y}{x} \binom{a + b - x - y}{a - x}$. -/
@[expose]
def latticeWeight (a b x y : ℕ) : ℕ :=
  (x + y).choose x * (a + b - x - y).choose (a - x)

private lemma sum_range_add_choose (a b : ℕ) :
    ∑ y ∈ Finset.range (b + 1), (a + y).choose a = (a + b + 1).choose (a + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, show a + (b + 1) = a + b + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (a + b + 1) a).symm

private lemma latticeWeight_symm {a b x y : ℕ} (hx : x ≤ a) (hy : y ≤ b) :
    latticeWeight a b x y = latticeWeight b a y x := by
  simp only [latticeWeight]
  have h1 : (x + y).choose x = (y + x).choose y := by
    rw [add_comm y x, Nat.choose_symm_add]
  have h2 : (a + b - x - y).choose (a - x) = (b + a - y - x).choose (b - y) := by
    have hsum : a + b - x - y = (a - x) + (b - y) := by omega
    have hsum' : b + a - y - x = (a - x) + (b - y) := by omega
    rw [hsum, hsum', Nat.choose_symm_add]
  rw [h1, h2]

/-- Diagonal sum identity for `latticeWeight`: summing $W_{a, b}(x, y)$ over
$0 \le x \le a$, $0 \le y \le b$ with $x + y = z$ yields $\binom{a + b}{a}$ whenever
$z \le a + b$. -/
theorem sum_latticeWeight_diag (a b z : ℕ) (hz : z ≤ a + b) :
    ∑ p ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun p ↦ p.1 + p.2 = z),
      latticeWeight a b p.1 p.2 = (a + b).choose a := by
  rw [Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ x ∈ Finset.range (a + 1),
      (∑ y ∈ Finset.range (b + 1), if x + y = z then latticeWeight a b x y else 0) =
        z.choose x * (a + b - z).choose (a - x) := by
    intro x hx
    have hxa : x ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    by_cases hxz : x ≤ z
    · by_cases hzb : z - x ≤ b
      · have hmem : z - x ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (z - x)]
        · have hadd : x + (z - x) = z := by omega
          have hsub : a + b - x - (z - x) = a + b - z := by omega
          simp [latticeWeight, hadd, hsub]
        · intro y _ hy
          split_ifs with hxy
          · exfalso
            exact hy (by omega)
          · rfl
        · intro hnot
          exact (hnot hmem).elim
      · have hzero : ∑ y ∈ Finset.range (b + 1),
            (if x + y = z then latticeWeight a b x y else 0) = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hyb : y ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
          split_ifs with hxy
          · omega
          · rfl
        rw [hzero, Nat.choose_eq_zero_of_lt (by omega : a + b - z < a - x), mul_zero]
    · have hzero : ∑ y ∈ Finset.range (b + 1),
          (if x + y = z then latticeWeight a b x y else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        split_ifs with hxy
        · omega
        · rfl
      rw [hzero, Nat.choose_eq_zero_of_lt (by omega : z < x), zero_mul]
  rw [Finset.sum_congr rfl hinner]
  have hv := Nat.add_choose_eq z (a + b - z) a
  rw [show z + (a + b - z) = a + b by omega] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ z.choose i * (a +
    b - z).choose j)]

private lemma sum_latticeWeight_right_aux :
    ∀ n a b x, a + b = n → x ≤ a →
      ∑ y ∈ Finset.range (b + 1), latticeWeight a b x y = (a + b + 1).choose (a + 1)
  | 0, a, b, x, hab, hxa => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hx : x = 0 := by omega
    subst ha; subst hb; subst hx
    simp [latticeWeight]
  | n + 1, a, b, x, hab, hxa => by
    by_cases hxe : x = a
    · subst hxe
      have hterm : ∀ y ∈ Finset.range (b + 1), latticeWeight x b x y = (x + y).choose x := by
        intro y _
        simp [latticeWeight]
      rw [Finset.sum_congr rfl hterm, sum_range_add_choose]
    · by_cases hb0 : b = 0
      · subst hb0
        simp [latticeWeight, Nat.choose_self]
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
        have hxa' : x ≤ a' := by omega
        rw [Finset.sum_range_succ]
        have hsplit : ∀ y ∈ Finset.range (b' + 1),
            latticeWeight (a' + 1) (b' + 1) x y =
              latticeWeight a' (b' + 1) x y + latticeWeight (a' + 1) b' x y := by
          intro y hy
          have hyb : y ≤ b' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
          simp only [latticeWeight]
          have h1 : a' + 1 + (b' + 1) - x - y = (a' + b' + 1 - x - y) + 1 := by omega
          have h2 : a' + 1 - x = (a' - x) + 1 := by omega
          have h3 : a' + (b' + 1) - x - y = a' + b' + 1 - x - y := by omega
          have h4 : a' + 1 + b' - x - y = a' + b' + 1 - x - y := by omega
          rw [h1, h2, Nat.choose_succ_succ, mul_add, h3, h4]
        have hlast : latticeWeight (a' + 1) (b' + 1) x (b' + 1) =
            latticeWeight a' (b' + 1) x (b' + 1) := by
          simp only [latticeWeight]
          have h1 : a' + 1 + (b' + 1) - x - (b' + 1) = a' + 1 - x := by omega
          have h2 : a' + (b' + 1) - x - (b' + 1) = a' - x := by omega
          rw [h1, h2, Nat.choose_self, Nat.choose_self]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hlast]
        have hre :
            (∑ y ∈ Finset.range (b' + 1), latticeWeight a' (b' + 1) x y) +
              (∑ y ∈ Finset.range (b' + 1), latticeWeight (a' + 1) b' x y) +
              latticeWeight a' (b' + 1) x (b' + 1) =
            (∑ y ∈ Finset.range (b' + 2), latticeWeight a' (b' + 1) x y) +
              (∑ y ∈ Finset.range (b' + 1), latticeWeight (a' + 1) b' x y) := by
          rw [Finset.sum_range_succ (fun y ↦ latticeWeight a' (b' + 1) x y) (b' + 1)]
          omega
        rw [hre]
        have ih1 := sum_latticeWeight_right_aux n a' (b' + 1) x (by omega) hxa'
        have ih2 := sum_latticeWeight_right_aux n (a' + 1) b' x (by omega) hxa
        rw [ih1, ih2]
        have heq1 : a' + (b' + 1) + 1 = a' + b' + 2 := by omega
        have heq2 : a' + 1 + b' + 1 = a' + b' + 2 := by omega
        have heq3 : a' + 1 + (b' + 1) + 1 = (a' + b' + 2) + 1 := by omega
        rw [heq1, heq2, heq3]
        exact (Nat.choose_succ_succ (a' + b' + 2) (a' + 1)).symm

/-- Column sum identity for `latticeWeight`: for every $x \le a$,
$\sum_{y = 0}^{b} W_{a, b}(x, y) = \binom{a + b + 1}{a + 1}$. -/
theorem sum_latticeWeight_right (a b x : ℕ) (hx : x ≤ a) :
    ∑ y ∈ Finset.range (b + 1), latticeWeight a b x y = (a + b + 1).choose (a + 1) :=
  sum_latticeWeight_right_aux (a + b) a b x rfl hx

/-- Row sum identity for `latticeWeight`: for every $y \le b$,
$\sum_{x = 0}^{a} W_{a, b}(x, y) = \binom{a + b + 1}{b + 1}$. -/
theorem sum_latticeWeight_left (a b y : ℕ) (hy : y ≤ b) :
    ∑ x ∈ Finset.range (a + 1), latticeWeight a b x y = (a + b + 1).choose (b + 1) := by
  have hcongr : ∀ x ∈ Finset.range (a + 1), latticeWeight a b x y = latticeWeight b a y x := by
    intro x hx
    exact latticeWeight_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hy
  rw [Finset.sum_congr rfl hcongr, sum_latticeWeight_right b a y hy, add_comm b a]

/-! ### Prefix-sum helpers and the discrete Norin contradiction lemma -/

private lemma sum_Iic_eq_sum_range {m : ℕ} (f : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    ∑ j ∈ Finset.Iic k, f j =
      ∑ j ∈ Finset.range (k.val + 1),
        if hj : j ≤ m then f ⟨j, Nat.lt_succ_of_le hj⟩ else 0 := by
  refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro n hn
    have hnk : n ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnm : n ≤ m := hnk.trans (Nat.lt_succ_iff.mp k.isLt)
    exact ⟨⟨n, Nat.lt_succ_of_le hnm⟩, Finset.mem_Iic.mpr hnk, rfl⟩
  · intro j _
    have hjm : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
    simp [hjm]

private lemma sum_range_shift (f : ℕ → ℝ) (c L : ℕ) :
    ∑ u ∈ Finset.range L, f (c + u) =
      (∑ j ∈ Finset.range (c + L), f j) - ∑ j ∈ Finset.range c, f j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, show c + (L + 1) = (c + L) + 1 by omega,
      Finset.sum_range_succ]
    ring

private lemma sum_range_sub (f : ℕ → ℝ) {c L : ℕ} (hL : L ≤ c) :
    ∑ w ∈ Finset.range (L + 1), f (c - w) =
      (∑ j ∈ Finset.range (c + 1), f j) - ∑ j ∈ Finset.range (c - L), f j := by
  induction L with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ L ih =>
    rw [Finset.sum_range_succ (fun w ↦ f (c - w)) (L + 1), ih (by omega)]
    have hstep : c - L = (c - (L + 1)) + 1 := by omega
    rw [hstep, Finset.sum_range_succ f (c - (L + 1))]
    ring

private lemma sum_even_add_odd (f : ℕ → ℝ) (k : ℕ) :
    (∑ t ∈ Finset.range (k + 1), f (2 * t)) + (∑ t ∈ Finset.range k, f (2 * t + 1)) =
      ∑ j ∈ Finset.range (2 * k + 1), f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun t ↦ f (2 * t)) (k + 1),
      Finset.sum_range_succ (fun t ↦ f (2 * t + 1)) k,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      Finset.sum_range_succ f ((2 * k + 1) + 1), Finset.sum_range_succ f (2 * k + 1), ← ih,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    ring

private lemma sum_latticeWeight_weighted_diag (a b : ℕ) (g : ℕ → ℝ) :
    ∑ u ∈ Finset.range (a + 1), ∑ z ∈ Finset.range (b + 1),
        (latticeWeight a b u z : ℝ) * g (u + z) =
      ((a + b).choose a : ℝ) * ∑ w ∈ Finset.range (a + b + 1), g w := by
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
      p.1 + p.2 ∈ Finset.range (a + b + 1) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwf : ∀ p ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter
      (fun p ↦ p.1 + p.2 = w),
      (latticeWeight a b p.1 p.2 : ℝ) * g (p.1 + p.2) =
        (latticeWeight a b p.1 p.2 : ℝ) * g w := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hwf, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_latticeWeight_diag a b w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw))]

private lemma choose_le_choose_succ_of_two_mul_le {r k : ℕ} (hk : 2 * k + 1 ≤ r) :
    r.choose k ≤ r.choose (k + 1) := by
  have hrel : (k + 1) * r.choose (k + 1) = (r - k) * r.choose k := by
    have h := Nat.choose_succ_right_eq r k
    linarith
  have hle : (k + 1) * r.choose k ≤ (r - k) * r.choose k :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (hle.trans_eq hrel.symm) (Nat.succ_pos k)

private lemma not_exists_zero_prefixSum_eq {m : ℕ} (hm : 1 ≤ m) (hN : ℕ → ℝ)
    (hpos : ∀ a b c : ℕ, a + b + c = m → 0 < hN a + hN b + hN c)
    (r : ℕ) (h3r : 3 * r = 2 * m)
    (hSr : ∑ j ∈ Finset.range (r + 1), hN j = 0) : False := by
  let k : ℕ := m / 3
  have hmk : m = 3 * k := by omega
  have hrk : r = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, hN j
  have hS0 : S 0 = 0 := by simp [S]
  have hS2k : S (2 * k + 1) = 0 := by simpa [S, hrk] using hSr
  have hA : 0 < ∑ t ∈ Finset.range (k + 1), (hN (k - t) + hN (2 * k - t) + hN (2 * t)) := by
    refine Finset.sum_pos (fun t ht ↦ ?_) (Finset.nonempty_range_iff.mpr (by omega))
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    exact hpos (k - t) (2 * k - t) (2 * t) (by omega)
  have hB : 0 < ∑ t ∈ Finset.range k, (hN (k - 1 - t) + hN (2 * k - t) + hN (2 * t + 1)) := by
    refine Finset.sum_pos (fun t ht ↦ ?_) (Finset.nonempty_range_iff.mpr (by omega))
    have htk : t < k := Finset.mem_range.mp ht
    exact hpos (k - 1 - t) (2 * k - t) (2 * t + 1) (by omega)
  have h1 : ∑ t ∈ Finset.range (k + 1), hN (k - t) = S (k + 1) := by
    have h := sum_range_sub hN (le_refl k)
    simpa [S, hS0] using h
  have h2 : ∑ t ∈ Finset.range (k + 1), hN (2 * k - t) = S (2 * k + 1) - S k := by
    have h := sum_range_sub hN (show k ≤ 2 * k by omega)
    simpa [S, show 2 * k - k = k by omega] using h
  have h3 : ∑ t ∈ Finset.range k, hN (k - 1 - t) = S k := by
    have h := sum_range_sub hN (le_refl (k - 1))
    rw [show k - 1 + 1 = k by omega] at h
    simpa [S, hS0] using h
  have h4 : ∑ t ∈ Finset.range k, hN (2 * k - t) = S (2 * k + 1) - S (k + 1) := by
    have h := sum_range_sub hN (show k - 1 ≤ 2 * k by omega)
    rw [show k - 1 + 1 = k by omega, show 2 * k - (k - 1) = k + 1 by omega] at h
    exact h
  have h5 : (∑ t ∈ Finset.range (k + 1), hN (2 * t)) +
      (∑ t ∈ Finset.range k, hN (2 * t + 1)) = S (2 * k + 1) :=
    sum_even_add_odd hN k
  have hsum_eq :
      (∑ t ∈ Finset.range (k + 1), (hN (k - t) + hN (2 * k - t) + hN (2 * t))) +
        (∑ t ∈ Finset.range k, (hN (k - 1 - t) + hN (2 * k - t) + hN (2 * t + 1))) =
      3 * S (2 * k + 1) := by
    simp only [Finset.sum_add_distrib]
    rw [h1, h2, h3, h4]
    linarith [h5]
  linarith

private lemma not_exists_zero_prefixSum_caseA {m : ℕ} (hN : ℕ → ℝ)
    (hpos : ∀ a b c : ℕ, a + b + c = m → 0 < hN a + hN b + hN c)
    (hSnonneg : ∀ n ≤ m + 1, 0 ≤ ∑ j ∈ Finset.range n, hN j)
    {r : ℕ} (h3r : 3 * r < 2 * m) (h2r : m < 2 * r)
    (hSr : ∑ j ∈ Finset.range (r + 1), hN j = 0) : False := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, hN j
  let a : ℕ := 2 * r - m
  let b : ℕ := m - r - 1
  have hab : a + b = r - 1 := by omega
  have hsum_pos : 0 < ∑ u ∈ Finset.range (a + 1), ∑ z ∈ Finset.range (b + 1),
      (latticeWeight a b u z : ℝ) * (hN (r - (u + z)) + hN (m - r + u) + hN z) := by
    refine Finset.sum_pos' (fun u hu ↦ Finset.sum_nonneg fun z hz ↦ ?_)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos a), ?_⟩
    · have hua : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hzb : z ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
      exact mul_nonneg (Nat.cast_nonneg _)
        (le_of_lt (hpos (r - (u + z)) (m - r + u) z (by omega)))
    · refine Finset.sum_pos' (fun z hz ↦ ?_)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos b), ?_⟩
      · have hzb : z ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
        exact mul_nonneg (Nat.cast_nonneg _)
          (le_of_lt (hpos (r - (0 + z)) (m - r + 0) z (by omega)))
      · have hw0 : 0 < (latticeWeight a b 0 0 : ℝ) := by
          simp only [latticeWeight, Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul]
          exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
        exact mul_pos hw0 (hpos (r - (0 + 0)) (m - r + 0) 0 (by omega))
  have h1 : ∑ u ∈ Finset.range (a + 1), ∑ z ∈ Finset.range (b + 1),
      (latticeWeight a b u z : ℝ) * hN (r - (u + z)) =
      ((a + b).choose a : ℝ) * (S (r + 1) - S 1) := by
    rw [sum_latticeWeight_weighted_diag a b (fun w ↦ hN (r - w)),
      sum_range_sub hN (show a + b ≤ r by omega), show r - (a + b) = 1 by omega]
  have h2 : ∑ u ∈ Finset.range (a + 1), ∑ z ∈ Finset.range (b + 1),
      (latticeWeight a b u z : ℝ) * hN (m - r + u) =
      (r.choose (a + 1) : ℝ) * (S (r + 1) - S (m - r)) := by
    calc
      ∑ u ∈ Finset.range (a + 1), ∑ z ∈ Finset.range (b + 1),
          (latticeWeight a b u z : ℝ) * hN (m - r + u)
          = ∑ u ∈ Finset.range (a + 1),
              ((∑ z ∈ Finset.range (b + 1), latticeWeight a b u z : ℕ) : ℝ) * hN (m - r + u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_mul, Nat.cast_sum]
      _ = ∑ u ∈ Finset.range (a + 1), (r.choose (a + 1) : ℝ) * hN (m - r + u) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [sum_latticeWeight_right a b u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)),
              show a + b + 1 = r by omega]
      _ = (r.choose (a + 1) : ℝ) * ∑ u ∈ Finset.range (a + 1), hN (m - r + u) := by
            rw [← Finset.mul_sum]
      _ = (r.choose (a + 1) : ℝ) * (S (r + 1) - S (m - r)) := by
            rw [sum_range_shift hN (m - r) (a + 1), show m - r + (a + 1) = r + 1 by omega]
  have h3 : ∑ u ∈ Finset.range (a + 1), ∑ z ∈ Finset.range (b + 1),
      (latticeWeight a b u z : ℝ) * hN z =
      (r.choose a : ℝ) * S (m - r) := by
    rw [Finset.sum_comm]
    calc
      ∑ z ∈ Finset.range (b + 1), ∑ u ∈ Finset.range (a + 1),
          (latticeWeight a b u z : ℝ) * hN z
          = ∑ z ∈ Finset.range (b + 1),
              ((∑ u ∈ Finset.range (a + 1), latticeWeight a b u z : ℕ) : ℝ) * hN z := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Finset.sum_mul, Nat.cast_sum]
      _ = ∑ z ∈ Finset.range (b + 1), (r.choose (b + 1) : ℝ) * hN z := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            rw [sum_latticeWeight_left a b z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)),
              show a + b + 1 = r by omega]
      _ = (r.choose (b + 1) : ℝ) * S (m - r) := by
            rw [← Finset.mul_sum, show b + 1 = m - r by omega]
      _ = (r.choose a : ℝ) * S (m - r) := by
            have hsym : r.choose (b + 1) = r.choose a := by
              rw [show b + 1 = r - a by omega, Nat.choose_symm (by omega : a ≤ r)]
            rw [hsym]
  have hsplit : ∑ u ∈ Finset.range (a + 1), ∑ z ∈ Finset.range (b + 1),
      (latticeWeight a b u z : ℝ) * (hN (r - (u + z)) + hN (m - r + u) + hN z) =
      -((a + b).choose a : ℝ) * S 1 -
        ((r.choose (a + 1) : ℝ) - (r.choose a : ℝ)) * S (m - r) := by
    have hexp : ∀ u z, (latticeWeight a b u z : ℝ) * (hN (r - (u + z)) + hN (m - r + u) + hN z) =
        (latticeWeight a b u z : ℝ) * hN (r - (u + z)) +
          (latticeWeight a b u z : ℝ) * hN (m - r + u) +
          (latticeWeight a b u z : ℝ) * hN z := fun u z ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [h1, h2, h3, show S (r + 1) = 0 from hSr]
    ring
  have hcle : (r.choose a : ℝ) ≤ (r.choose (a + 1) : ℝ) :=
    Nat.cast_le.mpr (choose_le_choose_succ_of_two_mul_le (by omega))
  have hS1 : 0 ≤ S 1 := hSnonneg 1 (by omega)
  have hSmr : 0 ≤ S (m - r) := hSnonneg (m - r) (by omega)
  have hnonpos : -((a + b).choose a : ℝ) * S 1 -
      ((r.choose (a + 1) : ℝ) - (r.choose a : ℝ)) * S (m - r) ≤ 0 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) ((a + b).choose a)]
  linarith

private lemma not_exists_zero_prefixSum_caseB {m : ℕ} (hN : ℕ → ℝ)
    (hpos : ∀ a b c : ℕ, a + b + c = m → 0 < hN a + hN b + hN c)
    (hSnonneg : ∀ n ≤ m + 1, 0 ≤ ∑ j ∈ Finset.range n, hN j)
    {r s : ℕ} (hsm : s ≤ m) (h2r : 2 * r ≤ m) (hrs : m < r + s)
    (hSr : ∑ j ∈ Finset.range (r + 1), hN j = 0)
    (hSs : ∑ j ∈ Finset.range (s + 1), hN j = 0) : False := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, hN j
  let a : ℕ := r
  let b : ℕ := r + s - m
  have hsum_pos : 0 < ∑ x ∈ Finset.range (a + 1), ∑ u ∈ Finset.range (b + 1),
      (latticeWeight a b x u : ℝ) * (hN x + hN (m - s + u) + hN (s - (x + u))) := by
    refine Finset.sum_pos' (fun x hx ↦ Finset.sum_nonneg fun u hu ↦ ?_)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos a), ?_⟩
    · have hxa : x ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hub : u ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      exact mul_nonneg (Nat.cast_nonneg _)
        (le_of_lt (hpos x (m - s + u) (s - (x + u)) (by omega)))
    · refine Finset.sum_pos' (fun u hu ↦ ?_)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos b), ?_⟩
      · have hub : u ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        exact mul_nonneg (Nat.cast_nonneg _)
          (le_of_lt (hpos 0 (m - s + u) (s - (0 + u)) (by omega)))
      · have hw0 : 0 < (latticeWeight a b 0 0 : ℝ) := by
          simp only [latticeWeight, Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul]
          exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
        exact mul_pos hw0 (hpos 0 (m - s + 0) (s - (0 + 0)) (by omega))
  have h1 : ∑ x ∈ Finset.range (a + 1), ∑ u ∈ Finset.range (b + 1),
      (latticeWeight a b x u : ℝ) * hN x =
      ((a + b + 1).choose (a + 1) : ℝ) * S (r + 1) := by
    calc
      ∑ x ∈ Finset.range (a + 1), ∑ u ∈ Finset.range (b + 1),
          (latticeWeight a b x u : ℝ) * hN x
          = ∑ x ∈ Finset.range (a + 1),
              ((∑ u ∈ Finset.range (b + 1), latticeWeight a b x u : ℕ) : ℝ) * hN x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_mul, Nat.cast_sum]
      _ = ∑ x ∈ Finset.range (a + 1), ((a + b + 1).choose (a + 1) : ℝ) * hN x := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [sum_latticeWeight_right a b x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
      _ = ((a + b + 1).choose (a + 1) : ℝ) * S (r + 1) := by
            rw [← Finset.mul_sum]
  have h2 : ∑ x ∈ Finset.range (a + 1), ∑ u ∈ Finset.range (b + 1),
      (latticeWeight a b x u : ℝ) * hN (m - s + u) =
      ((a + b + 1).choose (b + 1) : ℝ) * (S (r + 1) - S (m - s)) := by
    rw [Finset.sum_comm]
    calc
      ∑ u ∈ Finset.range (b + 1), ∑ x ∈ Finset.range (a + 1),
          (latticeWeight a b x u : ℝ) * hN (m - s + u)
          = ∑ u ∈ Finset.range (b + 1),
              ((∑ x ∈ Finset.range (a + 1), latticeWeight a b x u : ℕ) : ℝ) * hN (m - s + u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_mul, Nat.cast_sum]
      _ = ∑ u ∈ Finset.range (b + 1), ((a + b + 1).choose (b + 1) : ℝ) * hN (m - s + u) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [sum_latticeWeight_left a b u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]
      _ = ((a + b + 1).choose (b + 1) : ℝ) * ∑ u ∈ Finset.range (b + 1), hN (m - s + u) := by
            rw [← Finset.mul_sum]
      _ = ((a + b + 1).choose (b + 1) : ℝ) * (S (r + 1) - S (m - s)) := by
            rw [sum_range_shift hN (m - s) (b + 1), show m - s + (b + 1) = r + 1 by omega]
  have h3 : ∑ x ∈ Finset.range (a + 1), ∑ u ∈ Finset.range (b + 1),
      (latticeWeight a b x u : ℝ) * hN (s - (x + u)) =
      ((a + b).choose a : ℝ) * (S (s + 1) - S (m - 2 * r)) := by
    rw [sum_latticeWeight_weighted_diag a b (fun w ↦ hN (s - w)),
      sum_range_sub hN (show a + b ≤ s by omega), show s - (a + b) = m - 2 * r by omega]
  have hsplit : ∑ x ∈ Finset.range (a + 1), ∑ u ∈ Finset.range (b + 1),
      (latticeWeight a b x u : ℝ) * (hN x + hN (m - s + u) + hN (s - (x + u))) =
      -((a + b + 1).choose (b + 1) : ℝ) * S (m - s) -
        ((a + b).choose a : ℝ) * S (m - 2 * r) := by
    have hexp : ∀ x u, (latticeWeight a b x u : ℝ) * (hN x + hN (m - s + u) + hN (s - (x + u))) =
        (latticeWeight a b x u : ℝ) * hN x +
          (latticeWeight a b x u : ℝ) * hN (m - s + u) +
          (latticeWeight a b x u : ℝ) * hN (s - (x + u)) := fun x u ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [h1, h2, h3, show S (r + 1) = 0 from hSr, show S (s + 1) = 0 from hSs]
    ring
  have hSms : 0 ≤ S (m - s) := hSnonneg (m - s) (by omega)
  have hSm2r : 0 ≤ S (m - 2 * r) := hSnonneg (m - 2 * r) (by omega)
  have hnonpos : -((a + b + 1).choose (b + 1) : ℝ) * S (m - s) -
      ((a + b).choose a : ℝ) * S (m - 2 * r) ≤ 0 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) ((a + b + 1).choose (b + 1)),
      Nat.cast_nonneg (α := ℝ) ((a + b).choose a)]
  linarith

private lemma not_exists_zero_prefixSum_interval {m : ℕ} (hN : ℕ → ℝ)
    (hpos : ∀ a b c : ℕ, a + b + c = m → 0 < hN a + hN b + hN c)
    (hSnonneg : ∀ n ≤ m + 1, 0 ≤ ∑ j ∈ Finset.range n, hN j)
    {p q : ℕ} (hpm : p ≤ m) (hqm : q ≤ m) (hpq : p + q ≤ m) (h2pq : m ≤ 2 * p + q)
    (hSp : ∑ j ∈ Finset.range (p + 1), hN j = 0)
    (hSq : ∑ j ∈ Finset.range (q + 1), hN j = 0) : False := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, hN j
  let lo : ℕ := m - q - p
  let L : ℕ := p - lo
  have hsum_pos : 0 < ∑ u ∈ Finset.range (L + 1), (hN (lo + u) + hN (p - u) + hN q) := by
    refine Finset.sum_pos (fun u hu ↦ ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero L))
    have huL : u ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    exact hpos (lo + u) (p - u) q (by omega)
  have h1 : ∑ u ∈ Finset.range (L + 1), hN (lo + u) = S (p + 1) - S lo := by
    rw [sum_range_shift hN lo (L + 1), show lo + (L + 1) = p + 1 by omega]
  have h2 : ∑ u ∈ Finset.range (L + 1), hN (p - u) = S (p + 1) - S lo := by
    rw [sum_range_sub hN (show L ≤ p by omega), show p - L = lo by omega]
  have h3 : ∑ _u ∈ Finset.range (L + 1), hN q = ((L + 1 : ℕ) : ℝ) * (S (q + 1) - S q) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hq : hN q = S (q + 1) - S q := by linarith [Finset.sum_range_succ hN q]
    rw [hq]
  have hsplit : ∑ u ∈ Finset.range (L + 1), (hN (lo + u) + hN (p - u) + hN q) =
      -2 * S lo - ((L + 1 : ℕ) : ℝ) * S q := by
    simp only [Finset.sum_add_distrib]
    rw [h1, h2, h3, show S (p + 1) = 0 from hSp, show S (q + 1) = 0 from hSq]
    ring
  have hSlo : 0 ≤ S lo := hSnonneg lo (by omega)
  have hSq' : 0 ≤ S q := hSnonneg q (by omega)
  have hnonpos : -2 * S lo - ((L + 1 : ℕ) : ℝ) * S q ≤ 0 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (L + 1)]
  linarith

/-- Discrete Norin prefix-sum contradiction lemma: if $h : \{0, \dots, m\} \to \mathbb{R}$
($m \ge 1$) satisfies $h(a) + h(b) + h(c) > 0$ whenever $a + b + c = m$ and has nonnegative
prefix sums $H(k) = \sum_{j = 0}^k h(j) \ge 0$, then:
1. no $r$ satisfies $3 r = 2 m$ and $H(r) = 0$;
2. no $r, s$ satisfy $3 r < 2 m < 3 s$ and $H(r) = H(s) = 0$. -/
theorem not_exists_zero_prefixSum_of_pos_triple {m : ℕ} (hm : 1 ≤ m) (h : Fin (m + 1) → ℝ)
    (hpos : ∀ a b c : Fin (m + 1), a.val + b.val + c.val = m → 0 < h a + h b + h c)
    (hpref : ∀ k : Fin (m + 1), 0 ≤ ∑ j ∈ Finset.Iic k, h j) :
    (¬ ∃ r : Fin (m + 1), 3 * r.val = 2 * m ∧ ∑ j ∈ Finset.Iic r, h j = 0) ∧
    (¬ ∃ r s : Fin (m + 1), 3 * r.val < 2 * m ∧ 2 * m < 3 * s.val ∧
      ∑ j ∈ Finset.Iic r, h j = 0 ∧ ∑ j ∈ Finset.Iic s, h j = 0) := by
  let hN : ℕ → ℝ := fun j ↦ if hj : j ≤ m then h ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  have hposN : ∀ a b c : ℕ, a + b + c = m → 0 < hN a + hN b + hN c := by
    intro a b c habc
    have ha : a ≤ m := by omega
    have hb : b ≤ m := by omega
    have hc : c ≤ m := by omega
    simp only [hN]
    split_ifs
    exact hpos ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩ ⟨c, Nat.lt_succ_of_le hc⟩ habc
  have hSnonneg : ∀ n ≤ m + 1, 0 ≤ ∑ j ∈ Finset.range n, hN j := by
    intro n hn
    cases n with
    | zero => simp
    | succ k =>
      have hk : k < m + 1 := Nat.lt_of_succ_le hn
      simpa [hN, sum_Iic_eq_sum_range h ⟨k, hk⟩] using hpref ⟨k, hk⟩
  constructor
  · rintro ⟨r, h3r, hHr⟩
    rw [sum_Iic_eq_sum_range] at hHr
    exact not_exists_zero_prefixSum_eq hm hN hposN r.val h3r hHr
  · rintro ⟨r, s, h3r, h3s, hHr, hHs⟩
    rw [sum_Iic_eq_sum_range] at hHr hHs
    have hrm : r.val ≤ m := Nat.lt_succ_iff.mp r.isLt
    have hsm : s.val ≤ m := Nat.lt_succ_iff.mp s.isLt
    by_cases h2r : m < 2 * r.val
    · exact not_exists_zero_prefixSum_caseA hN hposN hSnonneg h3r h2r hHr
    · by_cases hrs : m < r.val + s.val
      · exact not_exists_zero_prefixSum_caseB hN hposN hSnonneg hsm (by omega) hrs hHr hHs
      · by_cases h2rs : m ≤ 2 * r.val + s.val
        · exact not_exists_zero_prefixSum_interval hN hposN hSnonneg hrm hsm (by omega) h2rs
            hHr hHs
        · exact not_exists_zero_prefixSum_interval hN hposN hSnonneg hsm hrm (by omega) (by omega)
            hHs hHr

/-! ### Linear shift to nonnegative prefix sums -/

private lemma sum_Iic_val {m : ℕ} (k : Fin (m + 1)) :
    ∑ j ∈ Finset.Iic k, (j : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hrange : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  have hbij : ∑ j ∈ Finset.Iic k, (j : ℝ) = ∑ j ∈ Finset.range (k.val + 1), (j : ℝ) := by
    refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro n hn
      have hnk : n ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact ⟨⟨n, Nat.lt_succ_of_le (hnk.trans (Nat.lt_succ_iff.mp k.isLt))⟩,
        Finset.mem_Iic.mpr hnk, rfl⟩
    · intro _ _
      rfl
  rw [hbij, hrange k.val]

private lemma card_Iic_fin {m : ℕ} (k : Fin (m + 1)) :
    (Finset.Iic k).card = k.val + 1 := by
  have hbij : (Finset.Iic k).card = (Finset.range (k.val + 1)).card := by
    refine Finset.card_bij (fun (j : Fin (m + 1)) _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro n hn
      have hnk : n ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact ⟨⟨n, Nat.lt_succ_of_le (hnk.trans (Nat.lt_succ_iff.mp k.isLt))⟩,
        Finset.mem_Iic.mpr hnk, rfl⟩
  rw [hbij, Finset.card_range]

private lemma sum_Iic_shift_eq {m : ℕ} (f : Fin (m + 1) → ℝ) (α : ℝ) (k : Fin (m + 1)) :
    ∑ j ∈ Finset.Iic k, (f j - 2 * α * (3 * (j : ℝ) - (m : ℝ))) =
      ((k : ℝ) + 1) *
        ((∑ j ∈ Finset.Iic k, f j) / ((k : ℝ) + 1) - α * (3 * (k : ℝ) - 2 * (m : ℝ))) := by
  have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
  have hlin : ∑ j ∈ Finset.Iic k, (2 * α * (3 * (j : ℝ) - (m : ℝ))) =
      ((k : ℝ) + 1) * (α * (3 * (k : ℝ) - 2 * (m : ℝ))) := by
    calc
      ∑ j ∈ Finset.Iic k, (2 * α * (3 * (j : ℝ) - (m : ℝ)))
          = 6 * α * (∑ j ∈ Finset.Iic k, (j : ℝ)) -
              2 * α * (m : ℝ) * (∑ _j ∈ Finset.Iic k, (1 : ℝ)) := by
            simp_rw [show ∀ j : Fin (m + 1),
                2 * α * (3 * (j : ℝ) - (m : ℝ)) = 6 * α * (j : ℝ) - 2 * α * (m : ℝ) * 1 by
              intro j; ring]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 6 * α * ((k : ℝ) * ((k : ℝ) + 1) / 2) -
            2 * α * (m : ℝ) * ((k : ℝ) + 1) := by
            rw [sum_Iic_val, Finset.sum_const, card_Iic_fin, nsmul_eq_mul, mul_one,
              Nat.cast_add, Nat.cast_one]
      _ = ((k : ℝ) + 1) * (α * (3 * (k : ℝ) - 2 * (m : ℝ))) := by ring
  rw [Finset.sum_sub_distrib, hlin]
  field_simp [hkpos]

private lemma continuous_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ g i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hcons : (fun x ↦ (Finset.cons a t ha).inf' ⟨a, Finset.mem_cons_self a t⟩ (fun i ↦ g i x)) =
        fun x ↦ min (g a x) (t.inf' ht (fun i ↦ g i x)) := by
      ext x
      exact Finset.inf'_cons (f := fun i ↦ g i x) ht
    rw [hcons]
    exact (hg a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hg i (Finset.mem_cons.mpr (Or.inr hi)))

/-- Linear shift theorem: if $m \ge 1$ and $f : \{0, \dots, m\} \to \mathbb{R}$ satisfies
$f(a) + f(b) + f(c) \ge 0$ whenever $a + b + c = m$, then there exists $\alpha \in \mathbb{R}$
such that the shifted function $g(j) = f(j) - 2 \alpha (3 j - m)$ has nonnegative prefix sums. -/
theorem exists_nonneg_prefixSum_shift {m : ℕ} (hm : 1 ≤ m) (f : Fin (m + 1) → ℝ)
    (hf : ∀ a b c : Fin (m + 1), a.val + b.val + c.val = m → 0 ≤ f a + f b + f c) :
    ∃ α : ℝ, ∀ k : Fin (m + 1),
      0 ≤ ∑ j ∈ Finset.Iic k, (f j - 2 * α * (3 * (j : ℝ) - (m : ℝ))) := by
  let F : Fin (m + 1) → ℝ := fun k ↦ (∑ j ∈ Finset.Iic k, f j) / ((k : ℝ) + 1)
  let Φ : ℝ → ℝ := fun α ↦
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (m +
      1) ↦ F k - α * (3 * (k : ℝ) - 2 * (m : ℝ)))
  have hΦ_cont : Continuous Φ := by
    refine continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun k _ ↦ ?_
    exact continuous_const.sub (continuous_id.mul continuous_const)
  let R : ℝ := |F 0 - Φ 0| + |F (Fin.last m) - Φ 0| + 1
  have hRpos : 0 < R := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hΦ_lt_left : ∀ α < -R, Φ α < Φ 0 := by
    intro α hα
    have hle : Φ α ≤ F 0 - α * (3 * ((0 : Fin (m + 1)) : ℝ) - 2 * (m : ℝ)) :=
      Finset.inf'_le _ (Finset.mem_univ 0)
    have h0 : ((0 : Fin (m + 1)) : ℝ) = 0 := by simp
    rw [h0] at hle
    have habs : F 0 - Φ 0 ≤ |F 0 - Φ 0| := le_abs_self _
    have hneg : 2 * (m : ℝ) * α < -2 * R := by nlinarith
    linarith [abs_nonneg (F (Fin.last m) - Φ 0)]
  have hΦ_lt_right : ∀ α > R, Φ α < Φ 0 := by
    intro α hα
    have hle : Φ α ≤ F (Fin.last m) - α * (3 * ((Fin.last m : Fin (m + 1)) : ℝ) - 2 * (m : ℝ)) :=
      Finset.inf'_le _ (Finset.mem_univ (Fin.last m))
    have hlast : ((Fin.last m : Fin (m + 1)) : ℝ) = (m : ℝ) := by simp
    rw [hlast] at hle
    have habs : F (Fin.last m) - Φ 0 ≤ |F (Fin.last m) - Φ 0| := le_abs_self _
    have hpos : R < (m : ℝ) * α := by nlinarith
    linarith [abs_nonneg (F 0 - Φ 0)]
  have hIcc_ne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨αStar, hαStar_mem, hαStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne hΦ_cont.continuousOn
  have hglobal : ∀ α : ℝ, Φ α ≤ Φ αStar := by
    intro α
    by_cases hmem : α ∈ Set.Icc (-R) R
    · exact hαStar_max hmem
    · have h0le : Φ 0 ≤ Φ αStar := hαStar_max ⟨by linarith, by linarith⟩
      rcases lt_or_ge α (-R) with hlt | hge
      · exact (hΦ_lt_left α hlt).le.trans h0le
      · have hgt : R < α := by
          by_contra hle
          exact hmem ⟨hge, not_lt.mp hle⟩
        exact (hΦ_lt_right α hgt).le.trans h0le
  let M : ℝ := Φ αStar
  let G : Fin (m + 1) → ℝ := fun k ↦ F k - αStar * (3 * (k : ℝ) - 2 * (m : ℝ))
  have hGM : ∀ k : Fin (m + 1), M ≤ G k := fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)
  let Smin : Finset (Fin (m + 1)) := Finset.univ.filter (fun k ↦ G k = M)
  have hSmin_ne : Smin.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  have hnot_all_lt : ¬ ∀ k ∈ Smin, 3 * k.val < 2 * m := by
    intro hall
    let T := Sminᶜ
    have hδ_exists : ∃ δ > 0, ∀ j ∈ T, M < G j - δ * (3 * (j : ℝ) - 2 * (m : ℝ)) := by
      by_cases hT : T.Nonempty
      · let gap := T.inf' hT (fun j ↦ G j - M)
        have hgap_pos : 0 < gap := by
          rw [Finset.lt_inf'_iff]
          intro j hj
          have hnot : j ∉ Smin := Finset.mem_compl.mp hj
          have hne : G j ≠ M := fun heq ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
          exact sub_pos.mpr (lt_of_le_of_ne (hGM j) hne.symm)
        refine ⟨gap / (4 * (m : ℝ)), by positivity, fun j hj ↦ ?_⟩
        have hgap_le : gap ≤ G j - M := Finset.inf'_le _ hj
        have hjle : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
        have hbound : 3 * (j : ℝ) - 2 * (m : ℝ) ≤ (m : ℝ) := by linarith
        have hterm : gap / (4 * (m : ℝ)) * (3 * (j : ℝ) - 2 * (m : ℝ)) ≤ gap / 4 := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
          calc
            gap / (4 * (m : ℝ)) * (3 * (j : ℝ) - 2 * (m : ℝ))
                ≤ gap / (4 * (m : ℝ)) * (m : ℝ) := by gcongr
            _ = gap / 4 := by field_simp
        linarith
      · refine ⟨1, zero_lt_one, fun j hj ↦ (hT ⟨j, hj⟩).elim⟩
    obtain ⟨δ, hδpos, hδT⟩ := hδ_exists
    have hlt_all : ∀ k : Fin (m + 1), M < F k - (αStar + δ) * (3 * (k : ℝ) - 2 * (m : ℝ)) := by
      intro k
      have hrew : F k - (αStar + δ) * (3 * (k : ℝ) - 2 * (m : ℝ)) =
          G k - δ * (3 * (k : ℝ) - 2 * (m : ℝ)) := by ring
      rw [hrew]
      by_cases hk : k ∈ Smin
      · have hGk : G k = M := (Finset.mem_filter.mp hk).2
        have h3k : 3 * (k : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hall k hk
        rw [hGk]
        nlinarith
      · exact hδT k (Finset.mem_compl.mpr hk)
    have hΦgt : M < Φ (αStar + δ) := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact hlt_all k
    linarith [hglobal (αStar + δ)]
  have hnot_all_gt : ¬ ∀ k ∈ Smin, 2 * m < 3 * k.val := by
    intro hall
    let T := Sminᶜ
    have hδ_exists : ∃ δ > 0, ∀ j ∈ T, M < G j + δ * (3 * (j : ℝ) - 2 * (m : ℝ)) := by
      by_cases hT : T.Nonempty
      · let gap := T.inf' hT (fun j ↦ G j - M)
        have hgap_pos : 0 < gap := by
          rw [Finset.lt_inf'_iff]
          intro j hj
          have hnot : j ∉ Smin := Finset.mem_compl.mp hj
          have hne : G j ≠ M := fun heq ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
          exact sub_pos.mpr (lt_of_le_of_ne (hGM j) hne.symm)
        refine ⟨gap / (4 * (m : ℝ)), by positivity, fun j hj ↦ ?_⟩
        have hgap_le : gap ≤ G j - M := Finset.inf'_le _ hj
        have hbound : -(2 * (m : ℝ)) ≤ 3 * (j : ℝ) - 2 * (m : ℝ) := by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
          linarith
        have hterm : -(gap / 2) ≤ gap / (4 * (m : ℝ)) * (3 * (j : ℝ) - 2 * (m : ℝ)) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
          calc
            -(gap / 2) = gap / (4 * (m : ℝ)) * (-(2 * (m : ℝ))) := by field_simp; ring
            _ ≤ gap / (4 * (m : ℝ)) * (3 * (j : ℝ) - 2 * (m : ℝ)) := by gcongr
        linarith
      · refine ⟨1, zero_lt_one, fun j hj ↦ (hT ⟨j, hj⟩).elim⟩
    obtain ⟨δ, hδpos, hδT⟩ := hδ_exists
    have hlt_all : ∀ k : Fin (m + 1), M < F k - (αStar - δ) * (3 * (k : ℝ) - 2 * (m : ℝ)) := by
      intro k
      have hrew : F k - (αStar - δ) * (3 * (k : ℝ) - 2 * (m : ℝ)) =
          G k + δ * (3 * (k : ℝ) - 2 * (m : ℝ)) := by ring
      rw [hrew]
      by_cases hk : k ∈ Smin
      · have hGk : G k = M := (Finset.mem_filter.mp hk).2
        have h3k : 2 * (m : ℝ) < 3 * (k : ℝ) := by exact_mod_cast hall k hk
        rw [hGk]
        nlinarith
      · exact hδT k (Finset.mem_compl.mpr hk)
    have hΦgt : M < Φ (αStar - δ) := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact hlt_all k
    linarith [hglobal (αStar - δ)]
  have hM_nonneg : 0 ≤ M := by
    by_contra hM_lt
    push Not at hM_lt
    let h : Fin (m + 1) → ℝ := fun j ↦ f j - 2 * αStar * (3 * (j : ℝ) - (m : ℝ)) - M
    have hh_pos : ∀ a b c : Fin (m + 1), a.val + b.val + c.val = m → 0 < h a + h b + h c := by
      intro a b c habc
      have hsumR : (a : ℝ) + (b : ℝ) + (c : ℝ) = (m : ℝ) := by exact_mod_cast habc
      have hfabc : 0 ≤ f a + f b + f c := hf a b c habc
      have heq : h a + h b + h c = f a + f b + f c - 3 * M := by
        simp only [h]
        linear_combination -6 * αStar * hsumR
      linarith
    have hh_pref_eq : ∀ k : Fin (m + 1), ∑ j ∈ Finset.Iic k, h j = ((k : ℝ) + 1) * (G k - M) := by
      intro k
      calc
        ∑ j ∈ Finset.Iic k, h j
            = (∑ j ∈ Finset.Iic k, (f j - 2 * αStar * (3 * (j : ℝ) - (m : ℝ)))) -
                ∑ _j ∈ Finset.Iic k, M := Finset.sum_sub_distrib _ _
        _ = ((k : ℝ) + 1) * G k - ((k : ℝ) + 1) * M := by
              rw [sum_Iic_shift_eq f αStar k, Finset.sum_const, card_Iic_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
        _ = ((k : ℝ) + 1) * (G k - M) := by ring
    have hh_pref : ∀ k : Fin (m + 1), 0 ≤ ∑ j ∈ Finset.Iic k, h j := by
      intro k
      rw [hh_pref_eq k]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hGM k))
    have hcontra := not_exists_zero_prefixSum_of_pos_triple hm h hh_pos hh_pref
    by_cases heq : ∃ k ∈ Smin, 3 * k.val = 2 * m
    · obtain ⟨r, hrS, h3r⟩ := heq
      have hHr : ∑ j ∈ Finset.Iic r, h j = 0 := by
        rw [hh_pref_eq r, (Finset.mem_filter.mp hrS).2, sub_self, mul_zero]
      exact hcontra.1 ⟨r, h3r, hHr⟩
    · push Not at heq
      have hex_lt : ∃ r ∈ Smin, 3 * r.val < 2 * m := by
        by_contra hno
        push Not at hno
        exact hnot_all_gt fun k hk ↦ lt_of_le_of_ne (hno k hk) (Ne.symm (heq k hk))
      have hex_gt : ∃ s ∈ Smin, 2 * m < 3 * s.val := by
        by_contra hno
        push Not at hno
        exact hnot_all_lt fun k hk ↦ lt_of_le_of_ne (hno k hk) (heq k hk)
      obtain ⟨r, hrS, h3r⟩ := hex_lt
      obtain ⟨s, hsS, h3s⟩ := hex_gt
      have hHr : ∑ j ∈ Finset.Iic r, h j = 0 := by
        rw [hh_pref_eq r, (Finset.mem_filter.mp hrS).2, sub_self, mul_zero]
      have hHs : ∑ j ∈ Finset.Iic s, h j = 0 := by
        rw [hh_pref_eq s, (Finset.mem_filter.mp hsS).2, sub_self, mul_zero]
      exact hcontra.2 ⟨r, s, h3r, h3s, hHr, hHs⟩
  refine ⟨αStar, fun k ↦ ?_⟩
  rw [sum_Iic_shift_eq f αStar k]
  exact mul_nonneg (by positivity) (hM_nonneg.trans (hGM k))

/-! ### Discrete Pebody--Norin marginal existence theorem -/

private lemma sum_by_parts_range (μ g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), μ j * g j =
      (∑ k ∈ Finset.range n, (μ k - μ (k + 1)) * ∑ j ∈ Finset.range (k + 1), g j) +
        μ n * ∑ j ∈ Finset.range (n + 1), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j ↦ μ j * g j) (n + 1), ih,
      Finset.sum_range_succ (fun k ↦ (μ k - μ (k + 1)) * ∑ j ∈ Finset.range (k + 1), g j) n,
      Finset.sum_range_succ g (n + 1)]
    ring

private lemma sum_mul_nonneg_of_antitone_nonneg_prefixSum {m : ℕ} (μ g : Fin (m + 1) → ℝ)
    (hanti : Antitone μ) (hnonneg : ∀ j, 0 ≤ μ j)
    (hg : ∀ k : Fin (m + 1), 0 ≤ ∑ j ∈ Finset.Iic k, g j) :
    0 ≤ ∑ j : Fin (m + 1), μ j * g j := by
  let μN : ℕ → ℝ := fun j ↦ if hj : j ≤ m then μ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  let gN : ℕ → ℝ := fun j ↦ if hj : j ≤ m then g ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  have heq : ∑ j : Fin (m + 1), μ j * g j = ∑ j ∈ Finset.range (m + 1), μN j * gN j := by
    have hIic : (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) := by
      ext j
      simp [Fin.le_last]
    rw [hIic, sum_Iic_eq_sum_range (fun j ↦ μ j * g j) (Fin.last m)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [μN, gN, hjm]
  rw [heq, sum_by_parts_range μN gN m]
  have hGnonneg : ∀ k ≤ m, 0 ≤ ∑ j ∈ Finset.range (k + 1), gN j := by
    intro k hkm
    have hk : k < m + 1 := Nat.lt_succ_of_le hkm
    simpa [gN, sum_Iic_eq_sum_range g ⟨k, hk⟩] using hg ⟨k, hk⟩
  refine add_nonneg (Finset.sum_nonneg fun k hk ↦ ?_) ?_
  · have hkm : k < m := Finset.mem_range.mp hk
    have hdiff : 0 ≤ μN k - μN (k + 1) := by
      simp only [μN]
      split_ifs <;> try omega
      exact sub_nonneg.mpr (hanti (show (⟨k, by omega⟩ : Fin (m + 1)) ≤ ⟨k + 1, by omega⟩ by
        exact Fin.mk_le_mk.mpr (Nat.le_succ k)))
    exact mul_nonneg hdiff (hGnonneg k (le_of_lt hkm))
  · have hμm : 0 ≤ μN m := by
      simp only [μN]
      split_ifs <;> try omega
      exact hnonneg ⟨m, Nat.lt_succ_self m⟩
    exact mul_nonneg hμm (hGnonneg m (le_refl m))

private noncomputable def tripleMarginalVec {m : ℕ}
    (t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) : Fin (m + 1) → ℝ :=
  fun j ↦
    ((if t.1 = j then (1 : ℝ) else 0) +
      (if t.2.1 = j then (1 : ℝ) else 0) +
      (if t.2.2 = j then (1 : ℝ) else 0)) / 3

private lemma sum_mul_tripleMarginalVec {m : ℕ} (ℓ : Fin (m + 1) → ℝ)
    (t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :
    ∑ j : Fin (m + 1), tripleMarginalVec t j * ℓ j = (ℓ t.1 + ℓ t.2.1 + ℓ t.2.2) / 3 := by
  simp only [tripleMarginalVec]
  calc
    ∑ j : Fin (m + 1),
        (((if t.1 = j then (1 : ℝ) else 0) + (if t.2.1 = j then (1 : ℝ) else 0) +
          (if t.2.2 = j then (1 : ℝ) else 0)) / 3) * ℓ j
        = ((∑ j : Fin (m + 1), (if t.1 = j then (1 : ℝ) else 0) * ℓ j) +
            (∑ j : Fin (m + 1), (if t.2.1 = j then (1 : ℝ) else 0) * ℓ j) +
            (∑ j : Fin (m + 1), (if t.2.2 = j then (1 : ℝ) else 0) * ℓ j)) / 3 := by
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
    _ = (ℓ t.1 + ℓ t.2.1 + ℓ t.2.2) / 3 := by
          simp

/-- Discrete Pebody--Norin marginal existence theorem: every antitone probability distribution
$\mu$ on $\{0, \dots, m\}$ ($m \ge 1$) with mean $m / 3$ is the common marginal of a probability
distribution $\pi$ supported on triples $(a, b, c) \in \{0, \dots, m\}^3$ with $a + b + c = m$. -/
theorem exists_tripleDist_of_antitone {m : ℕ} (hm : 1 ≤ m) (μ : Fin (m + 1) → ℝ)
    (hanti : Antitone μ) (hnonneg : ∀ j, 0 ≤ μ j) (hsum : ∑ j : Fin (m + 1), μ j = 1)
    (hmean : ∑ j : Fin (m + 1), (j : ℝ) * μ j = (m : ℝ) / 3) :
    ∃ π : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → ℝ,
      (∀ t, 0 ≤ π t) ∧
      (∀ a b c : Fin (m + 1), a.val + b.val + c.val ≠ m → π (a, b, c) = 0) ∧
      (∑ t, π t = 1) ∧
      (∀ j, ∑ b, ∑ c, π (j, b, c) = μ j) ∧
      (∀ j, ∑ a, ∑ c, π (a, j, c) = μ j) ∧
      (∀ j, ∑ a, ∑ b, π (a, b, j) = μ j) := by
  classical
  let T : Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter (fun t ↦ t.1.val + t.2.1.val + t.2.2.val = m)
  let S : Set (Fin (m + 1) → ℝ) := tripleMarginalVec '' (T : Set _)
  let K : Set (Fin (m + 1) → ℝ) := convexHull ℝ S
  have hS_fin : S.Finite := (T.finite_toSet).image tripleMarginalVec
  have hK_closed : IsClosed K := (hS_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hK_conv : Convex ℝ K := convex_convexHull ℝ S
  have hμ_mem : μ ∈ K := by
    by_contra hμ_not
    obtain ⟨L, u, hLu, hL_gt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hμ_not
    let ℓ : Fin (m + 1) → ℝ := fun j ↦ L (Pi.single j 1)
    have hL_eval : ∀ w : Fin (m + 1) → ℝ, L w = ∑ j : Fin (m + 1), w j * ℓ j := by
      intro w
      have hw : w = ∑ j : Fin (m + 1), w j • Pi.single j (1 : ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, smul_eq_mul, ℓ]
    let f : Fin (m + 1) → ℝ := fun j ↦ ℓ j - u
    have hf_nonneg : ∀ a b c : Fin (m + 1), a.val + b.val + c.val = m → 0 ≤ f a + f b + f c := by
      intro a b c habc
      have htT : (a, b, c) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, habc⟩
      have hvK : tripleMarginalVec (a, b, c) ∈ K :=
        subset_convexHull ℝ S ⟨(a, b, c), htT, rfl⟩
      have hgt : u < L (tripleMarginalVec (a, b, c)) := hL_gt _ hvK
      rw [hL_eval, sum_mul_tripleMarginalVec] at hgt
      simp only [f]
      linarith
    obtain ⟨α, hα⟩ := exists_nonneg_prefixSum_shift hm f hf_nonneg
    let g : Fin (m + 1) → ℝ := fun j ↦ f j - 2 * α * (3 * (j : ℝ) - (m : ℝ))
    have hfg : ∑ j : Fin (m + 1), μ j * f j = ∑ j : Fin (m + 1), μ j * g j := by
      have hzero : ∑ j : Fin (m + 1), μ j * (2 * α * (3 * (j : ℝ) - (m : ℝ))) = 0 := by
        calc
          ∑ j : Fin (m + 1), μ j * (2 * α * (3 * (j : ℝ) - (m : ℝ)))
              = 6 * α * (∑ j : Fin (m + 1), (j : ℝ) * μ j) -
                  2 * α * (m : ℝ) * (∑ j : Fin (m + 1), μ j) := by
                simp_rw [show ∀ j : Fin (m + 1),
                    μ j * (2 * α * (3 * (j : ℝ) - (m : ℝ))) =
                      6 * α * ((j : ℝ) * μ j) - 2 * α * (m : ℝ) * μ j by intro j; ring]
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 6 * α * ((m : ℝ) / 3) - 2 * α * (m : ℝ) * 1 := by rw [hmean, hsum]
          _ = 0 := by ring
      calc
        ∑ j : Fin (m + 1), μ j * f j
            = (∑ j : Fin (m + 1), μ j * g j) +
                ∑ j : Fin (m + 1), μ j * (2 * α * (3 * (j : ℝ) - (m : ℝ))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [g]
              ring
        _ = ∑ j : Fin (m + 1), μ j * g j := by rw [hzero, add_zero]
    have hge : 0 ≤ ∑ j : Fin (m + 1), μ j * f j := by
      rw [hfg]
      exact sum_mul_nonneg_of_antitone_nonneg_prefixSum μ g hanti hnonneg hα
    have hlt : ∑ j : Fin (m + 1), μ j * f j < 0 := by
      have heval : ∑ j : Fin (m + 1), μ j * f j = L μ - u := by
        rw [hL_eval μ]
        simp_rw [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      linarith
    linarith
  -- Express `μ ∈ convexHull ℝ (tripleMarginalVec '' T)` as a convex combination indexed by `T`
  rw [show K = convexHull ℝ (tripleMarginalVec '' (T : Set _)) from rfl,
    convexHull_eq] at hμ_mem
  obtain ⟨ι, s, c, z, hc_nonneg, hc_sum, hz_mem, hμ_eq⟩ := hμ_mem
  have hpick : ∀ i ∈ s, ∃ t ∈ T, tripleMarginalVec t = z i := fun i hi ↦ hz_mem i hi
  choose tOf htOf_mem htOf_eq using hpick
  let w : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → ℝ := fun t ↦
    ∑ i ∈ s.attach.filter (fun i ↦ tOf i.1 i.2 = t), c i.1
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ hc_nonneg i.1 i.2
  have hw_supp : ∀ t, t ∉ T → w t = 0 := by
    intro t ht
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have heq : tOf i.1 i.2 = t := (Finset.mem_filter.mp hi).2
    exact (ht (heq ▸ htOf_mem i.1 i.2)).elim
  have hw_sum : ∑ t, w t = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := s.attach) (t := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1))))
      (g := fun i ↦ tOf i.1 i.2) (f := fun i ↦ c i.1) (fun _ _ ↦ Finset.mem_univ _)
    have hsum_attach : ∑ i ∈ s.attach, c i.1 = ∑ i ∈ s, c i := Finset.sum_attach s c
    calc
      ∑ t, w t = ∑ i ∈ s.attach, c i.1 := hfib
      _ = ∑ i ∈ s, c i := hsum_attach
      _ = 1 := hc_sum
  have hw_vec : ∑ t, w t • tripleMarginalVec t = μ := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := s.attach) (t := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1))))
      (g := fun i ↦ tOf i.1 i.2) (f := fun i ↦ c i.1 • z i.1) (fun _ _ ↦ Finset.mem_univ _)
    have hcenter : s.centerMass c z = ∑ i ∈ s, c i • z i := by
      simp [Finset.centerMass, hc_sum]
    have hsum_attach : ∑ i ∈ s.attach, c i.1 • z i.1 = ∑ i ∈ s, c i • z i :=
      Finset.sum_attach s (fun i ↦ c i • z i)
    rw [← hμ_eq, hcenter, ← hsum_attach, ← hfib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have heq : tOf i.1 i.2 = t := (Finset.mem_filter.mp hi).2
    rw [← htOf_eq i.1 i.2, heq]
  -- Symmetrize `w` over the 6 permutations of `(a, b, c)`
  let π : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → ℝ := fun ⟨a, b, c⟩ ↦
    (w (a, b, c) + w (a, c, b) + w (b, a, c) + w (b, c, a) + w (c, a, b) + w (c, b, a)) / 6
  have hπ_nonneg : ∀ t, 0 ≤ π t := by
    rintro ⟨a, b, c⟩
    have := hw_nonneg (a, b, c); have := hw_nonneg (a, c, b); have := hw_nonneg (b, a, c)
    have := hw_nonneg (b, c, a); have := hw_nonneg (c, a, b); have := hw_nonneg (c, b, a)
    simp only [π]
    linarith
  have hπ_supp : ∀ a b c : Fin (m + 1), a.val + b.val + c.val ≠ m → π (a, b, c) = 0 := by
    intro a b c hne
    have h1 : (a, b, c) ∉ T := by simp [T]; omega
    have h2 : (a, c, b) ∉ T := by simp [T]; omega
    have h3 : (b, a, c) ∉ T := by simp [T]; omega
    have h4 : (b, c, a) ∉ T := by simp [T]; omega
    have h5 : (c, a, b) ∉ T := by simp [T]; omega
    have h6 : (c, b, a) ∉ T := by simp [T]; omega
    simp [π, hw_supp _ h1, hw_supp _ h2, hw_supp _ h3, hw_supp _ h4, hw_supp _ h5, hw_supp _ h6]
  have hπ_marg1 : ∀ j, ∑ b, ∑ c, π (j, b, c) = μ j := by
    intro j
    have hμj := congrFun hw_vec j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tripleMarginalVec] at hμj
    have h1 : ∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        w t * (if t.1 = j then (1 : ℝ) else 0) = ∑ b, ∑ c, w (j, b, c) := by
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun a _ ↦ Fintype.sum_prod_type _)]
      simp
    have h2 : ∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        w t * (if t.2.1 = j then (1 : ℝ) else 0) = ∑ b, ∑ c, w (b, j, c) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_prod_type]
      simp
    have h3 : ∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        w t * (if t.2.2 = j then (1 : ℝ) else 0) = ∑ b, ∑ c, w (b, c, j) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp
    have hμj' : ((∑ b, ∑ c, w (j, b, c)) + (∑ b, ∑ c, w (b, j, c)) +
        (∑ b, ∑ c, w (b, c, j))) / 3 = μ j := by
      rw [← h1, ← h2, ← h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      convert hμj using 2 with t
      ring
    have hs1 : ∑ b, ∑ c, w (j, c, b) = ∑ b, ∑ c, w (j, b, c) := Finset.sum_comm
    have hs2 : ∑ b, ∑ c, w (c, j, b) = ∑ b, ∑ c, w (b, j, c) := Finset.sum_comm
    have hs3 : ∑ b, ∑ c, w (c, b, j) = ∑ b, ∑ c, w (b, c, j) := Finset.sum_comm
    calc
      ∑ b, ∑ c, π (j, b, c)
          = ((∑ b, ∑ c, w (j, b, c)) + (∑ b, ∑ c, w (j, c, b)) + (∑ b, ∑ c, w (b, j, c)) +
              (∑ b, ∑ c, w (b, c, j)) + (∑ b, ∑ c, w (c, j, b)) + (∑ b, ∑ c, w (c, b, j))) / 6 := by
            simp only [π, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = ((∑ b, ∑ c, w (j, b, c)) + (∑ b, ∑ c, w (b, j, c)) + (∑ b, ∑ c, w (b, c, j))) / 3 := by
            rw [hs1, hs2, hs3]
            ring
      _ = μ j := hμj'
  have hπ_sum : ∑ t, π t = 1 := by
    calc
      ∑ t, π t = ∑ j, ∑ b, ∑ c, π (j, b, c) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ ↦ Fintype.sum_prod_type _
      _ = ∑ j, μ j := Finset.sum_congr rfl fun j _ ↦ hπ_marg1 j
      _ = 1 := hsum
  have hπ_marg2 : ∀ j, ∑ a, ∑ c, π (a, j, c) = μ j := by
    intro j
    have hsym : ∀ a c, π (a, j, c) = π (j, a, c) := fun a c ↦ by simp only [π]; ring
    simp_rw [hsym]
    exact hπ_marg1 j
  have hπ_marg3 : ∀ j, ∑ a, ∑ b, π (a, b, j) = μ j := by
    intro j
    have hsym : ∀ a b, π (a, b, j) = π (j, a, b) := fun a b ↦ by simp only [π]; ring
    simp_rw [hsym]
    exact hπ_marg1 j
  exact ⟨π, hπ_nonneg, hπ_supp, hπ_sum, hπ_marg1, hπ_marg2, hπ_marg3⟩

/-! ### Maximum-entropy Gibbs distribution for the cap-set exponent -/

/-- Maximum-entropy triple distribution for the prime cap-set exponent: for every integer $p \ge 2$,
there exist a probability distribution $\mu$ on $\{0, \dots, p - 1\}$ and a probability
distribution $\pi$ on $\{0, \dots, p - 1\}^3$ supported on $a + b + c = p - 1$ whose three
marginals all equal $\mu$ and whose Shannon entropy equals $\log \alpha_p$. -/
theorem exists_maxEntropy_tripleDist {p : ℕ} (hp : 2 ≤ p) :
    ∃ (μ : Fin p → ℝ) (π : Fin p × Fin p × Fin p → ℝ),
      (∀ j, 0 ≤ μ j) ∧
      (∑ j, μ j = 1) ∧
      (∀ t, 0 ≤ π t) ∧
      (∀ a b c : Fin p, a.val + b.val + c.val ≠ p - 1 → π (a, b, c) = 0) ∧
      (∑ t, π t = 1) ∧
      (∀ j, ∑ b, ∑ c, π (j, b, c) = μ j) ∧
      (∀ j, ∑ a, ∑ c, π (a, j, c) = μ j) ∧
      (∀ j, ∑ a, ∑ b, π (a, b, j) = μ j) ∧
      (-∑ j : Fin p, μ j * Real.log (μ j) = Real.log (ZMod.alphaCapSet p)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hm : 1 ≤ m := by omega
  let P : ℝ → ℝ := fun x ↦ ∑ j : Fin (m + 1), (3 * (j : ℝ) - (m : ℝ)) * x ^ (j : ℕ)
  have hP_cont : Continuous P := by fun_prop
  have hP0 : P 0 = -(m : ℝ) := by
    simp only [P]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro j _ hj
      have hjne : j.val ≠ 0 := Fin.val_ne_of_ne hj
      rw [zero_pow hjne, mul_zero]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  have hP1 : P 1 = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    have hsum_val : ∑ j : Fin (m + 1), (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have h := sum_Iic_val (Fin.last m)
      have hIic : (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) := by
        ext j; simp [Fin.le_last]
      rw [hIic, h]
      simp
    simp only [P, one_pow, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_val, Nat.cast_add, Nat.cast_one]
    ring
  have hP0_lt : P 0 < 0 := by
    rw [hP0]
    have : (0 : ℝ) < (m : ℝ) := by positivity
    linarith
  have hP1_gt : 0 < P 1 := by
    rw [hP1]
    positivity
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P 0) (P 1) := ⟨le_of_lt hP0_lt, le_of_lt hP1_gt⟩
  obtain ⟨xStar, hxStar_Icc, hxStar_root⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hP_cont.continuousOn h0_mem
  have hxStar_pos : 0 < xStar := lt_of_le_of_ne hxStar_Icc.1 (by
    intro heq; rw [← heq] at hxStar_root; linarith)
  have hxStar_lt : xStar < 1 := lt_of_le_of_ne hxStar_Icc.2 (by
    intro heq; rw [heq] at hxStar_root; linarith)
  have hxStar_Ioo : xStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxStar_pos, hxStar_lt⟩
  let Z : ℝ → ℝ := fun x ↦ ∑ j : Fin (m + 1), x ^ (j : ℕ)
  have hZ_eq_range : ∀ x : ℝ, Z x = ∑ j ∈ Finset.range (m + 1), x ^ j := fun x ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j) (m + 1)
  have hZ_pos : ∀ x > 0, 0 < Z x := fun x hx ↦
    Finset.sum_pos (fun j _ ↦ pow_pos hx (j : ℕ)) Finset.univ_nonempty
  let μ : Fin (m + 1) → ℝ := fun j ↦ xStar ^ (j : ℕ) / Z xStar
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ div_pos (pow_pos hxStar_pos _) (hZ_pos xStar hxStar_pos)
  have hμ_nonneg : ∀ j, 0 ≤ μ j := fun j ↦ le_of_lt (hμ_pos j)
  have hμ_anti : Antitone μ := fun i j hij ↦
    div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (le_of_lt hxStar_pos) (le_of_lt hxStar_lt) hij)
      (le_of_lt (hZ_pos xStar hxStar_pos))
  have hμ_sum : ∑ j, μ j = 1 := by
    simp only [μ, ← Finset.sum_div]
    exact div_self (ne_of_gt (hZ_pos xStar hxStar_pos))
  have hμ_mean : ∑ j : Fin (m + 1), (j : ℝ) * μ j = (m : ℝ) / 3 := by
    have hZne : Z xStar ≠ 0 := ne_of_gt (hZ_pos xStar hxStar_pos)
    have hroot : 3 * (∑ j : Fin (m + 1), (j : ℝ) * xStar ^ (j : ℕ)) = (m : ℝ) * Z xStar := by
      have hexp : P xStar =
          3 * (∑ j : Fin (m + 1), (j : ℝ) * xStar ^ (j : ℕ)) - (m : ℝ) * Z xStar := by
        simp only [P, Z]
        simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hmul : ∑ j : Fin (m + 1), (j : ℝ) * μ j =
        (∑ j : Fin (m + 1), (j : ℝ) * xStar ^ (j : ℕ)) / Z xStar := by
      simp only [μ, ← mul_div_assoc, ← Finset.sum_div]
    rw [hmul, div_eq_iff hZne]
    linarith
  obtain ⟨π, hπ_nonneg, hπ_supp, hπ_sum, hπ_m1, hπ_m2, hπ_m3⟩ :=
    exists_tripleDist_of_antitone hm μ hμ_anti hμ_nonneg hμ_sum hμ_mean
  -- Cross-entropy formula for any exponential family parameter `x ∈ (0, 1)`
  have hcross : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      -∑ j : Fin (m + 1), μ j * Real.log (x ^ (j : ℕ) / Z x) =
        Real.log (x ^ (-(((m + 1 : ℕ) : ℝ) - 1) / 3) * ∑ j ∈ Finset.range (m + 1), x ^ j) := by
    intro x hx
    have hZx : 0 < Z x := hZ_pos x hx.1
    have hlog_q : ∀ j : Fin (m + 1),
        Real.log (x ^ (j : ℕ) / Z x) = (j : ℝ) * Real.log x - Real.log (Z x) := by
      intro j
      rw [Real.log_div (ne_of_gt (pow_pos hx.1 _)) (ne_of_gt hZx), Real.log_pow]
    have hLHS : -∑ j : Fin (m + 1), μ j * Real.log (x ^ (j : ℕ) / Z x) =
        -((m : ℝ) / 3) * Real.log x + Real.log (Z x) := by
      simp_rw [hlog_q, mul_sub, Finset.sum_sub_distrib]
      have hterm1 : ∑ j : Fin (m + 1), μ j * ((j : ℝ) * Real.log x) =
          ((m : ℝ) / 3) * Real.log x := by
        calc
          ∑ j : Fin (m + 1), μ j * ((j : ℝ) * Real.log x)
              = (∑ j : Fin (m + 1), (j : ℝ) * μ j) * Real.log x := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ((m : ℝ) / 3) * Real.log x := by rw [hμ_mean]
      have hterm2 : ∑ j : Fin (m + 1), μ j * Real.log (Z x) = Real.log (Z x) := by
        rw [← Finset.sum_mul, hμ_sum, one_mul]
      rw [hterm1, hterm2]
      ring
    rw [hLHS, ← hZ_eq_range x]
    have hexp : -(((m + 1 : ℕ) : ℝ) - 1) / 3 = -((m : ℝ) / 3) := by
      push_cast
      ring
    rw [hexp, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hx.1 _)) (ne_of_gt hZx),
      Real.log_rpow hx.1]
  have hH_ge : Real.log (ZMod.alphaCapSet (m + 1)) ≤ -∑ j : Fin (m + 1), μ j * Real.log (μ j) := by
    rw [hcross xStar hxStar_Ioo]
    exact Real.log_le_log (ZMod.alphaCapSet_pos hp) (ZMod.alphaCapSet_le_of_mem_Ioo hxStar_Ioo)
  have hH_le : -∑ j : Fin (m + 1), μ j * Real.log (μ j) ≤ Real.log (ZMod.alphaCapSet (m + 1)) := by
    let H : ℝ := -∑ j : Fin (m + 1), μ j * Real.log (μ j)
    have hexp_le : Real.exp H ≤ ZMod.alphaCapSet (m + 1) := by
      rw [ZMod.alphaCapSet_def]
      refine le_csInf ⟨_, ⟨(1 : ℝ) / 2, by norm_num, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hobj_pos :
          0 < x ^ (-(((m + 1 : ℕ) : ℝ) - 1) / 3) * ∑ j ∈ Finset.range (m + 1), x ^ j := by
        rw [← hZ_eq_range x]
        exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (hZ_pos x hx.1)
      have hgibbs : H ≤ -∑ j : Fin (m + 1), μ j * Real.log (x ^ (j : ℕ) / Z x) := by
        let q : Fin (m + 1) → ℝ := fun j ↦ x ^ (j : ℕ) / Z x
        have hq_pos : ∀ j, 0 < q j := fun j ↦ div_pos (pow_pos hx.1 _) (hZ_pos x hx.1)
        have hq_sum : ∑ j, q j = 1 := by
          simp only [q, ← Finset.sum_div]
          exact div_self (ne_of_gt (hZ_pos x hx.1))
        have hkl : ∑ j : Fin (m + 1), μ j * Real.log (q j / μ j) ≤ 0 := by
          calc
            ∑ j : Fin (m + 1), μ j * Real.log (q j / μ j)
                ≤ ∑ j : Fin (m + 1), μ j * (q j / μ j - 1) := by
                  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                    (Real.log_le_sub_one_of_pos (div_pos (hq_pos j) (hμ_pos j))) (hμ_nonneg j)
            _ = ∑ j : Fin (m + 1), (q j - μ j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  field_simp [ne_of_gt (hμ_pos j)]
            _ = (∑ j, q j) - (∑ j, μ j) := Finset.sum_sub_distrib _ _
            _ = 0 := by rw [hq_sum, hμ_sum, sub_self]
        have hkl_eq : ∑ j : Fin (m + 1), μ j * Real.log (q j / μ j) =
            (∑ j : Fin (m + 1), μ j * Real.log (q j)) -
              (∑ j : Fin (m + 1), μ j * Real.log (μ j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.log_div (ne_of_gt (hq_pos j)) (ne_of_gt (hμ_pos j)), mul_sub]
        simp only [H]
        linarith
      rw [hcross x hx] at hgibbs
      calc
        Real.exp H ≤ Real.exp (Real.log (x ^ (-(((m + 1 : ℕ) : ℝ) - 1) / 3) *
            ∑ j ∈ Finset.range (m + 1), x ^ j)) := Real.exp_le_exp.mpr hgibbs
        _ = x ^ (-(((m + 1 : ℕ) : ℝ) - 1) / 3) * ∑ j ∈ Finset.range (m + 1), x ^ j :=
            Real.exp_log hobj_pos
    calc
      H = Real.log (Real.exp H) := (Real.log_exp H).symm
      _ ≤ Real.log (ZMod.alphaCapSet (m + 1)) := Real.log_le_log (Real.exp_pos H) hexp_le
  exact ⟨μ, π, hμ_nonneg, hμ_sum, hπ_nonneg, hπ_supp, hπ_sum, hπ_m1, hπ_m2, hπ_m3,
    le_antisymm hH_le hH_ge⟩

end PaperLib.Combinatorics.Additive.TricoloredSumFree

end
