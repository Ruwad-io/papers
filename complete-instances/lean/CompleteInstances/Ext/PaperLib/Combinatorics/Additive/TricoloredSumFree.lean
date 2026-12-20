-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/TricoloredSumFree.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.SliceRank

import Mathlib.Tactic.Linarith
import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.TricoloredSumFree.HashConstruction
import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.TricoloredSumFree.MaxEntropyTriple

/-!
# Tricolored Sum-Free Lower Bounds in Finite Vector Spaces

This module proves the Kleinberg–Sawin–Speyer–Pebody–Norin exponential lower bound for
tricolored sum-free families in `Fin n → ZMod p` (Kleinberg, Sawin, and Speyer 2018; Pebody 2018;
Norin 2019), alongside base cases and exponent-sharpness theorems.

1. **Large-`ε` and `n = 1` base cases**: when `1 - ZMod.capSetExponent p ≤ ε`, the singleton
   family `m = 1` (`ZMod.tricolored_sumFree_singleton_zero`) already satisfies
   `(p : ℝ) ^ ((1 - capSetExponent p - ε) * n) ≤ 1` for every `n : ℕ`; moreover, for `n = 1` and
   every `p ≥ 3`, an explicit `2`-element tricolored sum-free family exists in `Fin 1 → ZMod p`.
2. **Upper-bound and `𝔽₂¹` sharpness**: for every prime `p`, `n ≥ 1`, and `ε > 0`, no tricolored
   sum-free family in `Fin n → ZMod p` can reach size
   `p ^ ((1 - ZMod.capSetExponent p + ε) * n)` (via slice-rank upper bounds in `SliceRank`), and
   in `Fin 1 → ZMod 2` no `2`-element tricolored sum-free family exists.
3. **Kleinberg–Sawin–Speyer–Pebody–Norin lower bound**: for every prime `p` and every `ε > 0`,
   there exists `N₀ : ℕ` such that for all `n ≥ N₀`, there exists a tricolored sum-free family in
   `Fin n → ZMod p` of cardinality at least `p ^ ((1 - ZMod.capSetExponent p - ε) * n)`, proved
   by combining the discrete Pebody–Norin maximum-entropy triple distribution
   (`MaxEntropyTriple`) with the Behrend-hashed Kleinberg–Sawin–Speyer construction
   (`HashConstruction`).

## Main results

* `PaperLib.ZMod.exists_tricolored_sumFree_of_one_sub_le`: base case when
  `1 - ZMod.capSetExponent p ≤ ε`.
* `PaperLib.ZMod.exists_tricolored_sumFree_dim_one`: explicit `2`-element tricolored sum-free
  family in `Fin 1 → ZMod p` for `3 ≤ p`.
* `PaperLib.ZMod.not_exists_tricolored_sumFree_above_exponent` and
  `PaperLib.ZMod.not_exists_tricolored_sumFree_zmod2_dim1`: slice-rank exponent sharpness and
  `𝔽₂¹` obstruction.
* `PaperLib.ZMod.exists_tricolored_sumFree_ge_rpow`: Kleinberg–Sawin–Speyer–Pebody–Norin
  tricolored sum-free lower bound.

## References

* R. Kleinberg, W. F. Sawin, and D. E. Speyer, "The growth rate of tri-colored sum-free sets",
  *Discrete Anal.* (2018), paper 12, 10 pp.
* L. Pebody, "Proof of a conjecture of Kleinberg–Sawin–Speyer", *Discrete Anal.* (2018), paper
  13, 7 pp.
* S. Norin, "A distribution on triples with maximum entropy marginal", *Forum Math. Sigma* **7**
  (2019), e46.
-/

public section

open ZMod

namespace PaperLib.ZMod

section BaseCasesAndSharpness

/-- **Large-`ε` base case**: whenever `p` is prime and `1 - capSetExponent p ≤ ε`,
the singleton triple `(0, 0, 0)` gives a tricolored sum-free family of size `1` satisfying
`p ^ ((1 - capSetExponent p - ε) * n) ≤ 1` for every `n : ℕ`. -/
theorem exists_tricolored_sumFree_of_one_sub_le {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (hε : 1 - capSetExponent p ≤ ε) (n : ℕ) :
    ∃ (m : ℕ) (x y z : Fin m → Fin n → ZMod p),
      (∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
      (p : ℝ) ^ ((1 - capSetExponent p - ε) * (n : ℝ)) ≤ (m : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hexp : (1 - capSetExponent p - ε) * (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)
  refine ⟨1, 0, 0, 0, tricolored_sumFree_singleton_zero p n, ?_⟩
  simpa using Real.rpow_le_one_of_one_le_of_nonpos hp1 hexp

/-- **Dimension `n = 1` construction for `p ≥ 3`**: for every `p ≥ 3`, the vectors
`x = ![0, 1]`, `y = ![0, 1]`, and `z = ![0, -2]` in `Fin 1 → ZMod p` form a `2`-element
tricolored sum-free family. -/
theorem exists_tricolored_sumFree_dim_one {p : ℕ} (hp : 3 ≤ p) :
    ∃ (x y z : Fin 2 → Fin 1 → ZMod p),
      ∀ i j k : Fin 2, x i + y j + z k = 0 ↔ i = j ∧ j = k := by
  have : NeZero p := ⟨by omega⟩
  have h1 : (1 : ZMod p) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have hv2 : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    rw [hv2, ZMod.val_zero] at hval
    omega
  let x : Fin 2 → Fin 1 → ZMod p := fun i _ ↦ if i = 0 then 0 else 1
  let y : Fin 2 → Fin 1 → ZMod p := fun i _ ↦ if i = 0 then 0 else 1
  let z : Fin 2 → Fin 1 → ZMod p := fun i _ ↦ if i = 0 then 0 else -2
  refine ⟨x, y, z, fun i j k ↦ ?_⟩
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0
  · simp only [hi, hj, hk, and_self, iff_true]
    ext _; simp [x, y, z]
  · constructor
    · intro h
      exfalso; apply h2
      have h0 := congrFun h 0
      simp only [x, y, z, hi, hj, hk, ↓reduceIte, Pi.add_apply, Pi.zero_apply,
        zero_add] at h0
      linear_combination -h0
    · rintro ⟨_, hjk⟩; exact False.elim (hk (hj ▸ hjk.symm))
  · constructor
    · intro h
      exfalso; apply h1
      have h0 := congrFun h 0
      simp only [x, y, z, hi, hj, hk, ↓reduceIte, Pi.add_apply, Pi.zero_apply,
        zero_add, add_zero] at h0
      exact h0
    · rintro ⟨hij, _⟩; exact False.elim (hj (hi ▸ hij.symm))
  · constructor
    · intro h
      exfalso; apply h1
      have h0 := congrFun h 0
      simp only [x, y, z, hi, hj, hk, ↓reduceIte, Pi.add_apply, Pi.zero_apply,
        zero_add] at h0
      linear_combination -h0
    · rintro ⟨hij, _⟩; exact False.elim (hj (hi ▸ hij.symm))
  · constructor
    · intro h
      exfalso; apply h1
      have h0 := congrFun h 0
      simp only [x, y, z, hi, hj, hk, ↓reduceIte, Pi.add_apply, Pi.zero_apply,
        add_zero] at h0
      exact h0
    · rintro ⟨hij, _⟩; exact False.elim (hi (hj ▸ hij))
  · constructor
    · intro h
      exfalso; apply h1
      have h0 := congrFun h 0
      simp only [x, y, z, hi, hj, hk, ↓reduceIte, Pi.add_apply, Pi.zero_apply,
        add_zero] at h0
      linear_combination -h0
    · rintro ⟨hij, _⟩; exact False.elim (hi (hj ▸ hij))
  · constructor
    · intro h
      exfalso; apply h2
      have h0 := congrFun h 0
      simp only [x, y, z, hi, hj, hk, ↓reduceIte, Pi.add_apply, Pi.zero_apply,
        add_zero] at h0
      linear_combination h0
    · rintro ⟨_, hjk⟩; exact False.elim (hj (hk ▸ hjk))
  · have hi1 : i = 1 := Fin.ext (by omega)
    have hj1 : j = 1 := Fin.ext (by omega)
    have hk1 : k = 1 := Fin.ext (by omega)
    simp only [hi1, hj1, hk1, and_self, iff_true]
    ext _; simp [x, y, z]; ring

/-- **Matching slice-rank upper sharpness**: for every prime `p`, `n ≥ 1`, and `ε > 0`, no
tricolored sum-free family in `Fin n → ZMod p` can reach size
`p ^ ((1 - ZMod.capSetExponent p + ε) * n)`. -/
theorem not_exists_tricolored_sumFree_above_exponent {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ (m : ℕ) (x y z : Fin m → Fin n → ZMod p),
      (∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
        (p : ℝ) ^ ((1 - capSetExponent p + ε) * (n : ℝ)) ≤ (m : ℝ) :=
  not_exists_tricolored_sumFree_ge_rpow_add hp hn hε

/-- **Exact `𝔽₂¹` upper bound**: there is no `2`-element tricolored sum-free family in
`Fin 1 → ZMod 2`. -/
theorem not_exists_tricolored_sumFree_zmod2_dim1 :
    ¬ ∃ (x y z : Fin 2 → Fin 1 → ZMod 2),
      ∀ i j k : Fin 2, x i + y j + z k = 0 ↔ i = j ∧ j = k := by
  decide

end BaseCasesAndSharpness

section TricoloredSumFreeLowerBound

/-- **Kleinberg–Sawin–Speyer–Pebody–Norin Tricolored Sum-Free Lower Bound** (R. Kleinberg,
W. F. Sawin, and D. E. Speyer, "The growth rate of tri-colored sum-free sets",
*Discrete Anal.* (2018), paper 12, 10 pp.; L. Pebody, "Proof of a conjecture of
Kleinberg–Sawin–Speyer", *Discrete Anal.* (2018), paper 13, 7 pp.; S. Norin, "A distribution on
triples with maximum entropy marginal", *Forum Math. Sigma* **7** (2019), e46): for every prime
`p` and every `ε > 0`, there exists `N₀ : ℕ` such that for every `n ≥ N₀`, there exist `m : ℕ`
and triples `(x i, y i, z i)` in `Fin n → ZMod p` (`i : Fin m`) satisfying
`x i + y j + z k = 0 ↔ i = j ∧ j = k` and
`(p : ℝ) ^ ((1 - ZMod.capSetExponent p - ε) * (n : ℝ)) ≤ (m : ℝ)`. -/
theorem exists_tricolored_sumFree_ge_rpow {p : ℕ} [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∃ (m : ℕ) (x y z : Fin m → Fin n → ZMod p),
        (∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
        (p : ℝ) ^ ((1 - capSetExponent p - ε) * (n : ℝ)) ≤ (m : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  obtain ⟨μ, π, _, _, hπ_nonneg, hπ_supp, hπ_sum, hπ_m1, hπ_m2, hπ_m3, hH⟩ :=
    PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_maxEntropy_tripleDist hp2
  have hδ : 0 < ε * Real.log (p : ℝ) := mul_pos hε hlogp
  obtain ⟨N₀, hN₀⟩ :=
    PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_tricolored_sumFree_of_tripleDist
      hπ_nonneg hπ_supp hπ_sum hπ_m1 hπ_m2 hπ_m3 hδ
  refine ⟨N₀, fun {n} hn ↦ ?_⟩
  obtain ⟨m, x, y, z, htsf, hm⟩ := hN₀ hn
  refine ⟨m, x, y, z, htsf, ?_⟩
  have hlog_alpha : Real.log (alphaCapSet p) = (1 - capSetExponent p) * Real.log (p : ℝ) := by
    rw [capSetExponent_def]
    have hlogp_ne : Real.log (p : ℝ) ≠ 0 := hlogp.ne'
    have h1 : 1 - (1 - Real.log (alphaCapSet p) / Real.log (p : ℝ)) =
        Real.log (alphaCapSet p) / Real.log (p : ℝ) := by ring
    rw [h1, div_mul_cancel₀ _ hlogp_ne]
  have hexp_eq :
      (p : ℝ) ^ ((1 - capSetExponent p - ε) * (n : ℝ)) =
        Real.exp ((PaperLib.Combinatorics.Additive.TricoloredSumFree.shannonEntropy μ -
          ε * Real.log (p : ℝ)) * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hp_pos]
    congr 1
    change Real.log (p : ℝ) * ((1 - capSetExponent p - ε) * (n : ℝ)) =
      ((-∑ j : Fin p, μ j * Real.log (μ j)) - ε * Real.log (p : ℝ)) * (n : ℝ)
    rw [hH, hlog_alpha]
    ring
  rw [hexp_eq]
  exact hm

end TricoloredSumFreeLowerBound

end PaperLib.ZMod
