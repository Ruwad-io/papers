/-
# Part II — empty blocks and coordinate bases

Section on dimension bounds of Part II of the paper (`paper/main.tex`).

Formalised statements (complete proofs, no gap, no added axiom):
* `lem:empty`(a) — `MinkowskiSummands.E.empty_block`;
* `lem:empty`(b), integer form — `MinkowskiSummands.E.zarankiewicz_count` (double counting `∑_j C(d_j,k) ≤ (k-1) C(n,k)`),
  `MinkowskiSummands.E.choose_tangent` (tangent inequality `C(d,k) ≥ C(q,k) + (d-q) C(q,k-1)`) and
  `MinkowskiSummands.E.empty_block_b_int`: `n · C(q,k) ≤ (k-1) · C(n,k)` with `q = ⌊|F|/n⌋`, `F` the complement of `B`.
  `MinkowskiSummands.E.choose_ratio_pow`: `(q-k+1)^k C(n,k) ≤ (n-k+1)^k C(q,k)` for `k ≤ q ≤ n`;
* `lem:empty`(b), real form of the paper — `MinkowskiSummands.E.empty_block_b`:
  `n² - u < kn + n(n-k+1)((k-1)/n)^{1/k}` (exact statement, `1 ≤ k ≤ n`, real power `rpow`).
* `lem:basis` — `MinkowskiSummands.E.coordinate_basis`, and its consequence "no non-zero element of `U` is supported
  in an empty block for `B`": `MinkowskiSummands.E.coordinate_basis_block`.

Differences with the paper:
* The `n × n` grid is `Fin n × Fin n`; an "empty `k × k` block" is `S ×ˢ T` disjoint from `B`, `|S| = |T| = k`.
* `lem:basis` is proved for every field `K` and every finite index set `ι` (in the paper `K = ℝ` and
  `ι` is the set of cells of the grid).
-/
import Mathlib

open Finset

namespace MinkowskiSummands.E

/-! ## `lem:empty` (a) -/

/-- Number of cells of `B` in row `i`. -/
def rowCount {n : ℕ} (B : Finset (Fin n × Fin n)) (i : Fin n) : ℕ := (B.filter (·.1 = i)).card

/-- Averaging step: some set of `k` rows carries at most `u k / n` cells of `B`
(i.e. `n · ∑_{i∈S} r(i) ≤ k · u`). -/
theorem exists_light_rows {n : ℕ} (r : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧ n * ∑ i ∈ S, r i ≤ k * ∑ i, r i := by
  classical
  have hne : (powersetCard k (univ : Finset (Fin n))).Nonempty :=
    powersetCard_nonempty.2 (by simpa using hk)
  obtain ⟨S, hS, hmin⟩ := exists_min_image _ (fun S => ∑ i ∈ S, r i) hne
  rw [mem_powersetCard] at hS
  obtain ⟨-, hSk⟩ := hS
  refine ⟨S, hSk, ?_⟩
  -- exchange: every row of `S` is at most every row outside `S`
  have hexch : ∀ i ∈ S, ∀ j ∈ Sᶜ, r i ≤ r j := by
    intro i hi j hj
    rw [mem_compl] at hj
    have hmem : insert j (S.erase i) ∈ powersetCard k (univ : Finset (Fin n)) := by
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem (fun h => hj (mem_of_mem_erase h)), card_erase_of_mem hi, hSk]
      have : 1 ≤ k := hSk ▸ one_le_card.2 ⟨i, hi⟩
      omega
    have h := hmin _ hmem
    rw [sum_insert (fun h => hj (mem_of_mem_erase h))] at h
    have h2 := add_sum_erase S r hi
    omega
  have hcross : (n - k) * ∑ i ∈ S, r i ≤ k * ∑ j ∈ Sᶜ, r j := by
    have e1 : (n - k) * ∑ i ∈ S, r i = ∑ i ∈ S, ∑ _j ∈ Sᶜ, r i := by
      rw [show ∑ i ∈ S, ∑ _j ∈ Sᶜ, r i = Sᶜ.card * ∑ i ∈ S, r i by simp [sum_const, mul_sum],
        card_compl, Fintype.card_fin, hSk]
    have e2 : k * ∑ j ∈ Sᶜ, r j = ∑ _i ∈ S, ∑ j ∈ Sᶜ, r j := by
      simp [sum_const, hSk]
    rw [e1, e2]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => hexch i hi j hj
  have htot : ∑ i, r i = ∑ i ∈ S, r i + ∑ j ∈ Sᶜ, r j := (sum_add_sum_compl S r).symm
  calc n * ∑ i ∈ S, r i = k * ∑ i ∈ S, r i + (n - k) * ∑ i ∈ S, r i := by
        rw [← add_mul]; congr 1; omega
    _ ≤ k * ∑ i ∈ S, r i + k * ∑ j ∈ Sᶜ, r j := by omega
    _ = k * ∑ i, r i := by rw [htot, mul_add]

/-- **`lem:empty`(a).** Let `B` be a set of `u` cells of the `n × n` grid and `1 ≤ k ≤ n`.
If `k (n + u) ≤ n²`, there is an empty `k × k` block. -/
theorem empty_block {n k : ℕ} (hk : k ≤ n) (B : Finset (Fin n × Fin n))
    (h : k * (n + B.card) ≤ n ^ 2) :
    ∃ S T : Finset (Fin n), S.card = k ∧ T.card = k ∧ Disjoint (S ×ˢ T) B := by
  classical
  obtain ⟨S, hSk, hS⟩ := exists_light_rows (rowCount B) hk
  have hsumrows : ∑ i, rowCount B i = B.card := by
    unfold rowCount
    exact (card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)).symm
  rw [hsumrows] at hS
  -- columns met by `B` inside the rows of `S`
  set BS := B.filter (·.1 ∈ S) with hBS
  set cols := BS.image Prod.snd with hcols
  have hBScard : BS.card = ∑ i ∈ S, rowCount B i := by
    unfold rowCount
    rw [card_eq_sum_card_fiberwise (s := BS) (f := Prod.fst) (t := S)
      (fun x hx => (mem_filter.1 hx).2)]
    refine sum_congr rfl fun i hi => ?_
    congr 1; ext x; simp only [hBS, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hi⟩, h2⟩
  have hcolcard : cols.card ≤ ∑ i ∈ S, rowCount B i := hBScard ▸ card_image_le
  have hcols_le : cols.card + k ≤ n := by
    have h1 : n * cols.card ≤ k * B.card := (Nat.mul_le_mul_left n hcolcard).trans hS
    have h2 : n * (cols.card + k) ≤ n * n := by nlinarith
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp at hk; subst hk; simp only [add_zero]; exact (card_le_univ cols).trans (by simp)
    · exact Nat.le_of_mul_le_mul_left h2 hn
  have hfree : k ≤ (colsᶜ).card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨T, hTsub, hTk⟩ := exists_subset_card_eq hfree
  refine ⟨S, T, hSk, hTk, ?_⟩
  rw [disjoint_left]
  rintro ⟨i, j⟩ hij hB
  rw [mem_product] at hij
  have hj : j ∈ cols := mem_image.2 ⟨(i, j), mem_filter.2 ⟨hB, hij.1⟩, rfl⟩
  exact (mem_compl.1 (hTsub hij.2)) hj

/-! ## `lem:empty` (b), integer form -/

/-- Double count of the pairs `(T, j)` (`T` a set of `k` rows, `j` a column, `T × {j} ⊆ F`): if `F` contains
no `k × k` block, then `∑_j C(d_j, k) ≤ (k-1) C(n, k)`, where `d_j` is the number of cells of `F` in
column `j`. -/
theorem zarankiewicz_count {n k : ℕ} (F : Finset (Fin n × Fin n))
    (hF : ∀ S T : Finset (Fin n), S.card = k → T.card = k → ¬ S ×ˢ T ⊆ F) :
    ∑ j, ((F.filter (·.2 = j)).card).choose k ≤ (k - 1) * n.choose k := by
  classical
  -- `col j` = rows `i` with `(i, j) ∈ F`
  let col : Fin n → Finset (Fin n) := fun j => univ.filter fun i => (i, j) ∈ F
  have hcol : ∀ j, (F.filter (·.2 = j)).card = (col j).card := by
    intro j
    refine card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; simp only [mem_filter] at hx; simp only [col, mem_filter, mem_univ, true_and]
      rw [← hx.2]; exact hx.1
    · intro x hx y hy hxy
      simp only [mem_filter] at hx hy
      exact Prod.ext hxy (hx.2.trans hy.2.symm)
    · intro i hi; simp only [col, mem_filter, mem_univ, true_and] at hi
      exact ⟨(i, j), by simp [hi], rfl⟩
  let P := powersetCard k (univ : Finset (Fin n))
  -- rows-sets `T` and columns `j` with `T ⊆ col j`
  have hdc : ∑ j, ((col j).card).choose k = ∑ T ∈ P, (univ.filter fun j => T ⊆ col j).card := by
    have : ∀ j, ((col j).card).choose k = (P.filter fun T => T ⊆ col j).card := by
      intro j
      rw [← card_powersetCard]
      congr 1; ext T; simp [P, mem_powersetCard, and_comm]
    simp_rw [this]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := P)
      (fun j T => T ⊆ col j)
  have hle : ∀ T ∈ P, (univ.filter fun j => T ⊆ col j).card ≤ k - 1 := by
    intro T hT
    rw [mem_powersetCard] at hT
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq (s := univ.filter fun j => T ⊆ col j)
      (n := k) (by omega)
    apply hF T S hT.2 hSk
    rintro ⟨i, j⟩ hij
    rw [mem_product] at hij
    have := (mem_filter.1 (hS hij.2)).2 hij.1
    simpa [col] using this
  simp_rw [hcol]
  rw [hdc]
  calc ∑ T ∈ P, (univ.filter fun j => T ⊆ col j).card ≤ ∑ _T ∈ P, (k - 1) := sum_le_sum hle
    _ = (k - 1) * n.choose k := by simp [P, sum_const, card_powersetCard, mul_comm]

/-- Tangent inequality for binomial coefficients: for integers `d, q ≥ 0` and `k ≥ 1`,
`C(d,k) ≥ C(q,k) + (d - q) C(q,k-1)` (in `ℤ`). -/
theorem choose_tangent (k q d : ℕ) :
    ((q.choose (k + 1) : ℕ) : ℤ) + ((d : ℤ) - q) * (q.choose k : ℕ) ≤ (d.choose (k + 1) : ℕ) := by
  -- `g d = C(d,k+1) - (d - q) C(q,k)` is minimal at `d = q`
  let g : ℕ → ℤ := fun d => (d.choose (k + 1) : ℕ) - ((d : ℤ) - q) * (q.choose k : ℕ)
  have step : ∀ d, g (d + 1) - g d = (d.choose k : ℤ) - (q.choose k : ℤ) := by
    intro d; simp only [g, Nat.choose_succ_succ', Nat.cast_add, Nat.cast_succ]; ring
  have up : ∀ m, g q ≤ g (q + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have := step (q + m)
      have hm : (q.choose k : ℤ) ≤ ((q + m).choose k : ℤ) := by
        exact_mod_cast Nat.choose_le_choose k (Nat.le_add_right q m)
      rw [← add_assoc]; linarith
  have down : ∀ m, m ≤ q → g q ≤ g (q - m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have := step (q - (m + 1))
      have e : q - (m + 1) + 1 = q - m := by omega
      rw [e] at this
      have hc : ((q - (m + 1)).choose k : ℤ) ≤ (q.choose k : ℤ) := by
        exact_mod_cast Nat.choose_le_choose k (Nat.sub_le q (m + 1))
      have := ih (by omega)
      linarith
  have key : g q ≤ g d := by
    rcases le_total q d with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h; exact up m
    · have := down (q - d) (Nat.sub_le q d); rwa [Nat.sub_sub_self h] at this
  simp only [g, sub_self, zero_mul, sub_zero] at key
  linarith

/-- **`lem:empty`(b), integer form.** Let `B` be a set of cells of the `n × n` grid, `1 ≤ k`, with no empty
`k × k` block, let `F` be its complement and `q = ⌊|F| / n⌋`. Then `n · C(q,k) ≤ (k-1) · C(n,k)`. -/
theorem empty_block_b_int {n k : ℕ} (hk : 1 ≤ k) (B : Finset (Fin n × Fin n))
    (hB : ∀ S T : Finset (Fin n), S.card = k → T.card = k → ¬ Disjoint (S ×ˢ T) B) :
    n * (Bᶜ.card / n).choose k ≤ (k - 1) * n.choose k := by
  classical
  set F := Bᶜ with hFdef
  have hF : ∀ S T : Finset (Fin n), S.card = k → T.card = k → ¬ S ×ˢ T ⊆ F := by
    intro S T hS hT hsub
    apply hB S T hS hT
    rw [disjoint_left]
    intro x hx hxB
    exact (mem_compl.1 (hsub hx)) hxB
  have hcount := zarankiewicz_count F hF
  set q := F.card / n
  set d : Fin n → ℕ := fun j => (F.filter (·.2 = j)).card
  have hsum : ∑ j, d j = F.card :=
    (card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => mem_univ _)).symm
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have htan : ∀ j, ((q.choose (k' + 1) : ℕ) : ℤ) + ((d j : ℤ) - q) * (q.choose k' : ℕ)
      ≤ ((d j).choose (k' + 1) : ℕ) := fun j => choose_tangent k' q (d j)
  have hsumtan := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => htan j
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib] at hsumtan
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumtan
  have hq : (n : ℤ) * q ≤ F.card := by exact_mod_cast Nat.mul_div_le F.card n
  have hsumZ : ∑ j, (d j : ℤ) = F.card := by exact_mod_cast hsum
  rw [hsumZ] at hsumtan
  have hnn : (0 : ℤ) ≤ ((F.card : ℤ) - n * q) * (q.choose k' : ℕ) :=
    mul_nonneg (by linarith) (by positivity)
  have hcountZ : (∑ j, (((d j).choose (k' + 1) : ℕ) : ℤ)) ≤ (((k' + 1 - 1) * n.choose (k' + 1) : ℕ) : ℤ) := by
    exact_mod_cast hcount
  have : ((n * q.choose (k' + 1) : ℕ) : ℤ) ≤ (((k' + 1 - 1) * n.choose (k' + 1) : ℕ) : ℤ) := by
    push_cast at hsumtan ⊢
    push_cast at hcountZ
    nlinarith
  exact_mod_cast this

/-- **`lem:empty`(b), the case `q ≤ k - 1`.** If there is no empty `k × k` block and `⌊(n² - u)/n⌋ ≤ k - 1`,
then `n² - u < k n`. (Trivial: `|F| < n (q + 1)`.) -/
theorem empty_block_b_small {n k : ℕ} (hn : 0 < n) (B : Finset (Fin n × Fin n))
    (hq : Bᶜ.card / n ≤ k - 1) (hk : 1 ≤ k) : Bᶜ.card < k * n := by
  have := Nat.lt_mul_div_succ Bᶜ.card hn
  calc Bᶜ.card < n * (Bᶜ.card / n + 1) := this
    _ ≤ n * k := Nat.mul_le_mul_left n (by omega)
    _ = k * n := mul_comm n k

/-- Ratio of binomial coefficients versus a `k`-th power: for `k ≤ q ≤ n`,
`(q-k+1)^k · C(n,k) ≤ (n-k+1)^k · C(q,k)` (from `(q-i)(n-k+1) - (q-k+1)(n-i) = (n-q)(k-1-i) ≥ 0`). -/
theorem choose_ratio_pow {n q k : ℕ} (hkq : k ≤ q) (hqn : q ≤ n) :
    ((q : ℝ) - k + 1) ^ k * (n.choose k : ℝ) ≤ ((n : ℝ) - k + 1) ^ k * (q.choose k : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hprod : ∀ m : ℕ, k ≤ m → ((k.factorial : ℝ) * (m.choose k : ℝ)) = ∏ i ∈ range k, ((m : ℝ) - i) := by
    intro m hm
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.cast_sub (by omega)]
  have key : ∏ i ∈ range k, (((q : ℝ) - k + 1) * ((n : ℝ) - i))
      ≤ ∏ i ∈ range k, (((n : ℝ) - k + 1) * ((q : ℝ) - i)) := by
    apply prod_le_prod₀
    · intro i hi; rw [mem_range] at hi
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      have : (k : ℝ) ≤ q := by exact_mod_cast hkq
      have : (q : ℝ) ≤ n := by exact_mod_cast hqn
      apply mul_nonneg <;> linarith
    · intro i hi; rw [mem_range] at hi
      have h1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      have h3 : (q : ℝ) ≤ n := by exact_mod_cast hqn
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1)]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_range,
    ← hprod n (hkq.trans hqn), ← hprod q hkq] at key
  have := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hfac.le)
  have e : ∀ a b : ℝ, (k.factorial : ℝ)⁻¹ * (a * ((k.factorial : ℝ) * b)) = a * b := by
    intro a b; field_simp
  rw [e, e] at this
  exact this

/-- **`lem:empty`(b) (real form, as in the article).** Let `B` be a set of `u` cells of the `n × n` grid,
`1 ≤ k ≤ n`, with no empty `k × k` block. Then `n² - u < kn + n(n-k+1)((k-1)/n)^{1/k}`. -/
theorem empty_block_b {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (B : Finset (Fin n × Fin n))
    (hB : ∀ S T : Finset (Fin n), S.card = k → T.card = k → ¬ Disjoint (S ×ˢ T) B) :
    ((n : ℝ) ^ 2 - B.card) <
      k * n + n * ((n : ℝ) - k + 1) * (((k : ℝ) - 1) / n) ^ (1 / (k : ℝ)) := by
  classical
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcompl : (Bᶜ.card : ℝ) = (n : ℝ) ^ 2 - B.card := by
    have h1 : Bᶜ.card + B.card = n ^ 2 := by
      have := card_le_univ B
      rw [Fintype.card_prod, Fintype.card_fin] at this
      rw [card_compl, Fintype.card_prod, Fintype.card_fin, Nat.sub_add_cancel this]; ring
    have : (Bᶜ.card : ℝ) + B.card = (n : ℝ) ^ 2 := by exact_mod_cast h1
    linarith
  rw [← hcompl]
  set m := Bᶜ.card with hm
  set q := m / n with hq
  set r : ℝ := (((k : ℝ) - 1) / n) ^ (1 / (k : ℝ)) with hr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : 0 ≤ r := Real.rpow_nonneg (div_nonneg (by linarith) hnR.le) _
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hlt : (m : ℝ) < n * (q + 1) := by
    have := Nat.lt_mul_div_succ m hn
    exact_mod_cast this
  by_cases hqk : q ≤ k - 1
  · have hq' : (q : ℝ) + 1 ≤ k := by
      have : q + 1 ≤ k := by omega
      exact_mod_cast this
    have : 0 ≤ (n : ℝ) * ((n : ℝ) - k + 1) * r := by
      apply mul_nonneg (mul_nonneg hnR.le (by linarith)) hr0
    nlinarith
  · push Not at hqk
    have hkq : k ≤ q := by omega
    have hqn : q ≤ n := by
      have hm_le : m ≤ n * n := by
        rw [hm, card_compl, Fintype.card_prod, Fintype.card_fin]; exact Nat.sub_le _ _
      exact Nat.div_le_of_le_mul hm_le
    have hint := empty_block_b_int hk B hB
    rw [← hm, ← hq] at hint
    have hintR : (n : ℝ) * (q.choose k : ℝ) ≤ ((k : ℝ) - 1) * (n.choose k : ℝ) := by
      have : ((n * q.choose k : ℕ) : ℝ) ≤ (((k - 1) * n.choose k : ℕ) : ℝ) := by exact_mod_cast hint
      push_cast [Nat.cast_sub hk] at this
      exact this
    have hratio := choose_ratio_pow hkq hqn
    have hCn : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
    have hD : (0 : ℝ) < (n : ℝ) - k + 1 := by linarith
    set x : ℝ := ((q : ℝ) - k + 1) / ((n : ℝ) - k + 1) with hx
    have hkqR : (k : ℝ) ≤ q := by exact_mod_cast hkq
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hD.le
    -- `x^k ≤ (k-1)/n`
    have hxk : x ^ k ≤ ((k : ℝ) - 1) / n := by
      rw [hx, div_pow, div_le_div_iff₀ (pow_pos hD k) hnR]
      -- (q-k+1)^k * n ≤ (k-1) * (n-k+1)^k
      have h1 : ((q : ℝ) - k + 1) ^ k * (n.choose k : ℝ) * n
          ≤ ((n : ℝ) - k + 1) ^ k * (q.choose k : ℝ) * n :=
        mul_le_mul_of_nonneg_right hratio hnR.le
      have h2 : ((n : ℝ) - k + 1) ^ k * ((q.choose k : ℝ) * n)
          ≤ ((n : ℝ) - k + 1) ^ k * (((k : ℝ) - 1) * (n.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_pos hD k).le
      have h3 : ((q : ℝ) - k + 1) ^ k * n * (n.choose k : ℝ)
          ≤ ((k : ℝ) - 1) * ((n : ℝ) - k + 1) ^ k * (n.choose k : ℝ) := by nlinarith
      exact le_of_mul_le_mul_right h3 hCn
    have hxr : x ≤ r := by
      have hkne : (k : ℕ) ≠ 0 := by omega
      have := Real.rpow_le_rpow (pow_nonneg hx0 k) hxk (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
      rw [Real.pow_rpow_inv_natCast hx0 hkne] at this
      rw [hr, one_div]; exact this
    have hqbound : (q : ℝ) + 1 ≤ k + ((n : ℝ) - k + 1) * r := by
      have : (q : ℝ) - k + 1 = x * ((n : ℝ) - k + 1) := by rw [hx]; field_simp
      nlinarith
    nlinarith

/-! ## `lem:basis` -/

/-- **`lem:basis` (Coordinate basis).** Let `U` be a subspace of `K^ι` of dimension `u`. There is a set `B`
of `u` coordinates such that `0` is the only element of `U` that vanishes on `B`. -/
theorem coordinate_basis {K ι : Type*} [Field K] [Fintype ι] (U : Submodule K (ι → K)) :
    ∃ B : Finset ι, B.card = Module.finrank K U ∧ ∀ z ∈ U, (∀ i ∈ B, z i = 0) → z = 0 := by
  classical
  -- coordinate functionals restricted to `U`
  let f : ι → Module.Dual K U := fun i => (LinearMap.proj i).comp U.subtype
  have hspan : Submodule.span K (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.2 hne) inferInstance
    -- `φ` is evaluation at some `v ∈ U`
    set v : U := (Module.evalEquiv K U).symm φ with hv
    have hφv : ∀ ψ : Module.Dual K U, φ ψ = ψ v := by
      intro ψ
      have : φ = Module.evalEquiv K U v := by rw [hv, LinearEquiv.apply_symm_apply]
      rw [this]; rfl
    have hv0 : v = 0 := by
      ext i
      have h1 : φ (f i) = 0 := by
        have : φ (f i) ∈ (Submodule.span K (Set.range f)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
        rw [hmap, Submodule.mem_bot] at this; exact this
      rw [hφv] at h1
      simpa [f] using h1
    apply hφ
    ext ψ
    rw [hφv, hv0, map_zero]; rfl
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K f
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  refine ⟨univ.map ⟨a, ha⟩, ?_, ?_⟩
  · rw [card_map, card_univ, ← finrank_span_eq_card hli, hsp, hspan, finrank_top,
      Subspace.dual_finrank_eq]
  · intro z hz hzB
    have hall : ∀ ψ : Module.Dual K U, ψ ⟨z, hz⟩ = 0 := by
      intro ψ
      have hψ : ψ ∈ Submodule.span K (Set.range (f ∘ a)) := by rw [hsp, hspan]; trivial
      induction hψ using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨c, rfl⟩ := hx
          simpa [f] using hzB (a c) (by simp)
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    have := (Module.forall_dual_apply_eq_zero_iff K (⟨z, hz⟩ : U)).1 hall
    simpa using congrArg Subtype.val this

/-- **`lem:basis`, « In particular ».** With `B` as in `coordinate_basis`, `U` contains no non-zero matrix
supported in a block that is empty for `B`. -/
theorem coordinate_basis_block {K : Type*} [Field K] {n : ℕ} (U : Submodule K (Fin n × Fin n → K)) :
    ∃ B : Finset (Fin n × Fin n), B.card = Module.finrank K U ∧
      ∀ S T : Finset (Fin n), Disjoint (S ×ˢ T) B →
        ∀ z ∈ U, (∀ c, c ∉ S ×ˢ T → z c = 0) → z = 0 := by
  obtain ⟨B, hB, hz⟩ := coordinate_basis U
  refine ⟨B, hB, fun S T hST z hzU hsupp => hz z hzU fun c hc => hsupp c ?_⟩
  exact fun h => disjoint_left.1 hST h hc

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.empty_block
#print axioms MinkowskiSummands.E.zarankiewicz_count
#print axioms MinkowskiSummands.E.choose_tangent
#print axioms MinkowskiSummands.E.empty_block_b_int
#print axioms MinkowskiSummands.E.empty_block_b_small
#print axioms MinkowskiSummands.E.choose_ratio_pow
#print axioms MinkowskiSummands.E.empty_block_b
#print axioms MinkowskiSummands.E.coordinate_basis
#print axioms MinkowskiSummands.E.coordinate_basis_block
