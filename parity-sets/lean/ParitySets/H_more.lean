import ParitySets.H_main

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ParitySets
namespace Fs

variable {α : Type*} [DecidableEq α]

/-! ## Disjoint unions: `N_ℓ` is multiplicative over components -/

lemma sdeg_inter (A : α → α → ZMod 2) (S1 S2 T : Finset α) (hT : T ⊆ S1 ∪ S2)
    (h12 : ∀ u ∈ S1, ∀ v ∈ S2, A u v = 0) (v : α) (hv : v ∈ S1) :
    sdeg A T v = sdeg A (T ∩ S1) v := by
  unfold sdeg
  rw [← sum_inter_add_sum_sdiff T S1, add_eq_left]
  refine sum_eq_zero fun u hu => ?_
  rw [mem_sdiff] at hu
  have : u ∈ S2 := by rcases mem_union.1 (hT hu.1) with h | h; exact absurd h hu.2; exact h
  exact h12 v hv u this

/-- `N_ℓ` is multiplicative over a disjoint union without edges between the parts. -/
theorem NS_union (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S1 S2 : Finset α)
    (hd : Disjoint S1 S2) (h12 : ∀ u ∈ S1, ∀ v ∈ S2, A u v = 0) :
    NS A ℓ (S1 ∪ S2) = NS A ℓ S1 * NS A ℓ S2 := by
  classical
  have h21 : ∀ u ∈ S2, ∀ v ∈ S1, A u v = 0 := fun u hu v hv => by rw [hA.symm]; exact h12 v hv u hu
  have hU : S2 ∪ S1 = S1 ∪ S2 := union_comm _ _
  rw [NS, NS, NS, ← card_product]
  refine card_nbij' (fun T => (T ∩ S1, T ∩ S2)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Sol, coe_filter, mem_powerset, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hT ⊢
    obtain ⟨hTS, had⟩ := hT
    refine ⟨⟨inter_subset_right, fun v hv => ?_⟩, ⟨inter_subset_right, fun v hv => ?_⟩⟩
    · rw [← sdeg_inter A S1 S2 T hTS h12 v (mem_inter.1 hv).2]; exact had v (mem_inter.1 hv).1
    · rw [← sdeg_inter A S2 S1 T (hU ▸ hTS) h21 v (mem_inter.1 hv).2]
      exact had v (mem_inter.1 hv).1
  · rintro ⟨T1, T2⟩ hp
    simp only [Sol, coe_filter, mem_powerset, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hp ⊢
    obtain ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := hp
    have hsub : T1 ∪ T2 ⊆ S1 ∪ S2 := union_subset_union h1 h2
    have e1 : (T1 ∪ T2) ∩ S1 = T1 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (disjoint_right.1 hd (h2 h))
      · intro h; exact ⟨Or.inl h, h1 h⟩
    have e2 : (T1 ∪ T2) ∩ S2 = T2 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd hx (disjoint_left.1 hd (h1 h))
        · exact h
      · intro h; exact ⟨Or.inr h, h2 h⟩
    refine ⟨hsub, fun v hv => ?_⟩
    rcases mem_union.1 hv with hv | hv
    · rw [sdeg_inter A S1 S2 _ hsub h12 v (h1 hv), e1]; exact a1 v hv
    · rw [sdeg_inter A S2 S1 _ (hU ▸ hsub) h21 v (h2 hv), e2]; exact a2 v hv
  · intro T hT
    simp only [Sol, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT
    simp only
    rw [← inter_union_distrib_left, inter_eq_left.2 hT.1]
  · rintro ⟨T1, T2⟩ hp
    simp only [Sol, coe_filter, mem_powerset, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hp
    obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := hp
    simp only [Prod.mk.injEq]
    constructor
    · ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (disjoint_right.1 hd (h2 h))
      · intro h; exact ⟨Or.inl h, h1 h⟩
    · ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd hx (disjoint_left.1 hd (h1 h))
        · exact h
      · intro h; exact ⟨Or.inr h, h2 h⟩

/-! ## Equality cases in `lem:F` (integer form `Φ = 2F`) -/

lemma Φ_even (k : ℕ) : Φ (2 * k) = 2 ^ (k + 1) := by
  unfold Φ; rw [if_pos (by omega)]; congr 2; omega

lemma Φ_odd (k : ℕ) : Φ (2 * k + 1) = 3 * 2 ^ k := by
  unfold Φ; rw [if_neg (by omega)]; congr 2; omega

lemma Φ_pos (n : ℕ) : 0 < Φ n := by unfold Φ; split_ifs <;> positivity

/-- `lem:F` (i) with its equality case: `Φ(a)Φ(b) ≥ 2Φ(a+b)`, equality iff `a` or `b` is even. -/
theorem lemF_i (a b : ℕ) :
    2 * Φ (a + b) ≤ Φ a * Φ b ∧ (2 * Φ (a + b) = Φ a * Φ b ↔ (Even a ∨ Even b)) := by
  refine ⟨Φ_mul a b, ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' b
  · rw [show 2 * k + 2 * m = 2 * (k + m) by ring, Φ_even, Φ_even, Φ_even]
    simp only [even_two_mul, true_or, iff_true]; ring
  · rw [show 2 * k + (2 * m + 1) = 2 * (k + m) + 1 by ring, Φ_even, Φ_odd, Φ_odd]
    simp only [even_two_mul, true_or, iff_true]; ring
  · rw [show 2 * k + 1 + 2 * m = 2 * (k + m) + 1 by ring, Φ_even, Φ_odd, Φ_odd]
    simp only [even_two_mul, or_true, iff_true]; ring
  · rw [show 2 * k + 1 + (2 * m + 1) = 2 * (k + m + 1) by ring, Φ_even, Φ_odd, Φ_odd]
    simp only [Nat.not_even_two_mul_add_one, or_self, iff_false]
    rw [pow_succ, pow_succ, pow_add]
    have : 0 < 2 ^ k * 2 ^ m := by positivity
    nlinarith

/-- `lem:F` (iii) with its equality case (integer form): `2Φ(n) ≤ 3Φ(n-1)`, equality iff `n` odd. -/
theorem lemF_iii (n : ℕ) : 2 * Φ (n + 1) ≤ 3 * Φ n ∧ (2 * Φ (n + 1) = 3 * Φ n ↔ Even n) := by
  refine ⟨Φ_succ_le n, ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Φ_odd, Φ_even]; simp only [even_two_mul, iff_true]; ring
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Φ_odd, Φ_even]
    simp only [Nat.not_even_two_mul_add_one, iff_false]
    rw [pow_succ, pow_succ]; have : 0 < 2 ^ k := by positivity
    omega

lemma Φ_lt (w : ℕ) : Φ (w + 2) < 2 ^ (w + 2) + 1 := by
  rw [Φ_add_two]
  have h2 := Φ_le_one_add w
  have e4 : 2 ^ (w + 2) = 4 * 2 ^ w := by ring
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  omega

/-- `lem:F` (iv) with its equality case: `2^u + 2^w ≥ Φ(u+w)`, equality iff `|u - w| ≤ 1`. -/
theorem lemF_iv (u w : ℕ) : Φ (u + w) ≤ 2 ^ u + 2 ^ w ∧
    (Φ (u + w) = 2 ^ u + 2 ^ w ↔ (u ≤ w + 1 ∧ w ≤ u + 1)) := by
  refine ⟨Φ_le_pow_add u w, ?_⟩
  induction u generalizing w with
  | zero =>
    rcases w with _ | _ | w
    · decide
    · decide
    · have := Φ_lt w
      rw [zero_add, pow_zero, show w + 1 + 1 = w + 2 by ring]
      constructor
      · intro h; omega
      · intro h; omega
  | succ u ih =>
    rcases w with _ | w
    · rcases u with _ | u
      · decide
      · have := Φ_lt u
        rw [add_zero, pow_zero, show u + 1 + 1 = u + 2 by ring]
        constructor
        · intro h; omega
        · intro h; omega
    · rw [show u + 1 + (w + 1) = (u + w) + 2 by ring, Φ_add_two, pow_succ, pow_succ]
      have := (ih w)
      constructor
      · intro h; have := this.1 (by omega); omega
      · intro h; have := this.2 (by omega); omega

/-- `lem:F` (v), integer form, strict: `Φ(m+k) < 2^k Φ(m)` for `k ≥ 1`. -/
theorem lemF_v (m k : ℕ) (hk : 1 ≤ k) : Φ (m + k) < 2 ^ k * Φ m := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : Φ (m + 1) < 2 * Φ m := by
    have := Φ_succ_le m; have := Φ_pos m; omega
  calc Φ (m + (k + 1)) = Φ ((m + 1) + k) := by ring_nf
    _ ≤ 2 ^ k * Φ (m + 1) := Φ_add_le _ _
    _ < 2 ^ k * (2 * Φ m) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 2 ^ (k + 1) * Φ m := by ring

/-- `lem:F` (ii). -/
theorem lemF_ii (n : ℕ) : Φ (n + 2) = 2 * Φ n := Φ_add_two n


/-! ## `thm:equality` -/

/-- `(G[S], ℓ)` is extremal: `N_ℓ = F(|S|)`, in the integer form `2N = Φ(|S|)`. -/
def Ext (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) : Prop := 2 * NS A ℓ S = Φ S.card

lemma Ext_iff_F (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) (h : S.card ≠ 1) :
    Ext A ℓ S ↔ NS A ℓ S = F S.card := by
  unfold Ext; rw [Φ_eq_two_mul_F _ h]; omega

lemma chain_eq (u w m N1 N2 : ℕ) (h1 : Φ m ≤ 2 * N1) (h2 : Φ m ≤ 2 * N2) :
    2 * Φ (u + w + m) = 2 ^ u * (2 * N1) + 2 ^ w * (2 * N2) ↔
      ((Even (u + w) ∨ Even m) ∧ (u ≤ w + 1 ∧ w ≤ u + 1) ∧ 2 * N1 = Φ m ∧ 2 * N2 = Φ m) := by
  have hX := (lemF_i (u + w) m)
  have hY := (lemF_iv u w)
  have hpos := Φ_pos m
  have hu : 0 < 2 ^ u := by positivity
  have hw : 0 < 2 ^ w := by positivity
  have hZ : (2 ^ u + 2 ^ w) * Φ m ≤ 2 ^ u * (2 * N1) + 2 ^ w * (2 * N2) := by
    nlinarith [Nat.mul_le_mul_left (2 ^ u) h1, Nat.mul_le_mul_left (2 ^ w) h2]
  have hY' : Φ (u + w) * Φ m ≤ (2 ^ u + 2 ^ w) * Φ m := Nat.mul_le_mul_right _ hY.1
  constructor
  · intro h
    have e3 : (2 ^ u + 2 ^ w) * Φ m = 2 ^ u * (2 * N1) + 2 ^ w * (2 * N2) := by omega
    have e2 : Φ (u + w) * Φ m = (2 ^ u + 2 ^ w) * Φ m := by omega
    have e1 : 2 * Φ (u + w + m) = Φ (u + w) * Φ m := by omega
    have f1 : 2 * N1 = Φ m := by
      by_contra hne
      have : Φ m < 2 * N1 := lt_of_le_of_ne h1 (Ne.symm hne)
      nlinarith [Nat.mul_le_mul_left (2 ^ w) h2, Nat.mul_lt_mul_of_pos_left this hu]
    have f2 : 2 * N2 = Φ m := by
      by_contra hne
      have : Φ m < 2 * N2 := lt_of_le_of_ne h2 (Ne.symm hne)
      nlinarith [Nat.mul_le_mul_left (2 ^ u) h1, Nat.mul_lt_mul_of_pos_left this hw]
    exact ⟨hX.2.1 e1, hY.2.1 (Nat.eq_of_mul_eq_mul_right hpos e2), f1, f2⟩
  · rintro ⟨c1, c2, f1, f2⟩
    rw [f1, f2, hX.2.2 c1, hY.2.2 c2]; ring

lemma pair_decomp (A : α → α → ZMod 2) (hA : IsGraph A) (R : Finset α) (ℓ c : α → ZMod 2)
    (hc : ∀ k ∈ Iso A R, c k = 1) :
    NS A ℓ R + NS A (fun v => ℓ v + c v) R
      = 2 ^ ((Iso A R).filter (fun v => ℓ v = 0)).card * NS A ℓ (R \ Iso A R)
        + 2 ^ ((Iso A R).filter (fun v => ¬ ℓ v = 0)).card
          * NS A (fun v => ℓ v + c v) (R \ Iso A R) := by
  classical
  have e2 : (Iso A R).filter (fun v => ℓ v + c v = 0) = (Iso A R).filter (fun v => ¬ ℓ v = 0) := by
    refine filter_congr fun v hv => ?_
    rw [hc v hv]; generalize ℓ v = a; revert a; decide
  rw [NS_iso A hA ℓ R, NS_iso A hA _ R, e2]

/-- `thm:equality` (a), for a pair step `N_ℓ(G) = N_ℓ(G[R]) + N_{ℓ+c}(G[R])` whose isolated
vertices all have `c = 1` (both types of reducible pair, by `pair_leaf`, `pair_twin`). With
`b = |I|`, `u = #{k ∈ I : ℓ_k = 0}` (so `b - u = #{k ∈ I : ℓ_k = 1}`), `R' = R ∖ I`,
`c' = |R'|`: `N_ℓ(G) = F(n)` iff (1) `b` or `c'` is even, (2) `|u - (b-u)| ≤ 1`, and (3) both
`(G[R'], ℓ)` and `(G[R'], ℓ + c)` are extremal. -/
theorem equality_pair (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ c : α → ZMod 2) (S R : Finset α)
    (hn : R.card + 2 = S.card) (hpair : NS A ℓ S = NS A ℓ R + NS A (fun v => ℓ v + c v) R)
    (hc : ∀ k ∈ Iso A R, c k = 1) :
    Ext A ℓ S ↔
      ((Even (Iso A R).card ∨ Even (R \ Iso A R).card) ∧
        (((Iso A R).filter (fun v => ℓ v = 0)).card ≤
            ((Iso A R).filter (fun v => ¬ ℓ v = 0)).card + 1 ∧
          ((Iso A R).filter (fun v => ¬ ℓ v = 0)).card ≤
            ((Iso A R).filter (fun v => ℓ v = 0)).card + 1) ∧
        Ext A ℓ (R \ Iso A R) ∧ Ext A (fun v => ℓ v + c v) (R \ Iso A R)) := by
  classical
  set I := Iso A R
  have hsub : I ⊆ R := filter_subset _ _
  have hcard : (R \ I).card + I.card = R.card := by
    rw [card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (card_le_card hsub)
  have huw := card_filter_add_card_filter_not (s := I) (fun v => ℓ v = 0)
  have h1 := main_Φ _ A hA (R \ I) rfl (noIso_sdiff A hA R) ℓ
  have h2 := main_Φ _ A hA (R \ I) rfl (noIso_sdiff A hA R) (fun v => ℓ v + c v)
  have key := chain_eq ((I.filter (fun v => ℓ v = 0)).card) ((I.filter (fun v => ¬ ℓ v = 0)).card)
    (R \ I).card _ _ h1 h2
  have hS : Φ S.card = 2 * Φ ((I.filter (fun v => ℓ v = 0)).card
      + (I.filter (fun v => ¬ ℓ v = 0)).card + (R \ I).card) := by
    rw [← Φ_add_two]; congr 1; omega
  unfold Ext
  rw [hpair, pair_decomp A hA R ℓ c hc, hS, huw]
  rw [huw] at key
  constructor
  · intro h; exact key.1 (by linarith)
  · intro h; have := key.2 h; linarith

/-- branch bound with its equality case: a graph on `S'` all of whose isolated vertices have label
`0` has `2N ≥ Φ(|S'|)`, and equality forces that there is no isolated vertex. -/
lemma branch_eq (A : α → α → ZMod 2) (hA : IsGraph A) (S : Finset α) (ℓ : α → ZMod 2)
    (h0 : ∀ k ∈ Iso A S, ℓ k = 0) :
    Φ S.card ≤ 2 * NS A ℓ S ∧ (2 * NS A ℓ S = Φ S.card → Iso A S = ∅ ∧ Ext A ℓ S) := by
  have hI : (Iso A S).filter (fun v => ℓ v = 0) = Iso A S := filter_true_of_mem h0
  have hsub : Iso A S ⊆ S := filter_subset _ _
  have hc : (S \ Iso A S).card + (Iso A S).card = S.card := by
    rw [card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (card_le_card hsub)
  have hIH := main_Φ _ A hA (S \ Iso A S) rfl (noIso_sdiff A hA S) ℓ
  have hN := NS_iso A hA ℓ S
  rw [hI] at hN
  have hle : Φ S.card ≤ 2 ^ (Iso A S).card * Φ (S \ Iso A S).card := by
    rw [← hc]; exact Φ_add_le _ _
  refine ⟨?_, fun heq => ⟨?_, heq⟩⟩
  · rw [hN]; nlinarith [Nat.mul_le_mul_left (2 ^ (Iso A S).card) hIH]
  · by_contra hne
    have hk : 1 ≤ (Iso A S).card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    have hlt := lemF_v (S \ Iso A S).card _ hk
    rw [hc] at hlt
    rw [hN] at heq
    nlinarith [Nat.mul_le_mul_left (2 ^ (Iso A S).card) hIH]

/-- `thm:equality` (b): no reducible pair. For every `i` and `j ∈ N(i)`,
`N_ℓ(G) = F(n)` iff `n` is odd and the three graphs `G - i`, `G_D`, `G_Y` of `lem:three` have no
isolated vertices and are extremal with their labels. -/
theorem equality_noRed (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α)
    (hS : NoIso A S) (hred : ∀ p q, ¬ Red A ℓ S p q) (i j : α) (hi : i ∈ S) (hj : j ∈ S)
    (hadj : A i j = 1) :
    Ext A ℓ S ↔ (Odd S.card ∧
      (Iso A (S.erase i) = ∅ ∧ Iso (lcA A i) (S.erase i) = ∅ ∧ Iso (pvA A i j) (S.erase i) = ∅) ∧
      (Ext A ℓ (S.erase i) ∧ Ext (lcA A i) (lcL A ℓ i) (S.erase i) ∧
        Ext (pvA A i j) (pvL A ℓ i j) (S.erase i))) := by
  have hij : i ≠ j := fun h => by subst h; rw [hA.diag] at hadj; exact absurd hadj (by decide)
  have h3 := three_branches A hA ℓ S i j hi hj hij hadj
  obtain ⟨b1, e1⟩ := branch_eq A hA (S.erase i) ℓ (free_X A ℓ S hS hred i)
  obtain ⟨b2, e2⟩ := branch_eq (lcA A i) (lcA_isGraph A hA i) (S.erase i) (lcL A ℓ i)
    (free_D A hA ℓ S hS hred i hi)
  obtain ⟨b3, e3⟩ := branch_eq (pvA A i j) (pvA_isGraph A hA i j) (S.erase i) (pvL A ℓ i j)
    (free_Y A hA ℓ S hS hred i j hi hj hij hadj)
  have hc : (S.erase i).card + 1 = S.card := card_erase_add_one hi
  obtain ⟨hF, hFeq⟩ := lemF_iii (S.erase i).card
  rw [hc] at hF hFeq
  unfold Ext
  constructor
  · intro h
    have hall : 2 * Φ S.card = 3 * Φ (S.erase i).card := by omega
    have q1 : 2 * NS A ℓ (S.erase i) = Φ (S.erase i).card := by omega
    have q2 : 2 * NS (lcA A i) (lcL A ℓ i) (S.erase i) = Φ (S.erase i).card := by omega
    have q3 : 2 * NS (pvA A i j) (pvL A ℓ i j) (S.erase i) = Φ (S.erase i).card := by omega
    refine ⟨?_, ⟨(e1 q1).1, (e2 q2).1, (e3 q3).1⟩, ⟨q1, q2, q3⟩⟩
    have := hFeq.1 hall
    rw [← hc]; exact this.add_one
  · rintro ⟨hodd, _, q1, q2, q3⟩
    have hev : Even (S.erase i).card := by
      rcases Nat.even_or_odd (S.erase i).card with h | h
      · exact h
      · exfalso; rw [← hc] at hodd; exact (Nat.not_odd_iff_even.2 h.add_one) hodd
    have := hFeq.2 hev
    omega

/-- `thm:equality`, last part: for even `n` there is no extremal pair without reducible pair. -/
theorem equality_even_has_red (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2)
    (S : Finset α) (hS : NoIso A S) (hn : 2 ≤ S.card) (he : Even S.card) (hext : Ext A ℓ S) :
    ∃ p q, Red A ℓ S p q := by
  by_contra hred
  push Not at hred
  obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨j, hj, hij⟩ := hS i hi
  have := (equality_noRed A hA ℓ S hS hred i j hi hj (z_ne_zero _ hij)).1 hext
  exact (Nat.not_odd_iff_even.2 he) this.1

/-- `cor:union`. -/
theorem cor_union (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S1 S2 : Finset α)
    (hd : Disjoint S1 S2) (h12 : ∀ u ∈ S1, ∀ v ∈ S2, A u v = 0) (h1 : NoIso A S1)
    (h2 : NoIso A S2) :
    Ext A ℓ (S1 ∪ S2) ↔ (Ext A ℓ S1 ∧ Ext A ℓ S2 ∧ (Even S1.card ∨ Even S2.card)) := by
  have hU := NS_union A hA ℓ S1 S2 hd h12
  have hc := card_union_of_disjoint hd
  have a1 := main_Φ _ A hA S1 rfl h1 ℓ
  have a2 := main_Φ _ A hA S2 rfl h2 ℓ
  obtain ⟨hX, hXe⟩ := lemF_i S1.card S2.card
  have p1 := Φ_pos S1.card
  have p2 := Φ_pos S2.card
  unfold Ext
  rw [hU, hc]
  constructor
  · intro h
    -- `2 N1 N2 · 2 = 2 Φ(n)`, with `2N_t ≥ Φ(n_t)`
    have hprod : Φ S1.card * Φ S2.card ≤ (2 * NS A ℓ S1) * (2 * NS A ℓ S2) :=
      Nat.mul_le_mul a1 a2
    have e : (2 * NS A ℓ S1) * (2 * NS A ℓ S2) = 2 * Φ (S1.card + S2.card) := by
      rw [← h]; ring
    have eq1 : Φ S1.card * Φ S2.card = 2 * Φ (S1.card + S2.card) := by omega
    refine ⟨?_, ?_, hXe.1 eq1.symm⟩
    · by_contra hne
      have : Φ S1.card < 2 * NS A ℓ S1 := lt_of_le_of_ne a1 (Ne.symm hne)
      nlinarith [Nat.mul_lt_mul_of_pos_right this p2, Nat.mul_le_mul_left (2 * NS A ℓ S1) a2]
    · by_contra hne
      have : Φ S2.card < 2 * NS A ℓ S2 := lt_of_le_of_ne a2 (Ne.symm hne)
      nlinarith [Nat.mul_lt_mul_of_pos_left this p1, Nat.mul_le_mul_right (2 * NS A ℓ S2) a1]
  · rintro ⟨e1, e2, hev⟩
    have := hXe.2 hev
    have : (2 * NS A ℓ S1) * (2 * NS A ℓ S2) = 2 * Φ (S1.card + S2.card) := by rw [e1, e2]; omega
    nlinarith


/-! ## `thm:main` (a): stars -/

lemma NS_empty (A : α → α → ZMod 2) (ℓ : α → ZMod 2) : NS A ℓ ∅ = 1 := by
  unfold NS Sol
  rw [powerset_empty, filter_singleton]
  have : adm A ℓ ∅ := fun v hv => absurd hv (notMem_empty v)
  simp [this]

/-- A graph all of whose vertices are isolated. -/
lemma NS_all_iso (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (R : Finset α)
    (h : ∀ u ∈ R, ∀ v ∈ R, A u v = 0) : NS A ℓ R = 2 ^ (R.filter (fun v => ℓ v = 0)).card := by
  have hI : Iso A R = R := filter_true_of_mem fun u hu v hv => h u hu v hv
  rw [NS_iso A hA ℓ R, hI, sdiff_self, bot_eq_empty, NS_empty, mul_one]

/-- Star count: for the star with centre `c` on `S`, if some leaf has label `1`, then
`N_ℓ = 2^q + 2^{p-1}` where `p` (resp. `q`) is the number of leaves of label `1` (resp. `0`). -/
theorem NS_star (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (c i0 : α)
    (hc : c ∈ S) (hleaf : ∀ u ∈ S, ∀ v ∈ S, u ≠ c → v ≠ c → A u v = 0)
    (hcen : ∀ u ∈ S, u ≠ c → A c u = 1) (hi0 : i0 ∈ S) (hi0c : i0 ≠ c) (hl : ℓ i0 = 1) :
    NS A ℓ S = 2 ^ ((S.erase c).filter (fun v => ℓ v = 0)).card
      + 2 ^ (((S.erase c).filter (fun v => ℓ v = 1)).card - 1) := by
  classical
  have hred : RedLeaf A ℓ S i0 c := by
    refine ⟨hi0, hc, hi0c, fun u hu => ⟨fun h => ?_, fun h => ?_⟩, hl⟩
    · by_contra huc; exact h (hleaf i0 hi0 u hu hi0c huc)
    · subst h; rw [hA.symm]; rw [hcen i0 hi0 hi0c]; decide
  rw [pair_leaf A hA ℓ S i0 c hred]
  set R := (S.erase i0).erase c
  have hR : ∀ u ∈ R, ∀ v ∈ R, A u v = 0 := fun u hu v hv =>
    hleaf u (mem_of_mem_erase (mem_of_mem_erase hu)) v (mem_of_mem_erase (mem_of_mem_erase hv))
      (mem_erase.1 hu).1 (mem_erase.1 hv).1
  rw [NS_all_iso A hA ℓ R hR, NS_all_iso A hA _ R hR]
  congr 2
  · congr 1; ext v
    simp only [R, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩
      refine ⟨⟨h1, fun h => ?_, h3⟩, h4⟩
      subst h; rw [hl] at h4; exact absurd h4 (by decide)
  · have e : R.filter (fun v => ℓ v + A c v = 0) = ((S.erase c).filter (fun v => ℓ v = 1)).erase i0 := by
      ext v
      simp only [R, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        rw [hcen v h3 h1] at h4
        refine ⟨h2, ⟨h1, h3⟩, ?_⟩
        revert h4; generalize ℓ v = a; revert a; decide
      · rintro ⟨h2, ⟨h1, h3⟩, h4⟩
        refine ⟨⟨h1, h2, h3⟩, ?_⟩
        rw [hcen v h3 h1, h4]; decide
    rw [e, card_erase_of_mem]
    simp only [mem_filter, mem_erase]; exact ⟨⟨hi0c, hi0⟩, hl⟩

/-- the star `K_{1,n-1}` on `{0, …, n-1}` with centre `0`. -/
def starA : ℕ → ℕ → ZMod 2 := fun u v => if (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) then 1 else 0

/-- `ℓ = 1` exactly on the leaves `1, …, ⌊n/2⌋`. -/
def starL (n : ℕ) : ℕ → ZMod 2 := fun v => if 1 ≤ v ∧ v ≤ n / 2 then 1 else 0

lemma starA_isGraph : IsGraph starA where
  symm u v := by unfold starA; split_ifs <;> tauto
  diag v := by simp [starA]

/-- `thm:main` (a): for every `n ≥ 2`, the star `K_{1,n-1}` with `ℓ = 0` at the centre and `ℓ = 1`
on exactly `⌊n/2⌋` leaves has no isolated vertex and `N_ℓ = F(n)`. Faithful. -/
theorem tight_star (n : ℕ) (hn : 2 ≤ n) :
    NoIso starA (range n) ∧ starL n 0 = 0 ∧
      ((range n).filter (fun v => v ≠ 0 ∧ starL n v = 1)).card = n / 2 ∧
      NS starA (starL n) (range n) = F n := by
  have hcen : ∀ u ∈ range n, u ≠ 0 → starA 0 u = 1 := fun u _ hu => by simp [starA, hu]
  have hleaf : ∀ u ∈ range n, ∀ v ∈ range n, u ≠ 0 → v ≠ 0 → starA u v = 0 := fun u _ v _ hu hv => by
    simp [starA, hu, hv]
  have e1 : ((range n).erase 0).filter (fun v => starL n v = 1) = Icc 1 (n / 2) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Icc, starL]
    by_cases h : 1 ≤ v ∧ v ≤ n / 2 <;> simp [h] <;> omega
  have e0 : ((range n).erase 0).filter (fun v => starL n v = 0) = Ioo (n / 2) n := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo, starL]
    by_cases h : 1 ≤ v ∧ v ≤ n / 2 <;> simp [h] <;> omega
  refine ⟨fun v hv => ?_, by simp [starL], ?_, ?_⟩
  · by_cases hv0 : v = 0
    · subst hv0; exact ⟨1, mem_range.2 (by omega), by simp [starA]⟩
    · exact ⟨0, mem_range.2 (by omega), by simp [starA, hv0]⟩
  · have : (range n).filter (fun v => v ≠ 0 ∧ starL n v = 1) = Icc 1 (n / 2) := by
      rw [← e1]; ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; tauto
    rw [this, Nat.card_Icc]; omega
  · rw [NS_star starA starA_isGraph (starL n) (range n) 0 1 (mem_range.2 (by omega)) hleaf hcen
      (mem_range.2 (by omega)) one_ne_zero (by simp [starL]; omega), e0, e1, Nat.card_Icc,
      Nat.card_Ioo]
    unfold F
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [if_pos (by omega)]
      have h1 : 2 * k / 2 = k := by omega
      rw [h1, show 2 * k - k - 1 = k - 1 by omega, show k + 1 - 1 - 1 = k - 1 by omega]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [pow_succ]; ring
    · rw [if_neg (by omega)]
      have h1 : (2 * k + 1) / 2 = k := by omega
      rw [h1, show 2 * k + 1 - k - 1 = k by omega, show k + 1 - 1 - 1 = k - 1 by omega]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [pow_succ]; ring


/-! ## `thm:main` (b): `(n-3)/2` disjoint edges and one path `P_3`, all-ones prescription -/

/-- the graph on `{0, …, 2m+2}`: edges `{2k, 2k+1}` (`k ≤ m`) and `{2m+1, 2m+2}`. -/
def mpA (m : ℕ) : ℕ → ℕ → ZMod 2 := fun u v =>
  if (u / 2 = v / 2 ∧ u ≠ v ∧ u ≤ 2 * m + 1 ∧ v ≤ 2 * m + 1) ∨
      (u = 2 * m + 1 ∧ v = 2 * m + 2) ∨ (u = 2 * m + 2 ∧ v = 2 * m + 1) then 1 else 0

lemma mpA_isGraph (m : ℕ) : IsGraph (mpA m) where
  symm u v := by
    unfold mpA
    by_cases h : (u / 2 = v / 2 ∧ u ≠ v ∧ u ≤ 2 * m + 1 ∧ v ≤ 2 * m + 1) ∨
      (u = 2 * m + 1 ∧ v = 2 * m + 2) ∨ (u = 2 * m + 2 ∧ v = 2 * m + 1)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  diag v := by simp [mpA]; omega

lemma NS_edge (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (a b : α) (hab : a ≠ b)
    (h1 : A a b = 1) (ha : ℓ a = 1) : NS A ℓ {a, b} = 2 := by
  have hred : RedLeaf A ℓ {a, b} a b := by
    refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), hab,
      fun u hu => ?_, ha⟩
    rcases mem_insert.1 hu with rfl | hu
    · simp [hA.diag, hab]
    · rw [mem_singleton] at hu; subst hu; simp [h1]
  rw [pair_leaf A hA ℓ _ a b hred]
  have : (({a, b} : Finset α).erase a).erase b = ∅ := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton, notMem_empty, iff_false]; tauto
  rw [this, NS_empty, NS_empty]

lemma NS_matching (m k : ℕ) (hk : k ≤ m + 1) : NS (mpA m) (fun _ => 1) (range (2 * k)) = 2 ^ k := by
  induction k with
  | zero => simp [NS_empty]
  | succ k ih =>
    have e : range (2 * (k + 1)) = range (2 * k) ∪ {2 * k, 2 * k + 1} := by
      ext x; simp only [mem_range, mem_union, mem_insert, mem_singleton]; omega
    rw [e, NS_union (mpA m) (mpA_isGraph m) _ _ _ ?_ ?_, ih (by omega),
      NS_edge (mpA m) (mpA_isGraph m) _ _ _ (by omega) ?_ rfl, pow_succ]
    · simp only [mpA]; rw [if_pos (by omega)]
    · rw [disjoint_left]; intro x hx; simp only [mem_range] at hx
      simp only [mem_insert, mem_singleton]; omega
    · intro u hu v hv; simp only [mem_range] at hu; simp only [mem_insert, mem_singleton] at hv
      simp only [mpA]; rw [if_neg (by omega)]

/-- `thm:main` (b), odd `n = 2m+3`: `m` disjoint edges and one `P_3`, all labels `1`, has no
isolated vertex and attains `F(n)`. Faithful. -/
theorem tight_matching_P3 (m : ℕ) :
    NoIso (mpA m) (range (2 * m + 3)) ∧ NS (mpA m) (fun _ => 1) (range (2 * m + 3)) = F (2 * m + 3) := by
  constructor
  · intro v hv
    rw [mem_range] at hv
    by_cases h1 : v = 2 * m + 2
    · exact ⟨2 * m + 1, mem_range.2 (by omega), by simp [mpA]; omega⟩
    · by_cases h2 : v % 2 = 0
      · exact ⟨v + 1, mem_range.2 (by omega), by simp only [mpA]; rw [if_pos (by omega)]; decide⟩
      · exact ⟨v - 1, mem_range.2 (by omega), by simp only [mpA]; rw [if_pos (by omega)]; decide⟩
  · have e : range (2 * m + 3) = range (2 * m) ∪ {2 * m, 2 * m + 1, 2 * m + 2} := by
      ext x; simp only [mem_range, mem_union, mem_insert, mem_singleton]; omega
    rw [e, NS_union (mpA m) (mpA_isGraph m) _ _ _ ?_ ?_, NS_matching m m (by omega)]
    · -- the path `2m – 2m+1 – 2m+2`
      have hred : RedLeaf (mpA m) (fun _ => 1) {2 * m, 2 * m + 1, 2 * m + 2} (2 * m) (2 * m + 1) := by
        refine ⟨by simp, by simp, by omega, fun u hu => ?_, rfl⟩
        simp only [mem_insert, mem_singleton] at hu
        simp only [mpA]
        rcases hu with rfl | rfl | rfl
        · rw [if_neg (by omega)]; simp
        · rw [if_pos (by omega)]; simp
        · rw [if_neg (by omega)]; simp
      rw [pair_leaf (mpA m) (mpA_isGraph m) _ _ _ _ hred]
      have eR : (({2 * m, 2 * m + 1, 2 * m + 2} : Finset ℕ).erase (2 * m)).erase (2 * m + 1)
          = {2 * m + 2} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]; omega
      rw [eR, NS_all_iso _ (mpA_isGraph m) _ _ (fun u hu v hv => by
          rw [mem_singleton] at hu hv; subst hu; subst hv; exact (mpA_isGraph m).diag _),
        NS_all_iso _ (mpA_isGraph m) _ _ (fun u hu v hv => by
          rw [mem_singleton] at hu hv; subst hu; subst hv; exact (mpA_isGraph m).diag _)]
      have h1 : mpA m (2 * m + 1) (2 * m + 2) = 1 := by simp [mpA]
      rw [filter_singleton, filter_singleton, if_neg (by decide), h1, if_pos (by decide)]
      unfold F
      rw [if_neg (by omega), show (2 * m + 3) / 2 - 1 = m by omega]
      simp; ring
    · rw [disjoint_left]; intro x hx; simp only [mem_range] at hx
      simp only [mem_insert, mem_singleton]; omega
    · intro u hu v hv; simp only [mem_range] at hu; simp only [mem_insert, mem_singleton] at hv
      simp only [mpA]; rw [if_neg (by omega)]

end Fs
end ParitySets

#print axioms ParitySets.Fs.NS_union
#print axioms ParitySets.Fs.lemF_i
#print axioms ParitySets.Fs.lemF_ii
#print axioms ParitySets.Fs.lemF_iii
#print axioms ParitySets.Fs.lemF_iv
#print axioms ParitySets.Fs.lemF_v
#print axioms ParitySets.Fs.equality_pair
#print axioms ParitySets.Fs.equality_noRed
#print axioms ParitySets.Fs.equality_even_has_red
#print axioms ParitySets.Fs.cor_union
#print axioms ParitySets.Fs.NS_star
#print axioms ParitySets.Fs.tight_star
#print axioms ParitySets.Fs.tight_matching_P3
