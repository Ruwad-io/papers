/-
# Article A1 — corollaries of the entropy lemma: triples (`cor:E1`) and pairs (`cor:E2`)
-/
import TropicalSpanningTrees.A_STEnt

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace TropicalSpanningTrees.A

/-! ### Counting supersets of a fixed set of blocks -/

theorem card_superset (m k : ℕ) (J : Finset (Fin m)) (hJk : J.card ≤ k) :
    ((powersetCard k (univ : Finset (Fin m))).filter (fun K => J ⊆ K)).card =
      (m - J.card).choose (k - J.card) := by
  have h : ((powersetCard k (univ : Finset (Fin m))).filter (fun K => J ⊆ K)).card =
      (powersetCard (k - J.card) (univ \ J)).card := by
    refine card_nbij' (fun K => K \ J) (fun K => K ∪ J) ?_ ?_ ?_ ?_
    · intro K hK
      simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hK
      simp only [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
      rw [card_sdiff_of_subset hK.2, hK.1]
    · intro K hK
      simp only [mem_coe, mem_powersetCard] at hK
      simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨?_, subset_union_right⟩
      have hd : Disjoint K J := by
        rw [disjoint_left]; intro x hx hxJ; have := hK.1 hx; simp [hxJ] at this
      rw [card_union_of_disjoint hd, hK.2]; omega
    · intro K hK
      simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hK
      exact sdiff_union_of_subset hK.2
    · intro K hK
      simp only [mem_coe, mem_powersetCard] at hK
      have hd : Disjoint K J := by
        rw [disjoint_left]; intro x hx hxJ; have := hK.1 hx; simp [hxJ] at this
      exact union_sdiff_cancel_right hd
  rw [h, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

/-- `C(m,k) (k)_q ≤ C(m-j, k-j) (m)_q` for `j ≤ q`, `j ≤ k ≤ m`: a fixed set of `j ≤ q` blocks lies in a
uniform `k`-set of blocks with probability `(k)_j/(m)_j ≥ (k)_q/(m)_q`. -/
theorem superset_ratio {j q k m : ℕ} (hjq : j ≤ q) (hjk : j ≤ k) (hkm : k ≤ m) :
    m.choose k * k.descFactorial q ≤ (m - j).choose (k - j) * m.descFactorial q := by
  have e1 := Nat.choose_mul (n := m) (k := k) (s := j) hjk
  have e2 : k.descFactorial q = (k - j).descFactorial (q - j) * k.descFactorial j :=
    (Nat.descFactorial_mul_descFactorial hjq).symm
  have e3 : m.descFactorial q = (m - j).descFactorial (q - j) * m.descFactorial j :=
    (Nat.descFactorial_mul_descFactorial hjq).symm
  have e4 := Nat.descFactorial_eq_factorial_mul_choose k j
  have e5 := Nat.descFactorial_eq_factorial_mul_choose m j
  have hle : (k - j).descFactorial (q - j) ≤ (m - j).descFactorial (q - j) :=
    Nat.descFactorial_le _ (by omega)
  rw [e2, e3, e4, e5]
  calc m.choose k * ((k - j).descFactorial (q - j) * (j.factorial * k.choose j))
      = j.factorial * (k - j).descFactorial (q - j) * (m.choose k * k.choose j) := by ring
    _ = j.factorial * (k - j).descFactorial (q - j) * (m.choose j * (m - j).choose (k - j)) := by
        rw [e1]
    _ ≤ j.factorial * (m - j).descFactorial (q - j) * (m.choose j * (m - j).choose (k - j)) := by
        gcongr
    _ = (m - j).choose (k - j) * ((m - j).descFactorial (q - j) * (j.factorial * m.choose j)) := by
        ring

/-! ### Patterns with a prescribed entry -/

section Pattern

variable {n ℓ : ℕ}

theorem card_entry_eq (r : Fin ℓ) (v w : Fin n) :
    ((Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v)).card =
      ((Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = w)).card := by
  refine card_nbij' (fun t => Equiv.swap v w ∘ t) (fun t => Equiv.swap v w ∘ t) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [coe_filter, Xs, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    refine ⟨⟨(Equiv.injective _).comp ht.1.1, fun _ => trivial⟩, ?_⟩
    simp [ht.2]
  · intro t ht
    simp only [coe_filter, Xs, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    refine ⟨⟨(Equiv.injective _).comp ht.1.1, fun _ => trivial⟩, ?_⟩
    simp [ht.2]
  · intro t _; funext r; simp
  · intro t _; funext r; simp

theorem card_entry (r : Fin ℓ) (v : Fin n) :
    n * ((Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v)).card = n.descFactorial ℓ := by
  have h := card_eq_sum_card_fiberwise (s := Xs ℓ (univ : Finset (Fin n))) (t := univ)
    (f := fun t => t r) (fun _ _ => mem_univ _)
  rw [card_Xs, card_univ, Fintype.card_fin] at h
  rw [h, sum_congr rfl (fun w _ => card_entry_eq r w v), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Injective `ℓ`-tuples with some entry outside `S` number at most `ℓ |Sᶜ| (n)_ℓ / n`. -/
theorem card_outside (S : Finset (Fin n)) :
    n * ((Xs ℓ (univ : Finset (Fin n))).filter (fun t => ¬ ∀ r, t r ∈ S)).card ≤
      ℓ * (n - S.card) * n.descFactorial ℓ := by
  have hsub : (Xs ℓ (univ : Finset (Fin n))).filter (fun t => ¬ ∀ r, t r ∈ S) ⊆
      (univ : Finset (Fin ℓ)).biUnion (fun r => (univ \ S).biUnion
        (fun v => (Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v))) := by
    intro t ht
    rw [mem_filter] at ht
    push Not at ht
    obtain ⟨r, hr⟩ := ht.2
    simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, mem_filter]
    exact ⟨r, t r, hr, ht.1, rfl⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := (univ : Finset (Fin ℓ))) (t := fun r => (univ \ S).biUnion
        (fun v => (Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v)))
  have h3 : ∀ r : Fin ℓ, n * ((univ \ S).biUnion
        (fun v => (Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v))).card ≤
        (n - S.card) * n.descFactorial ℓ := by
    intro r
    have := card_biUnion_le (s := univ \ S)
      (t := fun v => (Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v))
    calc n * _ ≤ n * ∑ v ∈ univ \ S, ((Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v)).card :=
          Nat.mul_le_mul_left _ this
      _ = ∑ v ∈ univ \ S, n.descFactorial ℓ := by rw [mul_sum]; exact sum_congr rfl fun v _ => card_entry r v
      _ = (n - S.card) * n.descFactorial ℓ := by
          rw [sum_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  calc n * _ ≤ n * ∑ r : Fin ℓ, ((univ \ S).biUnion
        (fun v => (Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v))).card :=
        Nat.mul_le_mul_left _ (h1.trans h2)
    _ = ∑ r : Fin ℓ, n * ((univ \ S).biUnion
        (fun v => (Xs ℓ (univ : Finset (Fin n))).filter (fun t => t r = v))).card := by rw [mul_sum]
    _ ≤ ∑ _r : Fin ℓ, (n - S.card) * n.descFactorial ℓ := sum_le_sum fun r _ => h3 r
    _ = ℓ * (n - S.card) * n.descFactorial ℓ := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

end Pattern

/-! ### Blocks met by a pattern -/

section Blocks

variable {n ℓ m : ℕ}

theorem NW_le (W : Finset (Fin ℓ → Fin n)) (U : Finset (Fin n)) : NW W U ≤ (Xs ℓ U).card := by
  unfold NW
  exact card_le_card_of_injOn id (fun t ht => (mem_filter.1 ht).2) (fun _ _ _ _ h => h)

theorem aW_le_one (W : Finset (Fin ℓ → Fin n)) (U : Finset (Fin n)) : aW W U ≤ 1 := by
  unfold aW
  rcases Nat.eq_zero_or_pos (Xs ℓ U).card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast NW_le W U

theorem EK_le_one (W : Finset (Fin ℓ → Fin n)) (Z : Fin m → Fin ℓ → Fin n) {k : ℕ} (hk : k ≤ m) :
    EK W Z k ≤ 1 := by
  unfold EK
  have hc : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [div_le_one hc]
  calc ∑ K ∈ powersetCard k (univ : Finset (Fin m)), aW W (rngK Z K)
      ≤ ∑ K ∈ powersetCard k (univ : Finset (Fin m)), (1 : ℝ) := sum_le_sum fun K _ => aW_le_one W _
    _ = m.choose k := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin]; simp

/-- The blocks of `Z` that contain an entry of `t`. -/
def blocksOf (Z : Fin m → Fin ℓ → Fin n) (t : Fin ℓ → Fin n) : Finset (Fin m) :=
  univ.filter (fun j => ∃ r, t r ∈ univ.image (Z j))

theorem card_blocksOf {Z : Fin m → Fin ℓ → Fin n} (hZ : InjZ Z) (t : Fin ℓ → Fin n) :
    (blocksOf Z t).card ≤ ℓ := by
  have hsub : blocksOf Z t ⊆ (univ : Finset (Fin ℓ)).biUnion
      (fun r => univ.filter (fun j => t r ∈ univ.image (Z j))) := by
    intro j hj
    simp only [blocksOf, mem_filter, mem_univ, true_and] at hj
    obtain ⟨r, hr⟩ := hj
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨r, hr⟩
  have hone : ∀ r, (univ.filter (fun j => t r ∈ univ.image (Z j))).card ≤ 1 := by
    intro r
    rw [card_le_one]
    intro j hj j' hj'
    simp only [mem_filter, mem_univ, true_and, mem_image] at hj hj'
    obtain ⟨s, hs⟩ := hj
    obtain ⟨s', hs'⟩ := hj'
    have := hZ (a₁ := (j, s)) (a₂ := (j', s')) (by simp only; rw [hs, hs'])
    exact (Prod.mk.injEq _ _ _ _ ▸ this).1
  calc (blocksOf Z t).card ≤ _ := card_le_card hsub
    _ ≤ ∑ r : Fin ℓ, (univ.filter (fun j => t r ∈ univ.image (Z j))).card := card_biUnion_le
    _ ≤ ∑ _r : Fin ℓ, 1 := sum_le_sum fun r _ => hone r
    _ = ℓ := by simp

theorem mem_Xs_of_blocksOf {Z : Fin m → Fin ℓ → Fin n} {t : Fin ℓ → Fin n}
    (ht : Function.Injective t) (hin : ∀ r, t r ∈ rngK Z univ) {K : Finset (Fin m)}
    (hK : blocksOf Z t ⊆ K) : t ∈ Xs ℓ (rngK Z K) := by
  simp only [Xs, mem_filter, mem_univ, true_and]
  refine ⟨ht, fun r => ?_⟩
  have := hin r
  simp only [rngK, mem_biUnion, mem_univ, true_and] at this ⊢
  obtain ⟨j, hj⟩ := this
  exact ⟨j, hK (by simp only [blocksOf, mem_filter, mem_univ, true_and]; exact ⟨r, hj⟩), hj⟩

/-- `∑_K |F ∩ 𝒳(U(Z,K))| · (m)_ℓ ≥ |F'| · C(m,k) (k)_ℓ`, where `F'` is the set of patterns of `F` with
all entries in the blocks of `Z`. -/
theorem sumK_ge {Z : Fin m → Fin ℓ → Fin n} (hZ : InjZ Z) (F : Finset (Fin ℓ → Fin n))
    (hFinj : ∀ t ∈ F, Function.Injective t) {k : ℕ} (hℓk : ℓ ≤ k) (hkm : k ≤ m) :
    (F.filter (fun t => ∀ r, t r ∈ rngK Z univ)).card * (m.choose k * k.descFactorial ℓ) ≤
      (∑ K ∈ powersetCard k (univ : Finset (Fin m)), (F.filter (fun t => t ∈ Xs ℓ (rngK Z K))).card) *
        m.descFactorial ℓ := by
  set F' := F.filter (fun t => ∀ r, t r ∈ rngK Z univ)
  have hswap : ∑ K ∈ powersetCard k (univ : Finset (Fin m)),
      (F.filter (fun t => t ∈ Xs ℓ (rngK Z K))).card =
      ∑ t ∈ F, ((powersetCard k (univ : Finset (Fin m))).filter (fun K => t ∈ Xs ℓ (rngK Z K))).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hswap, sum_mul]
  calc F'.card * (m.choose k * k.descFactorial ℓ)
      = ∑ t ∈ F', m.choose k * k.descFactorial ℓ := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ t ∈ F', ((powersetCard k (univ : Finset (Fin m))).filter
          (fun K => t ∈ Xs ℓ (rngK Z K))).card * m.descFactorial ℓ := by
        refine sum_le_sum fun t ht => ?_
        have ht' := mem_filter.1 ht
        have hJ := card_blocksOf hZ t
        calc m.choose k * k.descFactorial ℓ
            ≤ (m - (blocksOf Z t).card).choose (k - (blocksOf Z t).card) * m.descFactorial ℓ :=
              superset_ratio hJ (hJ.trans hℓk) hkm
          _ = ((powersetCard k (univ : Finset (Fin m))).filter
                (fun K => blocksOf Z t ⊆ K)).card * m.descFactorial ℓ := by
              rw [card_superset m k _ (hJ.trans hℓk)]
          _ ≤ _ := by
              apply Nat.mul_le_mul_right
              apply card_le_card
              intro K hK
              rw [mem_filter] at hK ⊢
              exact ⟨hK.1, mem_Xs_of_blocksOf (hFinj t ht'.1) ht'.2 hK.2⟩
    _ ≤ ∑ t ∈ F, ((powersetCard k (univ : Finset (Fin m))).filter
          (fun K => t ∈ Xs ℓ (rngK Z K))).card * m.descFactorial ℓ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

end Blocks

/-! ### `cor:E1` (Triples) -/

/-- `β_k = 27 (k)_3 / (3k)_3`. -/
noncomputable def betaE1 (k : ℕ) : ℝ := 27 * (k.descFactorial 3 : ℝ) / ((3 * k).descFactorial 3 : ℝ)

theorem descFactorial_three (x : ℕ) (hx : 2 ≤ x) :
    (x.descFactorial 3 : ℝ) = x * (x - 1) * (x - 2) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
  push_cast [Nat.cast_sub (by omega : 2 ≤ x), Nat.cast_sub (by omega : 1 ≤ x)]
  ring

theorem betaE1_eq {k : ℕ} (hk : 1 ≤ k) :
    betaE1 k = (k - 1) * (k - 2) / ((k - 1 / 3) * (k - 2 / 3)) := by
  unfold betaE1
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this; norm_num [Nat.descFactorial]
  rw [descFactorial_three k h, descFactorial_three (3 * k) (by omega)]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast h
  have h1 : (k : ℝ) - 1 / 3 ≠ 0 := by linarith
  have h2 : (k : ℝ) - 2 / 3 ≠ 0 := by linarith
  have h0 : (k : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

theorem betaE1_le_one (k : ℕ) : betaE1 k ≤ 1 := by
  unfold betaE1
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> norm_num [Nat.descFactorial]
  rw [descFactorial_three k h, descFactorial_three (3 * k) (by omega)]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast h
  have hpos : (0 : ℝ) < 3 * (k : ℝ) * (3 * k - 1) * (3 * k - 2) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  push_cast
  rw [div_le_one hpos]; nlinarith

theorem betaE1_nonneg (k : ℕ) : 0 ≤ betaE1 k := by unfold betaE1; positivity

/-- `β_k ≥ 1 - 2/(k-1)` for `k ≥ 2`. -/
theorem betaE1_ge {k : ℕ} (hk : 2 ≤ k) : 1 - 2 / ((k : ℝ) - 1) ≤ betaE1 k := by
  rw [betaE1_eq (by omega)]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [show (1 : ℝ) - 2 / (k - 1) = (k - 3) / (k - 1) by field_simp; ring]
  rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith

theorem three_descFactorial (m : ℕ) : 27 * m.descFactorial 3 ≤ (3 * m).descFactorial 3 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m <;> simp [Nat.descFactorial]
  have h1 := descFactorial_three m h
  have h2 := descFactorial_three (3 * m) (by omega)
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h
  have : (27 * m.descFactorial 3 : ℝ) ≤ ((3 * m).descFactorial 3 : ℝ) := by
    rw [h2]; push_cast; rw [h1]; nlinarith
  exact_mod_cast this

theorem aW_compl {n ℓ : ℕ} (F : Finset (Fin ℓ → Fin n)) (U : Finset (Fin n))
    (hU : 0 < (Xs ℓ U).card) :
    aW ((Xs ℓ (univ : Finset (Fin n))).filter (fun t => t ∉ F)) U =
      1 - ((F.filter (fun t => t ∈ Xs ℓ U)).card : ℝ) / (Xs ℓ U).card := by
  unfold aW NW
  have hsub : Xs ℓ U ⊆ Xs ℓ (univ : Finset (Fin n)) := by
    intro t ht; simp only [Xs, mem_filter, mem_univ, true_and] at ht ⊢; exact ⟨ht.1, fun _ => trivial⟩
  have e1 : ((Xs ℓ (univ : Finset (Fin n))).filter (fun t => t ∉ F)).filter (fun z => z ∈ Xs ℓ U) =
      (Xs ℓ U).filter (fun t => t ∉ F) := by
    ext t; simp only [mem_filter]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨hsub h2, h1⟩, h2⟩
  have e2 : (F.filter (fun t => t ∈ Xs ℓ U)).card = ((Xs ℓ U).filter (fun t => t ∈ F)).card := by
    congr 1; ext t; simp only [mem_filter]; tauto
  have e3 := card_filter_add_card_filter_not (s := Xs ℓ U) (p := fun t => t ∈ F)
  rw [e1, e2]
  have hU' : ((Xs ℓ U).card : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  field_simp
  have : (((Xs ℓ U).filter (fun t => t ∉ F)).card : ℝ) =
      (Xs ℓ U).card - ((Xs ℓ U).filter (fun t => t ∈ F)).card := by
    rw [← e3]; push_cast; ring
  rw [this]

/-- **`cor:E1` (Triples).**  `t = 1`, `|V| = n`, `m = ⌊n/3⌋`, `r₀ = n - 3m`, blocks
`I_j = (3j, 3j+1, 3j+2)` (`j < m`, numbering from `0`).  Let `𝓕` be a set of ordered triples of
distinct elements with `|𝓕| ≥ f (n)_3`.  Then the number of arrangements `σ` such that no block
triple belongs to `𝓕` is at most `n! ∏_{k=3}^m (1 - c β_k)`, with `c = max(0, f - 3r₀/n)` and
`β_k = 27 (k)_3/(3k)_3` (see `betaE1_eq`, `betaE1_ge` for the two other expressions of `β_k`). -/
theorem corE1 (n : ℕ) (F : Finset (Fin 3 → Fin n)) (hFinj : ∀ t ∈ F, Function.Injective t)
    (f : ℝ) (hF : f * n.descFactorial 3 ≤ F.card) :
    ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ j : Fin (n / 3), blk (Nat.mul_div_le n 3) σ j ∉ F)).card : ℝ) ≤
      n.factorial * ∏ k ∈ Ico 3 (n / 3 + 1),
        (1 - max 0 (f - 3 * ((n - 3 * (n / 3) : ℕ) : ℝ) / n) * betaE1 k) := by
  set m := n / 3
  have hL : 3 * m ≤ n := Nat.mul_div_le n 3
  set r0 := n - 3 * m
  set c := max 0 (f - 3 * (r0 : ℝ) / n)
  set W := (Xs 3 (univ : Finset (Fin n))).filter (fun t => t ∉ F)
  have hblkX : ∀ σ : Equiv.Perm (Fin n), ∀ j, blk hL σ j ∈ Xs 3 (univ : Finset (Fin n)) := by
    intro σ j
    simp only [Xs, mem_filter, mem_univ, true_and]
    refine ⟨fun r s h => ?_, fun _ => trivial⟩
    have := InjZ_blk hL σ (a₁ := (j, r)) (a₂ := (j, s)) h
    simpa using this
  have hSigma : univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin m, blk hL σ j ∉ F) =
      univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin m, blk hL σ j ∈ W) := by
    ext σ; simp only [mem_filter, mem_univ, true_and, W]
    exact ⟨fun h j => ⟨hblkX σ j, h j⟩, fun h j => (h j).2⟩
  -- the product, written with `A k = 1` for `k < 3`
  set A : ℕ → ℝ := fun k => if 3 ≤ k then 1 - c * betaE1 k else 1
  have hprod : ∏ k ∈ range m, A (k + 1) = ∏ k ∈ Ico 3 (m + 1), (1 - c * betaE1 k) := by
    have e : ∏ k ∈ range m, A (k + 1) =
        ∏ k ∈ (range m).filter (fun k => 3 ≤ k + 1), (1 - c * betaE1 (k + 1)) := by
      rw [prod_filter]
    rw [e]
    refine prod_nbij' (fun k => k + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_coe, mem_filter, mem_range, mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [mem_coe, mem_filter, mem_range, mem_Ico] at hk ⊢; omega
    · intro k _; simp
    · intro k hk; simp only [mem_coe, mem_Ico] at hk; omega
    · intro k _; rfl
  rw [hSigma, ← hprod]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  -- nonnegativity of the right-hand side
  have hc1 : m ≥ 3 → c ≤ 1 := by
    intro hm
    have hn3 : 3 ≤ n := by omega
    have hd : (0 : ℝ) < n.descFactorial 3 := by exact_mod_cast Nat.descFactorial_pos.2 hn3
    have hFle : (F.card : ℝ) ≤ n.descFactorial 3 := by
      have : F ⊆ Xs 3 (univ : Finset (Fin n)) := by
        intro t ht; simp only [Xs, mem_filter, mem_univ, true_and]; exact ⟨hFinj t ht, fun _ => trivial⟩
      have := card_le_card this
      rw [card_Xs, card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hf1 : f ≤ 1 := by
      by_contra h; push Not at h
      have : (n.descFactorial 3 : ℝ) < f * n.descFactorial 3 := by nlinarith
      linarith
    have : 0 ≤ 3 * (r0 : ℝ) / n := by positivity
    simp only [c]; apply max_le (by norm_num); linarith
  have hA0 : 0 ≤ ∏ k ∈ range m, A (k + 1) := by
    refine prod_nonneg fun k hk => ?_
    simp only [A]
    split_ifs with h3
    · have := betaE1_le_one (k + 1)
      have := betaE1_nonneg (k + 1)
      have := hc1 (by have := mem_range.1 hk; omega)
      have hc0 : 0 ≤ c := le_max_left _ _
      nlinarith
    · norm_num
  by_cases hne : ∃ σ : Equiv.Perm (Fin n), ∀ j, blk hL σ j ∈ W
  swap
  · push Not at hne
    have : univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin m, blk hL σ j ∈ W) = ∅ := by
      ext σ; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun h => by obtain ⟨j, hj⟩ := hne σ; exact hj (h j)
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg hf.le hA0
  rw [← div_le_iff₀' hf]
  refine lemE hL W A ?_ hne
  intro σ hσ k hk1 hkm
  simp only [A]
  split_ifs with h3
  swap
  · exact EK_le_one W _ hkm
  -- the main case `k ≥ 3`
  set Z := blk hL σ
  have hZ : InjZ Z := InjZ_blk hL σ
  have hD : ∀ K ∈ powersetCard k (univ : Finset (Fin m)),
      (Xs 3 (rngK Z K)).card = (3 * k).descFactorial 3 := by
    intro K hK; rw [card_Xs, card_rngK hZ, (mem_powersetCard.1 hK).2]
  have hDpos : (0 : ℝ) < (3 * k).descFactorial 3 := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  have hC : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  set S := ∑ K ∈ powersetCard k (univ : Finset (Fin m)),
    (((F.filter (fun t => t ∈ Xs 3 (rngK Z K))).card : ℕ) : ℝ)
  have hEK : EK W Z k = 1 - S / ((m.choose k : ℝ) * (3 * k).descFactorial 3) := by
    unfold EK
    rw [sum_congr rfl fun K hK => aW_compl F (rngK Z K) (by rw [hD K hK]; exact Nat.descFactorial_pos.2 (by omega))]
    rw [sum_sub_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sum_congr rfl fun K hK => by rw [hD K hK], ← sum_div]
    field_simp
    rfl
  rw [hEK]
  -- lower bound for `S`
  have hS : 27 * c * (k.descFactorial 3 : ℝ) * m.choose k ≤ S := by
    by_cases hc0 : c = 0
    · rw [hc0]; simp only [mul_zero, zero_mul]; exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hcdef : c = f - 3 * (r0 : ℝ) / n := by
      have := le_max_left 0 (f - 3 * (r0 : ℝ) / n)
      rcases max_choice 0 (f - 3 * (r0 : ℝ) / n) with h | h
      · exact absurd h hc0
      · exact h
    have hn : (0 : ℝ) < n := by
      have : 3 ≤ n := by omega
      exact_mod_cast (by omega : 0 < n)
    have hkey := sumK_ge hZ F hFinj (ℓ := 3) (le_refl 3 |>.trans h3) hkm
    -- `|F'| ≥ c (n)_3`
    set F' := F.filter (fun t => ∀ r, t r ∈ rngK Z univ)
    have hout := card_outside (ℓ := 3) (n := n) (rngK Z univ)
    rw [card_rngK hZ, card_univ, Fintype.card_fin] at hout
    have hsplit : F.card ≤ F'.card +
        ((Xs 3 (univ : Finset (Fin n))).filter (fun t => ¬ ∀ r, t r ∈ rngK Z univ)).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro t ht
      rw [mem_union]
      by_cases hin : ∀ r, t r ∈ rngK Z univ
      · left; exact mem_filter.2 ⟨ht, hin⟩
      · right
        refine mem_filter.2 ⟨?_, hin⟩
        simp only [Xs, mem_filter, mem_univ, true_and]; exact ⟨hFinj t ht, fun _ => trivial⟩
    have hF' : c * (n.descFactorial 3 : ℝ) ≤ F'.card := by
      have h1 : (n : ℝ) * ((Xs 3 (univ : Finset (Fin n))).filter
          (fun t => ¬ ∀ r, t r ∈ rngK Z univ)).card ≤ 3 * r0 * n.descFactorial 3 := by
        exact_mod_cast hout
      have h2 : (F.card : ℝ) ≤ F'.card + ((Xs 3 (univ : Finset (Fin n))).filter
          (fun t => ¬ ∀ r, t r ∈ rngK Z univ)).card := by exact_mod_cast hsplit
      rw [hcdef]
      have h3' : ((Xs 3 (univ : Finset (Fin n))).filter
          (fun t => ¬ ∀ r, t r ∈ rngK Z univ)).card ≤ 3 * (r0 : ℝ) / n * n.descFactorial 3 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn]; linarith
      nlinarith
    have hm3 : (0 : ℝ) < m.descFactorial 3 := by exact_mod_cast Nat.descFactorial_pos.2 (by omega)
    have h27 : (27 * m.descFactorial 3 : ℝ) ≤ n.descFactorial 3 := by
      have := (three_descFactorial m).trans (Nat.descFactorial_le 3 hL)
      exact_mod_cast this
    have hkey' : (F'.card : ℝ) * (m.choose k * k.descFactorial 3) ≤ S * m.descFactorial 3 := by
      have : ((F'.card * (m.choose k * k.descFactorial 3) : ℕ) : ℝ) ≤
          ((∑ K ∈ powersetCard k (univ : Finset (Fin m)),
            (F.filter (fun t => t ∈ Xs 3 (rngK Z K))).card) * m.descFactorial 3 : ℕ) := by
        exact_mod_cast hkey
      push_cast at this; exact this
    have hc0' : 0 ≤ c := le_max_left _ _
    have hck : 0 ≤ c * ((m.choose k : ℝ) * k.descFactorial 3) := by positivity
    have : 27 * c * (k.descFactorial 3 : ℝ) * m.choose k * m.descFactorial 3 ≤ S * m.descFactorial 3 := by
      calc 27 * c * (k.descFactorial 3 : ℝ) * m.choose k * m.descFactorial 3
          = (27 * m.descFactorial 3) * (c * (m.choose k * k.descFactorial 3)) := by ring
        _ ≤ n.descFactorial 3 * (c * (m.choose k * k.descFactorial 3)) :=
            mul_le_mul_of_nonneg_right h27 hck
        _ = (c * n.descFactorial 3) * (m.choose k * k.descFactorial 3) := by ring
        _ ≤ F'.card * (m.choose k * k.descFactorial 3) :=
            mul_le_mul_of_nonneg_right hF' (by positivity)
        _ ≤ S * m.descFactorial 3 := hkey'
    exact le_of_mul_le_mul_right this hm3
  -- conclusion
  have : c * betaE1 k ≤ S / ((m.choose k : ℝ) * (3 * k).descFactorial 3) := by
    unfold betaE1
    rw [le_div_iff₀ (by positivity)]
    calc c * (27 * (k.descFactorial 3 : ℝ) / ((3 * k).descFactorial 3)) *
          ((m.choose k : ℝ) * (3 * k).descFactorial 3)
        = 27 * c * (k.descFactorial 3 : ℝ) * m.choose k := by field_simp
      _ ≤ S := hS
  linarith


/-! ### `cor:E2` (Pairs) -/

section Pairs

variable {n m : ℕ}

theorem blocksOf_subset {ℓ : ℕ} {Z : Fin m → Fin ℓ → Fin n} (hZ : InjZ Z) {t : Fin ℓ → Fin n}
    {K : Finset (Fin m)} (ht : t ∈ Xs ℓ (rngK Z K)) : blocksOf Z t ⊆ K := by
  intro j hj
  simp only [blocksOf, mem_filter, mem_univ, true_and, mem_image] at hj
  obtain ⟨r, s, hs⟩ := hj
  simp only [Xs, mem_filter, mem_univ, true_and, rngK, mem_biUnion, mem_image] at ht
  obtain ⟨j', hj', s', hs'⟩ := ht.2 r
  have := hZ (a₁ := (j, s)) (a₂ := (j', s')) (by simp only; rw [hs, hs'])
  have hj := congrArg Prod.fst this
  simp only at hj
  rw [hj]; exact hj'

theorem blocksOf_nonempty {ℓ : ℕ} (hℓ : 0 < ℓ) {Z : Fin m → Fin ℓ → Fin n} {t : Fin ℓ → Fin n}
    {K : Finset (Fin m)} (ht : t ∈ Xs ℓ (rngK Z K)) : (blocksOf Z t).Nonempty := by
  simp only [Xs, mem_filter, mem_univ, true_and, rngK, mem_biUnion] at ht
  obtain ⟨j, -, hj⟩ := ht.2 ⟨0, hℓ⟩
  exact ⟨j, by simp only [blocksOf, mem_filter, mem_univ, true_and]; exact ⟨⟨0, hℓ⟩, hj⟩⟩

/-- Ordered pairs `(x, y)` of distinct elements with `xy ∈ G₀`. -/
def Wpairs (G0 : Finset (Sym2 (Fin n))) : Finset (Fin 2 → Fin n) :=
  (Xs 2 (univ : Finset (Fin n))).filter (fun z => s(z 0, z 1) ∈ G0)

theorem card_Wpairs (G0 : Finset (Sym2 (Fin n))) : (Wpairs G0).card ≤ 2 * G0.card := by
  refine (card_le_mul_card_image (f := fun z : Fin 2 → Fin n => s(z 0, z 1)) (Wpairs G0) 2 ?_).trans ?_
  · intro e _
    refine Sym2.ind (fun x y => ?_) e
    have hsub : (Wpairs G0).filter (fun z : Fin 2 → Fin n => s(z 0, z 1) = s(x, y)) ⊆
        ({(![x, y] : Fin 2 → Fin n), (![y, x] : Fin 2 → Fin n)} : Finset (Fin 2 → Fin n)) := by
      intro z hz
      simp only [mem_filter, Sym2.eq_iff] at hz
      simp only [mem_insert, mem_singleton]
      rcases hz.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; funext r; fin_cases r <;> simp [h0, h1]
      · right; funext r; fin_cases r <;> simp [h0, h1]
    exact (card_le_card hsub).trans card_le_two
  · apply Nat.mul_le_mul_left
    apply card_le_card
    intro e he
    simp only [mem_image, Wpairs, mem_filter] at he
    obtain ⟨z, ⟨-, hz⟩, rfl⟩ := he
    exact hz

/-- At most `2m` injective pairs have both entries in one block. -/
theorem card_one_block {Z : Fin m → Fin 2 → Fin n} (_hZ : InjZ Z) (W : Finset (Fin 2 → Fin n)) :
    (W.filter (fun z => (blocksOf Z z).card = 1 ∧ z ∈ Xs 2 (rngK Z univ))).card ≤ 2 * m := by
  have hsub : W.filter (fun z => (blocksOf Z z).card = 1 ∧ z ∈ Xs 2 (rngK Z univ)) ⊆
      (univ : Finset (Fin m)).biUnion (fun j => Xs 2 (univ.image (Z j))) := by
    intro z hz
    rw [mem_filter] at hz
    obtain ⟨-, h1, hX⟩ := hz
    obtain ⟨j, hj⟩ := card_eq_one.1 h1
    simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨j, ?_⟩
    simp only [Xs, mem_filter, mem_univ, true_and] at hX ⊢
    refine ⟨hX.1, fun r => ?_⟩
    have := hX.2 r
    simp only [rngK, mem_biUnion, mem_univ, true_and] at this
    obtain ⟨j', hj'⟩ := this
    have : j' ∈ blocksOf Z z := by
      simp only [blocksOf, mem_filter, mem_univ, true_and]; exact ⟨r, hj'⟩
    rw [hj, mem_singleton] at this
    rwa [this] at hj'
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ j : Fin m, (Xs 2 (univ.image (Z j))).card ≤ ∑ _j : Fin m, 2 := by
        refine sum_le_sum fun j _ => ?_
        rw [card_Xs]
        have : (univ.image (Z j)).card ≤ 2 := card_image_le.trans (by simp)
        calc (univ.image (Z j)).card.descFactorial 2 ≤ (2 : ℕ).descFactorial 2 :=
              Nat.descFactorial_le _ this
          _ = 2 := by decide
    _ = 2 * m := by simp [mul_comm]

/-- The expected number of ordered `G₀`-pairs inside `U(Z, K)`: `∑_K |𝒲 ∩ 𝒳(U(Z,K))| ≤
2m C(m-1,k-1) + 2 e₀ C(m-2,k-2)`. -/
theorem sumK_pairs_le {Z : Fin m → Fin 2 → Fin n} (hZ : InjZ Z) (G0 : Finset (Sym2 (Fin n)))
    {k : ℕ} (h2k : 2 ≤ k) :
    ∑ K ∈ powersetCard k (univ : Finset (Fin m)), NW (Wpairs G0) (rngK Z K) ≤
      2 * m * (m - 1).choose (k - 1) + 2 * G0.card * (m - 2).choose (k - 2) := by
  set W := Wpairs G0
  have hswap : ∑ K ∈ powersetCard k (univ : Finset (Fin m)), NW W (rngK Z K) =
      ∑ z ∈ W, ((powersetCard k (univ : Finset (Fin m))).filter (fun K => z ∈ Xs 2 (rngK Z K))).card := by
    unfold NW
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hswap]
  -- the count for one pair
  have hz : ∀ z ∈ W, ((powersetCard k (univ : Finset (Fin m))).filter
      (fun K => z ∈ Xs 2 (rngK Z K))).card ≤
      (if (blocksOf Z z).card = 1 ∧ z ∈ Xs 2 (rngK Z univ) then (m - 1).choose (k - 1) else 0) +
      (if z ∈ W then (m - 2).choose (k - 2) else 0) := by
    intro z hzW
    by_cases hX : z ∈ Xs 2 (rngK Z univ)
    · have hJ := card_blocksOf hZ z
      have hJ0 := (blocksOf_nonempty (by norm_num) hX).card_pos
      have hle : ((powersetCard k (univ : Finset (Fin m))).filter
          (fun K => z ∈ Xs 2 (rngK Z K))).card ≤
          ((powersetCard k (univ : Finset (Fin m))).filter (fun K => blocksOf Z z ⊆ K)).card := by
        apply card_le_card; intro K hK; rw [mem_filter] at hK ⊢
        exact ⟨hK.1, blocksOf_subset hZ hK.2⟩
      rw [card_superset m k _ (by omega)] at hle
      rcases (by omega : (blocksOf Z z).card = 1 ∨ (blocksOf Z z).card = 2) with h1 | h1
      · rw [if_pos ⟨h1, hX⟩]; rw [h1] at hle; omega
      · rw [if_pos hzW]; rw [h1] at hle; omega
    · have : ((powersetCard k (univ : Finset (Fin m))).filter
          (fun K => z ∈ Xs 2 (rngK Z K))).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro K _ hK
        apply hX
        simp only [Xs, mem_filter, mem_univ, true_and, rngK, mem_biUnion] at hK ⊢
        exact ⟨hK.1, fun r => by obtain ⟨j, -, hj⟩ := hK.2 r; exact ⟨j, hj⟩⟩
      rw [this]; exact Nat.zero_le _
  refine (sum_le_sum hz).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    filter_true_of_mem (fun z hz => hz)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_one_block hZ W))
    (Nat.mul_le_mul_right _ (card_Wpairs G0))

theorem choose_id1 {m k : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    m * (m - 1).choose (k - 1) = k * m.choose k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_one_mul_choose_eq, mul_comm]

theorem choose_id2 {m k : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    m * (m - 1) * (m - 2).choose (k - 2) = k * (k - 1) * m.choose k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m' + 2 - 1 = m' + 1 by omega, show k' + 2 - 1 = k' + 1 by omega]
  have e1 := Nat.add_one_mul_choose_eq m' k'
  have e2 := Nat.add_one_mul_choose_eq (m' + 1) (k' + 1)
  calc (m' + 2) * (m' + 1) * m'.choose k' = (m' + 2) * ((m' + 1) * m'.choose k') := by ring
    _ = (m' + 2) * ((m' + 1).choose (k' + 1) * (k' + 1)) := by rw [e1]
    _ = ((m' + 2) * (m' + 1).choose (k' + 1)) * (k' + 1) := by ring
    _ = (m' + 2).choose (k' + 2) * (k' + 2) * (k' + 1) := by rw [e2]
    _ = (k' + 2) * (k' + 1) * (m' + 2).choose (k' + 2) := by ring

/-- **`cor:E2` (Pairs).**  `t = 1`, `|V| = n`, `m ≥ 2` pairs of positions `I_j = (2j, 2j+1)`
(`j < m`, `2m ≤ n`), `G₀` a set of `e₀ = |G₀|` unordered pairs.  The number of arrangements `σ`
such that `σ(I_j)` is an edge of `G₀` for every `j` is at most
`n! ∏_{k=2}^m min(1, e₀(k-1)/(m(m-1)(2k-1)) + 1/(2k-1))`. -/
theorem corE2 (n m : ℕ) (hm : 2 ≤ m) (hL : 2 * m ≤ n) (G0 : Finset (Sym2 (Fin n))) :
    ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ j : Fin m, s(blk hL σ j 0, blk hL σ j 1) ∈ G0)).card : ℝ) ≤
      n.factorial * ∏ k ∈ Ico 2 (m + 1),
        min 1 ((G0.card : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) +
          1 / (2 * (k : ℝ) - 1)) := by
  set W := Wpairs G0
  set B : ℕ → ℝ := fun k => min 1 ((G0.card : ℝ) * ((k : ℝ) - 1) /
      ((m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) + 1 / (2 * (k : ℝ) - 1))
  have hSigma : univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ j : Fin m, s(blk hL σ j 0, blk hL σ j 1) ∈ G0) =
      univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin m, blk hL σ j ∈ W) := by
    ext σ; simp only [mem_filter, mem_univ, true_and, W, Wpairs]
    refine ⟨fun h j => ⟨?_, h j⟩, fun h j => (h j).2⟩
    simp only [Xs, mem_filter, mem_univ, true_and]
    refine ⟨fun r s h => ?_, fun _ => trivial⟩
    have := InjZ_blk hL σ (a₁ := (j, r)) (a₂ := (j, s)) h
    simpa using this
  set A : ℕ → ℝ := fun k => if 2 ≤ k then B k else 1
  have hprod : ∏ k ∈ range m, A (k + 1) = ∏ k ∈ Ico 2 (m + 1), B k := by
    have e : ∏ k ∈ range m, A (k + 1) =
        ∏ k ∈ (range m).filter (fun k => 2 ≤ k + 1), B (k + 1) := by
      rw [prod_filter]
    rw [e]
    refine prod_nbij' (fun k => k + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_coe, mem_filter, mem_range, mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [mem_coe, mem_filter, mem_range, mem_Ico] at hk ⊢; omega
    · intro k _; simp
    · intro k hk; simp only [mem_coe, mem_Ico] at hk; omega
    · intro k _; rfl
  rw [hSigma, ← hprod]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hB0 : ∀ k, 2 ≤ k → 0 ≤ B k := by
    intro k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [B]
    apply le_min (by norm_num)
    have : 0 < 2 * (k : ℝ) - 1 := by linarith
    have : 0 < (m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1) := by
      apply mul_pos (mul_pos (by linarith) (by linarith)) this
    have : 0 ≤ (G0.card : ℝ) * ((k : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    positivity
  have hA0 : 0 ≤ ∏ k ∈ range m, A (k + 1) := by
    refine prod_nonneg fun k _ => ?_
    simp only [A]
    split_ifs with h2
    · exact hB0 _ h2
    · norm_num
  by_cases hne : ∃ σ : Equiv.Perm (Fin n), ∀ j, blk hL σ j ∈ W
  swap
  · push Not at hne
    have : univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin m, blk hL σ j ∈ W) = ∅ := by
      ext σ; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun h => by obtain ⟨j, hj⟩ := hne σ; exact hj (h j)
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg hf.le hA0
  rw [← div_le_iff₀' hf]
  refine lemE hL W A ?_ hne
  intro σ _ k hk1 hkm
  simp only [A]
  split_ifs with h2
  swap
  · exact EK_le_one W _ hkm
  simp only [B]
  apply le_min (EK_le_one W _ hkm)
  set Z := blk hL σ
  have hZ : InjZ Z := InjZ_blk hL σ
  have hD : ∀ K ∈ powersetCard k (univ : Finset (Fin m)),
      (Xs 2 (rngK Z K)).card = (2 * k).descFactorial 2 := by
    intro K hK; rw [card_Xs, card_rngK hZ, (mem_powersetCard.1 hK).2]
  have hDv : ((2 * k).descFactorial 2 : ℝ) = 2 * k * (2 * k - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [show 2 * k - 1 + 1 = 2 * k by omega, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    ring
  have hEK : EK W Z k = ((∑ K ∈ powersetCard k (univ : Finset (Fin m)), NW W (rngK Z K) : ℕ) : ℝ) /
      ((m.choose k : ℝ) * (2 * k * (2 * k - 1))) := by
    unfold EK aW
    rw [sum_congr rfl fun K hK => by rw [hD K hK], ← sum_div, hDv, Nat.cast_sum, div_div, mul_comm]
  rw [hEK]
  have hsum := sumK_pairs_le hZ G0 h2
  have hsum' : ((∑ K ∈ powersetCard k (univ : Finset (Fin m)), NW W (rngK Z K) : ℕ) : ℝ) ≤
      2 * m * ((m - 1).choose (k - 1) : ℕ) + 2 * G0.card * ((m - 2).choose (k - 2) : ℕ) := by
    exact_mod_cast hsum
  have i1 : ((m : ℝ)) * ((m - 1).choose (k - 1) : ℕ) = k * (m.choose k : ℝ) := by
    exact_mod_cast choose_id1 h2 hm
  have i2 : ((m : ℝ)) * ((m : ℝ) - 1) * ((m - 2).choose (k - 2) : ℕ) =
      k * ((k : ℝ) - 1) * (m.choose k : ℝ) := by
    have := choose_id2 h2 hm
    have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hc' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← hc, ← hc']; exact_mod_cast this
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast h2
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hden : 0 < (m.choose k : ℝ) * (2 * k * (2 * k - 1)) := by
    apply mul_pos hC; apply mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ hden]
  refine hsum'.trans (le_of_eq ?_)
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hk1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  have e1 : (((m - 1).choose (k - 1) : ℕ) : ℝ) = k * (m.choose k : ℝ) / m := by
    field_simp; linarith [i1]
  have e2 : (((m - 2).choose (k - 2) : ℕ) : ℝ) = k * ((k : ℝ) - 1) * (m.choose k : ℝ) / (m * ((m : ℝ) - 1)) := by
    field_simp; linarith [i2]
  rw [e1, e2]
  field_simp
  ring

end Pairs

end TropicalSpanningTrees.A

#print axioms TropicalSpanningTrees.A.corE1
#print axioms TropicalSpanningTrees.A.corE2
#print axioms TropicalSpanningTrees.A.betaE1_ge
