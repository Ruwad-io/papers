/-
# Article A1 — the entropy lemma for blocks of a random arrangement (`lem:E`, case `t = 1`)

The proof of the article uses Shannon entropy (chain rule) and Jensen.  We formalise the same
argument in its counting form (Radhakrishnan's proof of Brégman's theorem): the chain rule becomes
the identity `∑_{leaves} ∏ 1/(branching) ≤ 1` on the tree of sequential choices, and the two uses of
Jensen become the arithmetic–geometric mean inequality (`Real.geom_mean_le_arith_mean_weighted`).
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace TropicalSpanningTrees.A

section Ent

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-- `𝒳(U)`: patterns (sequences of `ℓ` distinct elements) with all entries in `U`. -/
def Xs (ℓ : ℕ) (U : Finset V) : Finset (Fin ℓ → V) :=
  univ.filter (fun z => Function.Injective z ∧ ∀ r, z r ∈ U)

/-- `|𝒲 ∩ 𝒳(U)|`. -/
def NW (W : Finset (Fin ℓ → V)) (U : Finset V) : ℕ := (W.filter (fun z => z ∈ Xs ℓ U)).card

/-- `a(U) = |𝒲 ∩ 𝒳(U)| / |𝒳(U)|`. -/
noncomputable def aW (W : Finset (Fin ℓ → V)) (U : Finset V) : ℝ := NW W U / (Xs ℓ U).card

/-- The elements used by the blocks `j ∈ K` of a configuration `Z` (`U(σ, K)` of the article). -/
def rngK {m : ℕ} (Z : Fin m → Fin ℓ → V) (K : Finset (Fin m)) : Finset V :=
  K.biUnion (fun j => univ.image (Z j))

/-- A configuration of `m` blocks is injective if all its `mℓ` entries are distinct. -/
def InjZ {m : ℕ} (Z : Fin m → Fin ℓ → V) : Prop :=
  Function.Injective (fun q : Fin m × Fin ℓ => Z q.1 q.2)

/-- Valid configurations on `U`: blocks in `𝒲`, all entries distinct, using exactly `U`. -/
def ValidW {m : ℕ} (W : Finset (Fin ℓ → V)) (U : Finset V) (Z : Fin m → Fin ℓ → V) : Prop :=
  (∀ j, Z j ∈ W) ∧ InjZ Z ∧ rngK Z univ = U

instance {m : ℕ} (Z : Fin m → Fin ℓ → V) : Decidable (InjZ Z) := by
  unfold InjZ; infer_instance

instance {m : ℕ} (W : Finset (Fin ℓ → V)) (U : Finset V) (Z : Fin m → Fin ℓ → V) :
    Decidable (ValidW W U Z) := by
  unfold ValidW; infer_instance

/-- Blocks `i, i+1, …, m-1`. -/
def tailSet {m : ℕ} (i : Fin m) : Finset (Fin m) := univ.filter (fun j => i ≤ j)

/-- Product of the numbers of choices along the sequential exposure of the blocks. -/
noncomputable def tailN {m : ℕ} (W : Finset (Fin ℓ → V)) (Z : Fin m → Fin ℓ → V) : ℝ :=
  ∏ i : Fin m, (NW W (rngK Z (tailSet i)) : ℝ)

theorem rngK_cons_univ {m : ℕ} (z : Fin ℓ → V) (Z : Fin m → Fin ℓ → V) :
    rngK (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V) univ = univ.image z ∪ rngK Z univ := by
  ext v; simp only [rngK, mem_biUnion, mem_univ, true_and, mem_image, mem_union, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]

theorem rngK_cons_tail {m : ℕ} (z : Fin ℓ → V) (Z : Fin m → Fin ℓ → V) (i : Fin m) :
    rngK (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V) (tailSet i.succ) = rngK Z (tailSet i) := by
  ext v
  simp only [rngK, tailSet, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
    Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_le_succ_iff]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact absurd h (by simp [Fin.le_def])
    · exact h
  · intro h; exact Or.inr h

theorem tailSet_zero {m : ℕ} : tailSet (0 : Fin (m + 1)) = univ := by
  ext j; simp [tailSet, Fin.zero_le]

theorem tailN_cons {m : ℕ} (W : Finset (Fin ℓ → V)) (z : Fin ℓ → V) (Z : Fin m → Fin ℓ → V) :
    tailN W (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V) =
      NW W (univ.image z ∪ rngK Z univ) * tailN W Z := by
  unfold tailN
  rw [Fin.prod_univ_succ, tailSet_zero, rngK_cons_univ]
  congr 1
  exact prod_congr rfl fun i _ => by rw [rngK_cons_tail]

theorem InjZ_cons {m : ℕ} {z : Fin ℓ → V} {Z : Fin m → Fin ℓ → V}
    (h : InjZ (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V)) :
    Function.Injective z ∧ InjZ Z ∧ Disjoint (univ.image z) (rngK Z univ) := by
  refine ⟨fun r s hrs => ?_, fun q q' hq => ?_, ?_⟩
  · have := @h (0, r) (0, s) (by simpa using hrs)
    simpa using this
  · have := @h (q.1.succ, q.2) (q'.1.succ, q'.2) (by simpa using hq)
    simp only [Prod.mk.injEq, Fin.succ_inj] at this
    exact Prod.ext this.1 this.2
  · rw [disjoint_left]
    intro v hv hv'
    simp only [mem_image, mem_univ, true_and] at hv
    simp only [rngK, mem_biUnion, mem_univ, true_and, mem_image] at hv'
    obtain ⟨r, rfl⟩ := hv
    obtain ⟨j, s, hs⟩ := hv'
    have := @h (j.succ, s) (0, r) (by simpa using hs)
    simp at this

theorem ValidW_cons {m : ℕ} {W : Finset (Fin ℓ → V)} {U : Finset V} {z : Fin ℓ → V}
    {Z : Fin m → Fin ℓ → V} (h : ValidW W U (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V)) :
    z ∈ W ∧ z ∈ Xs ℓ U ∧ ValidW W (U \ univ.image z) Z := by
  obtain ⟨hW, hI, hU⟩ := h
  obtain ⟨hz, hZ, hdis⟩ := InjZ_cons hI
  rw [rngK_cons_univ] at hU
  refine ⟨by simpa using hW 0, ?_, fun j => by simpa using hW j.succ, hZ, ?_⟩
  · simp only [Xs, mem_filter, mem_univ, true_and]
    exact ⟨hz, fun r => hU ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ r))⟩
  · rw [← hU, union_sdiff_left]; exact (sdiff_eq_self_of_disjoint hdis.symm).symm

theorem tailN_nonneg {m : ℕ} (W : Finset (Fin ℓ → V)) (Z : Fin m → Fin ℓ → V) : 0 ≤ tailN W Z :=
  prod_nonneg fun _ _ => Nat.cast_nonneg _

/-- The tree identity (counting form of the chain rule): for every `U`,
`∑_{Z valid on U} 1 / tailN(Z) ≤ 1`. -/
theorem tree_le_one (W : Finset (Fin ℓ → V)) :
    ∀ (m : ℕ) (U : Finset V),
      ∑ Z : Fin m → Fin ℓ → V, (if ValidW W U Z then (tailN W Z)⁻¹ else 0) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro U
    rw [Fintype.sum_unique]
    split_ifs <;> simp [tailN]
  | succ m ih =>
    intro U
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin ℓ → V).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply]
    set N := NW W U
    have hpt : ∀ z (Z : Fin m → Fin ℓ → V),
        (if ValidW W U (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V)
          then (tailN W (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V))⁻¹ else 0) ≤
        (if z ∈ W.filter (fun z => z ∈ Xs ℓ U) then (N : ℝ)⁻¹ else 0) *
          (if ValidW W (U \ univ.image z) Z then (tailN W Z)⁻¹ else 0) := by
      intro z Z
      by_cases hv : ValidW W U (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V)
      · obtain ⟨hzW, hzX, hv'⟩ := ValidW_cons hv
        have hU : univ.image z ∪ rngK Z univ = U := by
          have := hv.2.2; rwa [rngK_cons_univ] at this
        rw [if_pos hv, if_pos (mem_filter.2 ⟨hzW, hzX⟩), if_pos hv', tailN_cons, hU, mul_inv]
      · rw [if_neg hv]
        apply mul_nonneg <;> split_ifs <;>
          first | exact le_rfl | exact inv_nonneg.2 (tailN_nonneg _ _) | positivity
    calc ∑ z, ∑ Z : Fin m → Fin ℓ → V,
          (if ValidW W U (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V)
            then (tailN W (Fin.cons z Z : Fin (m + 1) → Fin ℓ → V))⁻¹ else 0)
        ≤ ∑ z, ∑ Z : Fin m → Fin ℓ → V,
          (if z ∈ W.filter (fun z => z ∈ Xs ℓ U) then (N : ℝ)⁻¹ else 0) *
            (if ValidW W (U \ univ.image z) Z then (tailN W Z)⁻¹ else 0) :=
          sum_le_sum fun z _ => sum_le_sum fun Z _ => hpt z Z
      _ = ∑ z, (if z ∈ W.filter (fun z => z ∈ Xs ℓ U) then (N : ℝ)⁻¹ else 0) *
            ∑ Z : Fin m → Fin ℓ → V, (if ValidW W (U \ univ.image z) Z then (tailN W Z)⁻¹ else 0) := by
          simp only [mul_sum]
      _ ≤ ∑ z, (if z ∈ W.filter (fun z => z ∈ Xs ℓ U) then (N : ℝ)⁻¹ else 0) * 1 := by
          refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih _) ?_
          split_ifs <;> positivity
      _ ≤ 1 := by
          simp only [mul_one]
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have hc : (univ.filter (fun z => z ∈ W.filter (fun z => z ∈ Xs ℓ U))).card = N := by
            simp only [N, NW, filter_mem_eq_inter, univ_inter]
          rw [hc]
          by_cases hN : N = 0
          · simp [hN]
          · rw [mul_inv_cancel₀ (by exact_mod_cast hN)]


theorem NW_tail_pos {m : ℕ} {W : Finset (Fin ℓ → V)} {U : Finset V} {Z : Fin m → Fin ℓ → V}
    (hZ : ValidW W U Z) (i : Fin m) : 1 ≤ NW W (rngK Z (tailSet i)) := by
  unfold NW
  rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, card_pos]
  refine ⟨Z i, mem_filter.2 ⟨hZ.1 i, ?_⟩⟩
  simp only [Xs, mem_filter, mem_univ, true_and]
  refine ⟨fun r s hrs => ?_, fun r => ?_⟩
  · have := hZ.2.1 (a₁ := (i, r)) (a₂ := (i, s)) hrs; simpa using this
  · simp only [rngK, tailSet, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨i, le_rfl, r, rfl⟩

/-- From the tree identity and the AM–GM inequality: the number of valid configurations on `U` is at
most `∏_i (average over valid Z of |𝒲 ∩ 𝒳(U_i(Z))|)`, where `U_i(Z)` is the union of blocks `≥ i`. -/
theorem card_valid_le {m : ℕ} (W : Finset (Fin ℓ → V)) (U : Finset V)
    (hG : (univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)).Nonempty) :
    ((univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)).card : ℝ) ≤
      ∏ i : Fin m, ((∑ Z ∈ univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z),
        (NW W (rngK Z (tailSet i)) : ℝ)) /
        (univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)).card) := by
  set G := univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)
  have hg : 0 < (G.card : ℝ) := by exact_mod_cast hG.card_pos
  generalize hgdef : (G.card : ℝ) = g at hg ⊢
  have hpos : ∀ Z ∈ G, 0 < tailN W Z := by
    intro Z hZ
    exact prod_pos fun i _ => by
      have := NW_tail_pos (mem_filter.1 hZ).2 i
      exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one this
  -- the tree identity restricted to `G`
  have htree : ∑ Z ∈ G, (tailN W Z)⁻¹ ≤ 1 := by
    have := tree_le_one W m U
    rwa [← sum_filter] at this
  -- AM–GM, first use
  have h1 : ∏ Z ∈ G, ((tailN W Z)⁻¹) ^ (1 / g) ≤ ∑ Z ∈ G, (1 / g) * (tailN W Z)⁻¹ :=
    Real.geom_mean_le_arith_mean_weighted G (fun _ => 1 / g) (fun Z => (tailN W Z)⁻¹)
      (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul, hgdef]; exact mul_one_div_cancel hg.ne')
      (fun Z hZ => (inv_pos.2 (hpos Z hZ)).le)
  have h2 : ∑ Z ∈ G, (1 / g) * (tailN W Z)⁻¹ ≤ 1 / g := by
    rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) htree
  have h3 : ∏ Z ∈ G, ((tailN W Z)⁻¹) ^ (1 / g) = (∏ Z ∈ G, (tailN W Z) ^ (1 / g))⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun Z hZ => Real.inv_rpow (hpos Z hZ).le _
  have hP : 0 < ∏ Z ∈ G, (tailN W Z) ^ (1 / g) :=
    prod_pos fun Z hZ => Real.rpow_pos_of_pos (hpos Z hZ) _
  have hgle : g ≤ ∏ Z ∈ G, (tailN W Z) ^ (1 / g) := by
    have := h1.trans h2
    rw [h3] at this
    have h5 := (inv_le_comm₀ hP (one_div_pos.2 hg)).1 this
    rw [inv_div, div_one] at h5; exact h5
  -- AM–GM, second use, coordinate by coordinate
  refine hgle.trans ?_
  have h4 : ∏ Z ∈ G, (tailN W Z) ^ (1 / g) =
      ∏ i : Fin m, ∏ Z ∈ G, ((NW W (rngK Z (tailSet i)) : ℝ)) ^ (1 / g) := by
    rw [prod_comm]
    refine prod_congr rfl fun Z _ => ?_
    unfold tailN
    rw [Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
  rw [h4]
  refine prod_le_prod₀ (fun i _ => prod_nonneg fun Z _ => by positivity) fun i _ => ?_
  have := Real.geom_mean_le_arith_mean_weighted G (fun _ => 1 / g)
    (fun Z => (NW W (rngK Z (tailSet i)) : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, hgdef]; exact mul_one_div_cancel hg.ne')
    (fun Z _ => Nat.cast_nonneg _)
  rw [← mul_sum] at this
  simpa [one_div, div_eq_inv_mul] using this


/-! ### Cardinalities -/

theorem card_Xs (U : Finset V) : (Xs ℓ U).card = U.card.descFactorial ℓ := by
  have e : {z // z ∈ Xs ℓ U} ≃ (Fin ℓ ↪ {x // x ∈ U}) :=
    { toFun := fun z => ⟨fun r => ⟨z.1 r, ((mem_filter.1 z.2).2.2 r)⟩, fun r s h => by
        have := congrArg Subtype.val h
        exact (mem_filter.1 z.2).2.1 this⟩
      invFun := fun f => ⟨fun r => (f r).1, mem_filter.2 ⟨mem_univ _,
        fun r s h => f.injective (Subtype.ext h), fun r => (f r).2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun f => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin]

theorem card_rngK {m : ℕ} {Z : Fin m → Fin ℓ → V} (hZ : InjZ Z) (K : Finset (Fin m)) :
    (rngK Z K).card = ℓ * K.card := by
  have : rngK Z K = (K ×ˢ (univ : Finset (Fin ℓ))).image (fun q => Z q.1 q.2) := by
    ext v; simp [rngK]
  rw [this, card_image_of_injective _ hZ, card_product, card_univ, Fintype.card_fin, mul_comm]

theorem card_tailSet {m : ℕ} (i : Fin m) : (tailSet i).card = m - i := by
  have : tailSet i = univ.filter (fun j : Fin m => i.val ≤ j.val) := by
    ext j; simp only [tailSet, mem_filter, mem_univ, true_and]; exact Iff.rfl
  rw [this]
  have h2 : (univ.filter (fun j : Fin m => i.val ≤ j.val)).map Fin.valEmbedding = Ico i.val m := by
    ext x; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map, h2, Nat.card_Ico]

theorem NW_eq_mul (W : Finset (Fin ℓ → V)) (U : Finset V) :
    (NW W U : ℝ) = (Xs ℓ U).card * aW W U := by
  unfold aW
  by_cases h : (Xs ℓ U).card = 0
  · have : NW W U = 0 := by
      unfold NW; rw [card_eq_zero, filter_eq_empty_iff]
      intro z _ hz; rw [card_eq_zero] at h; rw [h] at hz; simp at hz
    simp [this, h]
  · field_simp

theorem prod_descFactorial (m : ℕ) :
    ∏ i : Fin m, ((ℓ * (m - i)).descFactorial ℓ : ℝ) = ((ℓ * m).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right]
    rw [ih]
    have h := Nat.factorial_mul_descFactorial (show ℓ ≤ ℓ * (m + 1) by nlinarith)
    have h2 : ℓ * (m + 1) - ℓ = ℓ * m := by rw [Nat.mul_succ]; omega
    rw [h2] at h
    rw [← h]; push_cast; ring

theorem prod_reflect (m : ℕ) (f : ℕ → ℝ) : ∏ i : Fin m, f (m - i) = ∏ k ∈ range m, f (k + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => f (m - i)) m, ← prod_range_reflect]
  exact prod_congr rfl fun k hk => by
    have := mem_range.1 hk; congr 1; omega

/-! ### Symmetrisation over the order of the blocks -/

/-- Average of `a(U(Z, K))` over the `k`-subsets `K` of the blocks. -/
noncomputable def EK {m : ℕ} (W : Finset (Fin ℓ → V)) (Z : Fin m → Fin ℓ → V) (k : ℕ) : ℝ :=
  (∑ K ∈ powersetCard k (univ : Finset (Fin m)), aW W (rngK Z K)) / (m.choose k : ℝ)

theorem rngK_comp {m : ℕ} (Z : Fin m → Fin ℓ → V) (θ : Equiv.Perm (Fin m)) (K : Finset (Fin m)) :
    rngK (Z ∘ θ) K = rngK Z (K.map θ.toEmbedding) := by
  ext v
  simp only [rngK, mem_biUnion, mem_map, Equiv.coe_toEmbedding, mem_image, mem_univ, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨a, ha, r, h⟩; exact ⟨θ a, ⟨a, ha, rfl⟩, r, h⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, r, h⟩; exact ⟨a, ha, r, h⟩

theorem ValidW_comp {m : ℕ} {W : Finset (Fin ℓ → V)} {U : Finset V} {Z : Fin m → Fin ℓ → V}
    (θ : Equiv.Perm (Fin m)) (h : ValidW W U Z) : ValidW W U (Z ∘ θ) := by
  refine ⟨fun j => h.1 (θ j), fun q q' hq => ?_, ?_⟩
  · have := h.2.1 (a₁ := (θ q.1, q.2)) (a₂ := (θ q'.1, q'.2)) hq
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  · rw [rngK_comp, ← h.2.2]; congr 1; ext j; simp

theorem exists_perm_map {m : ℕ} (T K : Finset (Fin m)) (h : T.card = K.card) :
    ∃ θ : Equiv.Perm (Fin m), T.map θ.toEmbedding = K := by
  classical
  have e : {x // x ∈ T} ≃ {x // x ∈ K} := Fintype.equivOfCardEq (by simp [h])
  refine ⟨e.extendSubtype, ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Equiv.extendSubtype_mem e x hx
  · rw [card_map, h]

theorem sum_aW_eq {m : ℕ} (W : Finset (Fin ℓ → V)) (U : Finset V) (T K : Finset (Fin m))
    (h : T.card = K.card) :
    ∑ Z ∈ univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z), aW W (rngK Z K) =
      ∑ Z ∈ univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z), aW W (rngK Z T) := by
  obtain ⟨θ, hθ⟩ := exists_perm_map T K h
  refine sum_nbij' (fun Z => Z ∘ θ) (fun Z => Z ∘ θ.symm) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hZ ⊢
    exact ValidW_comp θ hZ
  · intro Z hZ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hZ ⊢
    exact ValidW_comp θ.symm hZ
  · intro Z _; ext j r; simp [Function.comp]
  · intro Z _; ext j r; simp [Function.comp]
  · intro Z _; rw [rngK_comp, hθ]

theorem sum_aW_tail_eq {m : ℕ} (W : Finset (Fin ℓ → V)) (U : Finset V) (i : Fin m) :
    ∑ Z ∈ univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z), aW W (rngK Z (tailSet i)) =
      ∑ Z ∈ univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z), EK W Z (m - i) := by
  set G := univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)
  have hc : (0 : ℝ) < (m.choose (m - i) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
  unfold EK
  rw [← sum_div, sum_comm]
  have : ∀ K ∈ powersetCard (m - i) (univ : Finset (Fin m)),
      ∑ Z ∈ G, aW W (rngK Z K) = ∑ Z ∈ G, aW W (rngK Z (tailSet i)) := by
    intro K hK
    exact sum_aW_eq W U (tailSet i) K (by rw [card_tailSet, (mem_powersetCard.1 hK).2])
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp


theorem aW_nonneg (W : Finset (Fin ℓ → V)) (U : Finset V) : 0 ≤ aW W U := by
  unfold aW; positivity

theorem EK_nonneg {m : ℕ} (W : Finset (Fin ℓ → V)) (Z : Fin m → Fin ℓ → V) (k : ℕ) :
    0 ≤ EK W Z k := by
  unfold EK; exact div_nonneg (sum_nonneg fun K _ => aW_nonneg W _) (Nat.cast_nonneg _)

/-- The bound of `lem:E` for the configurations using a fixed set `U` of `ℓm` elements. -/
theorem card_valid_U {m : ℕ} (W : Finset (Fin ℓ → V)) (U : Finset V)
    (A : ℕ → ℝ) (hA : ∀ Z : Fin m → Fin ℓ → V, ValidW W U Z → ∀ k, 1 ≤ k → k ≤ m → EK W Z k ≤ A k)
    (hP : 0 ≤ ∏ k ∈ range m, A (k + 1)) :
    ((univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)).card : ℝ) ≤
      ((ℓ * m).factorial : ℝ) * ∏ k ∈ range m, A (k + 1) := by
  set G := univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)
  rcases G.eq_empty_or_nonempty with hG | hG
  · rw [hG, card_empty, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) hP
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  refine (card_valid_le W U hG).trans ?_
  rw [← prod_descFactorial (ℓ := ℓ) m, ← prod_reflect m A, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) fun i _ => ?_
  have hcard : ∀ Z ∈ G, (Xs ℓ (rngK Z (tailSet i))).card = (ℓ * (m - i)).descFactorial ℓ := by
    intro Z hZ
    rw [card_Xs, card_rngK (mem_filter.1 hZ).2.2.1, card_tailSet]
  have h1 : ∑ Z ∈ G, (NW W (rngK Z (tailSet i)) : ℝ) =
      ((ℓ * (m - i)).descFactorial ℓ : ℝ) * ∑ Z ∈ G, aW W (rngK Z (tailSet i)) := by
    rw [mul_sum]
    exact sum_congr rfl fun Z hZ => by rw [NW_eq_mul, hcard Z hZ]
  have h2 : ∑ Z ∈ G, aW W (rngK Z (tailSet i)) ≤ G.card * A (m - i) := by
    rw [sum_aW_tail_eq]
    have := sum_le_card_nsmul G (fun Z => EK W Z (m - i)) (A (m - i)) fun Z hZ =>
      hA Z (mem_filter.1 hZ).2 (m - i) (by omega) (by omega)
    simpa [nsmul_eq_mul] using this
  rw [h1, div_le_iff₀ hg]
  calc ((ℓ * (m - i)).descFactorial ℓ : ℝ) * ∑ Z ∈ G, aW W (rngK Z (tailSet i))
      ≤ ((ℓ * (m - i)).descFactorial ℓ : ℝ) * (G.card * A (m - i)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = _ := by ring


theorem card_InjZ (m : ℕ) :
    (univ.filter (fun Z : Fin m → Fin ℓ → V => InjZ Z)).card =
      (Fintype.card V).descFactorial (ℓ * m) := by
  have e : {Z // Z ∈ univ.filter (fun Z : Fin m → Fin ℓ → V => InjZ Z)} ≃ (Fin m × Fin ℓ ↪ V) :=
    { toFun := fun Z => ⟨fun q => Z.1 q.1 q.2, (mem_filter.1 Z.2).2⟩
      invFun := fun f => ⟨fun j r => f (j, r), mem_filter.2 ⟨mem_univ _, fun q q' h =>
        f.injective h⟩⟩
      left_inv := fun Z => rfl
      right_inv := fun f => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- `lem:E` for configurations: the number of configurations of `m` disjoint blocks of `ℓ` distinct
elements with every block in `𝒲` is at most `|configurations| · ∏_{k=1}^m A_k`, as soon as
`E_K a(U(Z,K)) ≤ A_k` (`K` a uniform `k`-subset of the blocks) for every such configuration. -/
theorem card_valid_all (W : Finset (Fin ℓ → V)) (m : ℕ) (A : ℕ → ℝ)
    (hA : ∀ Z : Fin m → Fin ℓ → V, (∀ j, Z j ∈ W) → InjZ Z → ∀ k, 1 ≤ k → k ≤ m → EK W Z k ≤ A k)
    (hne : ∃ Z : Fin m → Fin ℓ → V, (∀ j, Z j ∈ W) ∧ InjZ Z) :
    ((univ.filter (fun Z : Fin m → Fin ℓ → V => (∀ j, Z j ∈ W) ∧ InjZ Z)).card : ℝ) ≤
      (univ.filter (fun Z : Fin m → Fin ℓ → V => InjZ Z)).card * ∏ k ∈ range m, A (k + 1) := by
  have hP : 0 ≤ ∏ k ∈ range m, A (k + 1) := by
    obtain ⟨Z0, hW, hI⟩ := hne
    exact prod_nonneg fun k hk => (EK_nonneg W Z0 _).trans
      (hA Z0 hW hI (k + 1) (by omega) (by have := mem_range.1 hk; omega))
  set S := univ.filter (fun Z : Fin m → Fin ℓ → V => (∀ j, Z j ∈ W) ∧ InjZ Z)
  have hmaps : ∀ Z ∈ S, rngK Z univ ∈ powersetCard (ℓ * m) (univ : Finset V) := by
    intro Z hZ
    rw [mem_powersetCard, card_rngK (mem_filter.1 hZ).2.2, card_univ, Fintype.card_fin]
    exact ⟨subset_univ _, rfl⟩
  have hfib := card_eq_sum_card_fiberwise hmaps
  have hfib' : ∀ U ∈ powersetCard (ℓ * m) (univ : Finset V),
      (S.filter (fun Z => rngK Z univ = U)).card =
        (univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)).card := by
    intro U _
    congr 1; ext Z
    rw [mem_filter, mem_filter, mem_filter]
    simp only [mem_univ, true_and, ValidW, and_assoc]
  rw [sum_congr rfl hfib'] at hfib
  rw [hfib, Nat.cast_sum]
  calc ∑ U ∈ powersetCard (ℓ * m) (univ : Finset V),
        ((univ.filter (fun Z : Fin m → Fin ℓ → V => ValidW W U Z)).card : ℝ)
      ≤ ∑ U ∈ powersetCard (ℓ * m) (univ : Finset V),
          ((ℓ * m).factorial : ℝ) * ∏ k ∈ range m, A (k + 1) :=
        sum_le_sum fun U _ => card_valid_U W U A
          (fun Z hZ k hk1 hkm => hA Z hZ.1 hZ.2.1 k hk1 hkm) hP
    _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, card_InjZ, nsmul_eq_mul,
          Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; ring

end Ent

/-! ### Arrangements: from permutations to configurations -/

section Perm

variable {n ℓ m : ℕ}

/-- Position `ℓ j + r` (the `r`-th position of block `j`). -/
def pos (hL : ℓ * m ≤ n) (j : Fin m) (r : Fin ℓ) : Fin n :=
  ⟨ℓ * j + r, by
    have : ℓ * (j + 1) ≤ ℓ * m := Nat.mul_le_mul_left _ j.2
    rw [Nat.mul_succ] at this; omega⟩

/-- The blocks of an arrangement: block `j` is `(σ(ℓj), …, σ(ℓj+ℓ-1))`. -/
def blk (hL : ℓ * m ≤ n) (σ : Equiv.Perm (Fin n)) : Fin m → Fin ℓ → Fin n :=
  fun j r => σ (pos hL j r)

theorem pos_inj (hL : ℓ * m ≤ n) :
    Function.Injective (fun q : Fin m × Fin ℓ => pos hL q.1 q.2) := by
  rintro ⟨j, r⟩ ⟨j', r'⟩ h
  simp only [pos, Fin.mk.injEq] at h
  have hr := r.2; have hr' := r'.2
  have hj : (j : ℕ) = j' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : ℓ * (j + 1) ≤ ℓ * j' := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at this; omega
    · have : ℓ * (j' + 1) ≤ ℓ * j := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at this; omega
  have : (r : ℕ) = r' := by rw [hj] at h; omega
  exact Prod.ext (Fin.ext hj) (Fin.ext this)

theorem InjZ_blk (hL : ℓ * m ≤ n) (σ : Equiv.Perm (Fin n)) : InjZ (blk hL σ) := by
  intro q q' h
  exact pos_inj hL (σ.injective h)

theorem exists_perm_comp {α : Type} [Fintype α] [DecidableEq α] {f g : α → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin n), ∀ q, π (f q) = g q := by
  classical
  let e : {x // x ∈ Set.range f} ≃ {x // x ∈ Set.range g} :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun q => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f q) ⟨q, rfl⟩]
  simp only [e, Equiv.trans_apply]
  have : (Equiv.ofInjective f hf).symm ⟨f q, ⟨q, rfl⟩⟩ = q := by
    apply (Equiv.ofInjective f hf).injective
    simp [Equiv.apply_symm_apply]
  rw [this]; rfl

theorem fiber_card_eq (hL : ℓ * m ≤ n) {Z : Fin m → Fin ℓ → Fin n} (hZ : InjZ Z) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => blk hL σ = Z)).card =
      (univ.filter (fun σ : Equiv.Perm (Fin n) => blk hL σ = blk hL 1)).card := by
  obtain ⟨π, hπ⟩ := exists_perm_comp (InjZ_blk hL 1) hZ
  have hπ' : ∀ j r, π (blk hL 1 j r) = Z j r := fun j r => hπ (j, r)
  symm
  refine card_nbij' (fun σ => π * σ) (fun σ => π⁻¹ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    funext j r
    have := congrFun (congrFun hσ j) r
    simp only [blk, Equiv.Perm.coe_mul, Function.comp_apply] at this ⊢
    rw [this, ← hπ' j r]; rfl
  · intro σ hσ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    funext j r
    have := congrFun (congrFun hσ j) r
    simp only [blk, Equiv.Perm.coe_mul, Function.comp_apply] at this ⊢
    rw [this, ← hπ' j r]; simp [blk]
  · intro σ _; simp
  · intro σ _; simp

/-- Uniform arrangements induce the uniform distribution on block configurations:
`#{σ : Q(blocks of σ)} · #{configurations} = n! · #{configurations satisfying Q}`. -/
theorem card_perm_blk (hL : ℓ * m ≤ n) (Q : (Fin m → Fin ℓ → Fin n) → Prop) [DecidablePred Q] :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => Q (blk hL σ))).card *
      (univ.filter (fun Z : Fin m → Fin ℓ → Fin n => InjZ Z)).card =
    n.factorial * (univ.filter (fun Z : Fin m → Fin ℓ → Fin n => InjZ Z ∧ Q Z)).card := by
  set c := (univ.filter (fun σ : Equiv.Perm (Fin n) => blk hL σ = blk hL 1)).card
  have key : ∀ (Q : (Fin m → Fin ℓ → Fin n) → Prop) [DecidablePred Q],
      (univ.filter (fun σ : Equiv.Perm (Fin n) => Q (blk hL σ))).card =
        c * (univ.filter (fun Z : Fin m → Fin ℓ → Fin n => InjZ Z ∧ Q Z)).card := by
    intro Q _
    have hmaps : ∀ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => Q (blk hL σ)),
        blk hL σ ∈ univ.filter (fun Z : Fin m → Fin ℓ → Fin n => InjZ Z ∧ Q Z) := by
      intro σ hσ
      exact mem_filter.2 ⟨mem_univ _, InjZ_blk hL σ, (mem_filter.1 hσ).2⟩
    rw [card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun Z hZ => ?_
    refine Eq.trans ?_ (fiber_card_eq hL (mem_filter.1 hZ).2.1)
    congr 1; ext σ
    rw [mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨-, -⟩, h⟩; exact ⟨mem_univ _, h⟩
    · rintro ⟨-, h⟩; exact ⟨⟨mem_univ _, h ▸ (mem_filter.1 hZ).2.2⟩, h⟩
  have h1 := key Q
  have h2 := key (fun _ => True)
  have h3 : (univ : Finset (Equiv.Perm (Fin n))).card =
      c * (univ.filter (fun Z : Fin m → Fin ℓ → Fin n => InjZ Z)).card := by
    convert h2 using 2
    · ext σ; rw [mem_filter]; simp
    · congr 1; ext Z; rw [mem_filter, mem_filter]; simp
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h3
  rw [h1, h3]; ring

/-- **`lem:E` (Blocks in random order)**, case `t = 1` with the blocks `I_j = (ℓj, …, ℓj+ℓ-1)`,
`j < m`, `ℓm ≤ n`, of an arrangement `σ` of `Fin n`.  If `Σ_𝒲 ≠ ∅` and, for every `σ ∈ Σ_𝒲` and every
`1 ≤ k ≤ m`, `E_K[a(U(σ,K))] ≤ A_k` (`K` uniform among the `k`-subsets of the blocks), then
`|Σ_𝒲| / n! ≤ ∏_{k=1}^m A_k`.  (With `A_k` the maximum over `σ ∈ Σ_𝒲`, this is the article's
statement.) -/
theorem lemE (hL : ℓ * m ≤ n) (W : Finset (Fin ℓ → Fin n)) (A : ℕ → ℝ)
    (hA : ∀ σ : Equiv.Perm (Fin n), (∀ j, blk hL σ j ∈ W) →
      ∀ k, 1 ≤ k → k ≤ m → EK W (blk hL σ) k ≤ A k)
    (hne : ∃ σ : Equiv.Perm (Fin n), ∀ j, blk hL σ j ∈ W) :
    ((univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j, blk hL σ j ∈ W)).card : ℝ) /
      n.factorial ≤ ∏ k ∈ range m, A (k + 1) := by
  -- every configuration is the block configuration of some arrangement
  have hsurj : ∀ Z : Fin m → Fin ℓ → Fin n, InjZ Z → ∃ σ, blk hL σ = Z := by
    intro Z hZ
    have h := fiber_card_eq hL hZ
    have hpos : 0 < (univ.filter (fun σ : Equiv.Perm (Fin n) => blk hL σ = blk hL 1)).card :=
      card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    rw [← h] at hpos
    obtain ⟨σ, hσ⟩ := card_pos.1 hpos
    exact ⟨σ, (mem_filter.1 hσ).2⟩
  have hA' : ∀ Z : Fin m → Fin ℓ → Fin n, (∀ j, Z j ∈ W) → InjZ Z →
      ∀ k, 1 ≤ k → k ≤ m → EK W Z k ≤ A k := by
    intro Z hW hI k hk1 hkm
    obtain ⟨σ, rfl⟩ := hsurj Z hI
    exact hA σ hW k hk1 hkm
  have hne' : ∃ Z : Fin m → Fin ℓ → Fin n, (∀ j, Z j ∈ W) ∧ InjZ Z := by
    obtain ⟨σ, hσ⟩ := hne; exact ⟨blk hL σ, hσ, InjZ_blk hL σ⟩
  have hc := card_valid_all W m A hA' hne'
  have hp := card_perm_blk hL (fun Z => ∀ j, Z j ∈ W)
  have hI : (0 : ℝ) < (univ.filter (fun Z : Fin m → Fin ℓ → Fin n => InjZ Z)).card := by
    obtain ⟨σ, -⟩ := hne
    exact_mod_cast card_pos.2 ⟨blk hL σ, mem_filter.2 ⟨mem_univ _, InjZ_blk hL σ⟩⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf]
  have hp' : ((univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j, blk hL σ j ∈ W)).card : ℝ) *
      (univ.filter (fun Z : Fin m → Fin ℓ → Fin n => InjZ Z)).card =
      n.factorial * (univ.filter (fun Z : Fin m → Fin ℓ → Fin n => (∀ j, Z j ∈ W) ∧ InjZ Z)).card := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hp
    push_cast at h
    convert h using 3
    congr 1; ext Z; rw [mem_filter, mem_filter]; tauto
  have := mul_le_mul_of_nonneg_left hc (le_of_lt hf)
  rw [← hp'] at this
  nlinarith [this]

end Perm

end TropicalSpanningTrees.A

#print axioms TropicalSpanningTrees.A.lemE
