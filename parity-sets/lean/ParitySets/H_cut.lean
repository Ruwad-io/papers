import ParitySets.H

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ParitySets
namespace Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `χ(a) = (-1)^a`. -/
def χ (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma χ_add (a b : ZMod 2) : χ (a + b) = χ a * χ b := by revert a b; decide

lemma χ_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, χ_add, ih]

/-- the weights `ω(0,0) = 3`, `ω(1,0) = ω(0,1) = 1`, `ω(1,1) = -1`. -/
def ω (a b : ZMod 2) : ℤ := if a = 0 ∧ b = 0 then 3 else if a = 1 ∧ b = 1 then -1 else 1

lemma ind_eq (p q : ZMod 2) :
    (if p * q = 0 then (1 : ℤ) else 0) * 4 = ∑ a : ZMod 2, ∑ b : ZMod 2, ω a b * χ (a * p + b * q) := by
  revert p q; decide

lemma sum_χ_dot (γ : V → ZMod 2) :
    ∑ x : V → ZMod 2, χ (γ ⬝ᵥ x) = if γ = 0 then (2 : ℤ) ^ Fintype.card V else 0 := by
  simp only [dotProduct, χ_sum]
  rw [← Fintype.prod_sum (fun v (a : ZMod 2) => χ (γ v * a))]
  have h : ∀ v, ∑ a : ZMod 2, χ (γ v * a) = if γ v = 0 then 2 else 0 := by
    intro v; generalize γ v = c; revert c; decide
  simp only [h]
  split_ifs with hγ
  · simp [hγ, prod_const, card_univ]
  · obtain ⟨v, hv⟩ : ∃ v, γ v ≠ 0 := by
      by_contra hc; push Not at hc; exact hγ (funext hc)
    exact prod_eq_zero (mem_univ v) (if_neg hv)

/-- `βᵀAβ = 0` for a symmetric matrix with zero diagonal over `F_2`. -/
lemma quad_zero (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) (β : V → ZMod 2) :
    β ⬝ᵥ (A *ᵥ β) = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  rw [← sum_product']
  refine sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ h => ?_)
    (fun p _ => mem_univ _) (fun p _ => rfl)
  · have : A p.2 p.1 = A p.1 p.2 := congrFun (congrFun hs p.1) p.2
    simp only [this]
    have e : β p.1 * (A p.1 p.2 * β p.2) + β p.2 * (A p.1 p.2 * β p.1)
        = 2 * (β p.1 * A p.1 p.2 * β p.2) := by ring
    rw [e, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro he
    apply h
    have : p.1 = p.2 := by
      have := congrArg Prod.fst he; exact this.symm
    rw [this, hd, zero_mul, mul_zero]

/-- the number `n - w(β)` of vertices outside `supp β ∪ supp Aβ`. -/
def zc (A : Matrix V V (ZMod 2)) (β : V → ZMod 2) : ℕ :=
  (univ.filter (fun v => β v = 0 ∧ (A *ᵥ β) v = 0)).card

lemma prod_ω (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) (β : V → ZMod 2) :
    ∏ v, ω ((A *ᵥ β) v) (β v) = 3 ^ zc A β := by
  have h : ∀ v, ω ((A *ᵥ β) v) (β v)
      = (if β v = 0 ∧ (A *ᵥ β) v = 0 then 3 else 1) * χ (β v * (A *ᵥ β) v) := by
    intro v; generalize β v = a; generalize (A *ᵥ β) v = b; revert a b; decide
  simp only [h, prod_mul_distrib]
  rw [← χ_sum, show ∑ v, β v * (A *ᵥ β) v = β ⬝ᵥ (A *ᵥ β) from rfl, quad_zero A hs hd β]
  rw [prod_ite, prod_const_one, prod_const]
  simp [χ, zc]

lemma add_eq_zero_iff' (α γ : V → ZMod 2) : α + γ = 0 ↔ α = γ := by
  constructor
  · intro h; funext v; have := congrFun h v
    simp only [Pi.add_apply, Pi.zero_apply] at this
    revert this; generalize α v = a; generalize γ v = c; revert a c; decide
  · rintro rfl; funext v; simp only [Pi.add_apply, Pi.zero_apply]
    generalize α v = a; revert a; decide

/-- `N_ℓ` as a sum of products of indicators. -/
lemma NM_eq_sum (A : Matrix V V (ZMod 2)) (ℓ : V → ZMod 2) :
    (NM A ℓ : ℤ) = ∑ x : V → ZMod 2, ∏ v, (if x v * ((A *ᵥ x) v + ℓ v) = 0 then (1 : ℤ) else 0) := by
  rw [NM, Fintype.card_subtype, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_boole]; unfold Adm; split_ifs <;> simp

/-- `eq:walsh`: `2^n N_ℓ(G) = Σ_β (-1)^{β·ℓ} 3^{n - w(β)}`. Faithful (multiplied by `2^n`). -/
theorem walsh (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) (ℓ : V → ZMod 2) :
    (2 : ℤ) ^ Fintype.card V * NM A ℓ = ∑ β : V → ZMod 2, χ (β ⬝ᵥ ℓ) * 3 ^ zc A β := by
  have h4 : (4 : ℤ) ^ Fintype.card V * NM A ℓ
      = ∑ x : V → ZMod 2, ∑ α : V → ZMod 2, ∑ β : V → ZMod 2,
          ∏ v, ω (α v) (β v) * χ (α v * x v + β v * ((A *ᵥ x) v + ℓ v)) := by
    rw [NM_eq_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_univ, ← prod_const, ← prod_mul_distrib]
    simp only [mul_comm (4 : ℤ), ind_eq]
    rw [Fintype.prod_sum (fun v a => ∑ b : ZMod 2, ω a b * χ (a * x v + b * ((A *ᵥ x) v + ℓ v)))]
    refine sum_congr rfl fun α _ => ?_
    rw [Fintype.prod_sum (fun v b => ω (α v) b * χ (α v * x v + b * ((A *ᵥ x) v + ℓ v)))]
  have hsplit : ∀ x α β : V → ZMod 2,
      ∏ v, ω (α v) (β v) * χ (α v * x v + β v * ((A *ᵥ x) v + ℓ v))
        = (∏ v, ω (α v) (β v)) * χ (β ⬝ᵥ ℓ) * χ ((α + A *ᵥ β) ⬝ᵥ x) := by
    intro x α β
    rw [prod_mul_distrib, ← χ_sum, mul_assoc, ← χ_add]
    congr 2
    have e1 : ∑ v, (α v * x v + β v * ((A *ᵥ x) v + ℓ v))
        = α ⬝ᵥ x + β ⬝ᵥ (A *ᵥ x) + β ⬝ᵥ ℓ := by
      simp only [dotProduct, mul_add, sum_add_distrib]; ring
    have e2 : β ⬝ᵥ (A *ᵥ x) = (A *ᵥ β) ⬝ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hs]
    rw [e1, e2, add_dotProduct]; ring
  have h4' : (4 : ℤ) ^ Fintype.card V * NM A ℓ
      = (2 : ℤ) ^ Fintype.card V * ∑ β : V → ZMod 2, (∏ v, ω ((A *ᵥ β) v) (β v)) * χ (β ⬝ᵥ ℓ) := by
    rw [h4]
    simp only [hsplit]
    have hx : ∀ α β : V → ZMod 2, ∑ x : V → ZMod 2,
        (∏ v, ω (α v) (β v)) * χ (β ⬝ᵥ ℓ) * χ ((α + A *ᵥ β) ⬝ᵥ x)
          = if α = A *ᵥ β then (∏ v, ω (α v) (β v)) * χ (β ⬝ᵥ ℓ) * 2 ^ Fintype.card V else 0 := by
      intro α β
      rw [← mul_sum, sum_χ_dot]
      by_cases h : α = A *ᵥ β
      · rw [if_pos ((add_eq_zero_iff' _ _).2 h), if_pos h]
      · rw [if_neg (fun h' => h ((add_eq_zero_iff' _ _).1 h')), if_neg h, mul_zero]
    rw [sum_comm]
    rw [show (∑ α : V → ZMod 2, ∑ x : V → ZMod 2, ∑ β : V → ZMod 2,
        (∏ v, ω (α v) (β v)) * χ (β ⬝ᵥ ℓ) * χ ((α + A *ᵥ β) ⬝ᵥ x))
        = ∑ α : V → ZMod 2, ∑ β : V → ZMod 2, ∑ x : V → ZMod 2,
        (∏ v, ω (α v) (β v)) * χ (β ⬝ᵥ ℓ) * χ ((α + A *ᵥ β) ⬝ᵥ x) from
      sum_congr rfl fun α _ => sum_comm]
    simp only [hx]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_ite_eq']
    simp only [mem_univ, if_true]
    ring
  have h2 : (4 : ℤ) ^ Fintype.card V = 2 ^ Fintype.card V * 2 ^ Fintype.card V := by
    rw [← mul_pow]; norm_num
  rw [h2, mul_assoc] at h4'
  have hpos : (2 : ℤ) ^ Fintype.card V ≠ 0 := by positivity
  have := mul_left_cancel₀ hpos h4'
  rw [this]
  refine sum_congr rfl fun β _ => ?_
  rw [prod_ω A hs hd β]; ring

/-- `K_T = {β : supp β ⊆ T, (Aβ)_{V∖T} = 0}`. -/
def KT (A : Matrix V V (ZMod 2)) (T : Finset V) : Finset (V → ZMod 2) :=
  univ.filter (fun β => ∀ v, v ∉ T → β v = 0 ∧ (A *ᵥ β) v = 0)

lemma three_pow_zc (A : Matrix V V (ZMod 2)) (β : V → ZMod 2) :
    (3 : ℤ) ^ zc A β = ∑ T : Finset V,
      if β ∈ KT A T then (2 : ℤ) ^ (Fintype.card V - T.card) else 0 := by
  have h1 : (3 : ℤ) ^ zc A β = ∏ v, (1 + if β v = 0 ∧ (A *ᵥ β) v = 0 then (2 : ℤ) else 0) := by
    have : ∀ v, (1 + if β v = 0 ∧ (A *ᵥ β) v = 0 then (2 : ℤ) else 0)
        = if β v = 0 ∧ (A *ᵥ β) v = 0 then 3 else 1 := by
      intro v; split_ifs <;> norm_num
    simp only [this]
    rw [zc, ← prod_const, prod_filter]
  rw [h1, prod_add, powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_const_one, one_mul]
  by_cases h : β ∈ KT A T
  · rw [if_pos h]
    simp only [KT, mem_filter, mem_univ, true_and] at h
    rw [prod_congr rfl (fun v hv => if_pos (h v (mem_sdiff.1 hv).2)), prod_const, card_univ_diff]
  · rw [if_neg h]
    simp only [KT, mem_filter, mem_univ, true_and] at h
    push Not at h
    obtain ⟨v, hv, hc⟩ := h
    exact prod_eq_zero (mem_sdiff.2 ⟨mem_univ v, hv⟩) (if_neg (fun h' => hc h'.1 h'.2))

/-- `N_ℓ(G) = Σ_T 2^{-|T|} Σ_{β ∈ K_T} (-1)^{β·ℓ}` (the intermediate formula in the proof of
`prop:cutrank`), multiplied by `2^n`. -/
theorem cutrank_K (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) (ℓ : V → ZMod 2) :
    (2 : ℤ) ^ Fintype.card V * NM A ℓ
      = ∑ T : Finset V, (2 : ℤ) ^ (Fintype.card V - T.card) * ∑ β ∈ KT A T, χ (β ⬝ᵥ ℓ) := by
  rw [walsh A hs hd ℓ]
  simp only [three_pow_zc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [KT, sum_filter]
  refine sum_congr rfl fun β _ => ?_
  simp only [KT, mem_filter, mem_univ, true_and]
  split_ifs <;> ring

lemma KT_add (A : Matrix V V (ZMod 2)) (T : Finset V) (β γ : V → ZMod 2) (hβ : β ∈ KT A T)
    (hγ : γ ∈ KT A T) : β + γ ∈ KT A T := by
  simp only [KT, mem_filter, mem_univ, true_and] at *
  intro v hv
  obtain ⟨a1, a2⟩ := hβ v hv
  obtain ⟨b1, b2⟩ := hγ v hv
  simp [mulVec_add, a1, a2, b1, b2]

/-- the character sum over the subgroup `K_T`. -/
theorem charsum (A : Matrix V V (ZMod 2)) (T : Finset V) (ℓ : V → ZMod 2) :
    ∑ β ∈ KT A T, χ (β ⬝ᵥ ℓ) = if ∀ β ∈ KT A T, β ⬝ᵥ ℓ = 0 then ((KT A T).card : ℤ) else 0 := by
  split_ifs with h
  · rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun β hβ => ?_
    rw [h β hβ]; rfl
  · push Not at h
    obtain ⟨β0, hβ0, hne⟩ := h
    refine sum_involution (fun β _ => β + β0) (fun β hβ => ?_) (fun β hβ _ => ?_)
      (fun β hβ => KT_add A T β β0 hβ hβ0) (fun β _ => ?_)
    · rw [add_dotProduct, χ_add]
      have : χ (β0 ⬝ᵥ ℓ) = -1 := by unfold χ; rw [if_neg hne]
      rw [this]; ring
    · intro he
      apply hne
      have : β0 = 0 := by
        have := congrArg (· - β) he; simpa using this
      rw [this, zero_dotProduct]
    · rw [add_assoc, ← two_nsmul]
      have : (2 • β0 : V → ZMod 2) = 0 := by
        funext v; simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat]
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      rw [this, add_zero]

lemma charsum_le (A : Matrix V V (ZMod 2)) (T : Finset V) (ℓ : V → ZMod 2) :
    ∑ β ∈ KT A T, χ (β ⬝ᵥ ℓ) ≤ ∑ β ∈ KT A T, χ (β ⬝ᵥ 0) := by
  rw [charsum, charsum]
  simp only [dotProduct_zero, implies_true, if_true]
  split_ifs <;> simp

/-- `cor:max` (i): `N_ℓ(G) ≤ N_0(G)` for every `ℓ`. Faithful. -/
theorem N_le_N0 (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) (ℓ : V → ZMod 2) :
    NM A ℓ ≤ NM A 0 := by
  have h1 := cutrank_K A hs hd ℓ
  have h2 := cutrank_K A hs hd 0
  have hle : (2 : ℤ) ^ Fintype.card V * NM A ℓ ≤ (2 : ℤ) ^ Fintype.card V * NM A 0 := by
    rw [h1, h2]
    exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (charsum_le A T ℓ) (by positivity)
  have := le_of_mul_le_mul_left hle (by positivity)
  exact_mod_cast this

/-- vectors supported in `T`. -/
def DT (T : Finset V) : Finset (V → ZMod 2) :=
  Fintype.piFinset (fun v => if v ∈ T then (univ : Finset (ZMod 2)) else {0})

lemma card_DT (T : Finset V) : (DT T).card = 2 ^ T.card := by
  rw [DT, Fintype.card_piFinset]
  have : ∀ v, (if v ∈ T then (univ : Finset (ZMod 2)) else {0}).card = if v ∈ T then 2 else 1 := by
    intro v; split_ifs <;> rfl
  simp only [this]
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  congr 1; congr 1; ext v; simp

lemma card_ET (T : Finset V) :
    (Fintype.piFinset (fun v => if v ∈ T then ({0} : Finset (ZMod 2)) else univ)).card
      = 2 ^ (Fintype.card V - T.card) := by
  rw [Fintype.card_piFinset]
  have : ∀ v, (if v ∈ T then ({0} : Finset (ZMod 2)) else univ).card = if v ∈ T then 1 else 2 := by
    intro v; split_ifs <;> rfl
  simp only [this]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
  congr 1; congr 1; ext v; simp

/-- `|K_T| ≥ 2^{|T|} / 2^{n-|T|}`, i.e. `ρ_G(T) ≤ n - |T|` in the language of cut-rank. -/
theorem KT_bound (A : Matrix V V (ZMod 2)) (T : Finset V) :
    2 ^ T.card ≤ (KT A T).card * 2 ^ (Fintype.card V - T.card) := by
  classical
  set f : (V → ZMod 2) → (V → ZMod 2) := fun β v => if v ∈ T then 0 else (A *ᵥ β) v
  have h1 := card_le_mul_card_image (f := f) (DT T) (KT A T).card ?_
  · rw [card_DT] at h1
    refine h1.trans (Nat.mul_le_mul_left _ ?_)
    rw [← card_ET T]
    refine card_le_card fun γ hγ => ?_
    obtain ⟨β, _, rfl⟩ := mem_image.1 hγ
    rw [Fintype.mem_piFinset]; intro v
    simp only [f]; split_ifs with h <;> simp
  · intro γ hγ
    obtain ⟨β0, hβ0, hf0⟩ := mem_image.1 hγ
    refine card_le_card_of_injOn (fun β => β - β0) (fun β hβ => ?_) (fun β _ β' _ h => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq] at hβ
      simp only [KT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      intro v hv
      have e1 : β v = 0 := by
        have := Fintype.mem_piFinset.1 hβ.1 v; rw [if_neg hv] at this; simpa using this
      have e2 : β0 v = 0 := by
        have := Fintype.mem_piFinset.1 hβ0 v; rw [if_neg hv] at this; simpa using this
      have e3 : (A *ᵥ β) v = (A *ᵥ β0) v := by
        have := congrFun (hβ.2.trans hf0.symm) v; simpa [f, hv] using this
      simp [e1, e2, mulVec_sub, e3]
    · simpa using h

lemma sum_supset (C : Finset V) :
    ∑ T : Finset V, (if C ⊆ T then (2 : ℤ) ^ T.card else 0)
      = 2 ^ C.card * 3 ^ (Fintype.card V - C.card) := by
  have h := prod_add (fun _ : V => (2 : ℤ)) (fun v => if v ∈ C then 0 else 1) univ
  have hl : ∏ v, ((2 : ℤ) + if v ∈ C then 0 else 1) = 2 ^ C.card * 3 ^ (Fintype.card V - C.card) := by
    have : ∀ v, ((2 : ℤ) + if v ∈ C then 0 else 1) = if v ∈ C then 2 else 3 := by
      intro v; split_ifs <;> norm_num
    simp only [this]
    rw [prod_ite, prod_const, prod_const]
    congr 2
    · congr 1; ext v; simp
    · rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
      congr 2; ext v; simp
  rw [← hl, h, powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_const]
  by_cases hC : C ⊆ T
  · rw [if_pos hC, prod_congr rfl (fun v hv => if_neg (fun h' => (mem_sdiff.1 hv).2 (hC h'))),
      prod_const_one, mul_one]
  · rw [if_neg hC]
    obtain ⟨v, hvC, hvT⟩ := not_subset.1 hC
    rw [prod_eq_zero (i := v) (mem_sdiff.2 ⟨mem_univ v, hvT⟩) (by simp [hvC]), mul_zero]

/-- `prop:upper` (a): if `ℓ_v = 1` then `N_0(G) - N_ℓ(G) ≥ (3/2)^{n-1-deg v}`. Faithful. -/
theorem upper_a (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) (ℓ : V → ZMod 2)
    (v : V) (hv : ℓ v = 1) :
    ((3 : ℚ) / 2) ^ (Fintype.card V - 1 - (univ.filter (fun u => A v u ≠ 0)).card)
      ≤ (NM A 0 : ℚ) - NM A ℓ := by
  classical
  set C := insert v (univ.filter (fun u => A v u ≠ 0))
  have hvC : v ∉ univ.filter (fun u => A v u ≠ 0) := by simp [hd]
  have hCc : C.card = (univ.filter (fun u => A v u ≠ 0)).card + 1 := card_insert_of_notMem hvC
  have hCn : C.card ≤ Fintype.card V := card_le_univ C
  -- `2^n (N_0 - N_ℓ) ≥ Σ_{T ⊇ N[v]} 2^{|T|}`
  have key : (2 : ℤ) ^ C.card * 3 ^ (Fintype.card V - C.card)
      ≤ (2 : ℤ) ^ Fintype.card V * NM A 0 - 2 ^ Fintype.card V * NM A ℓ := by
    rw [cutrank_K A hs hd 0, cutrank_K A hs hd ℓ, ← sum_sub_distrib, ← sum_supset C]
    refine sum_le_sum fun T _ => ?_
    rw [← mul_sub]
    have hnn : 0 ≤ ∑ β ∈ KT A T, χ (β ⬝ᵥ 0) - ∑ β ∈ KT A T, χ (β ⬝ᵥ ℓ) := by
      have := charsum_le A T ℓ; linarith
    split_ifs with hC
    · have hev : Pi.single v 1 ∈ KT A T := by
        simp only [KT, mem_filter, mem_univ, true_and]
        intro u hu
        have huv : u ≠ v := fun h => hu (h ▸ hC (mem_insert_self v _))
        refine ⟨by simp [huv], ?_⟩
        rw [mulVec_single_one]
        by_contra hne
        have : A v u ≠ 0 := by
          have e : A u v = A v u := congrFun (congrFun hs v) u
          simpa [Matrix.col, e] using hne
        exact hu (hC (mem_insert_of_mem (by simpa using this)))
      have h0 : ∑ β ∈ KT A T, χ (β ⬝ᵥ ℓ) = 0 := by
        rw [charsum, if_neg]
        push Not
        exact ⟨_, hev, by simp [single_dotProduct, hv]⟩
      rw [h0, sub_zero, charsum, if_pos (by simp)]
      have := KT_bound A T
      have : ((2 ^ T.card : ℕ) : ℤ) ≤ ((KT A T).card * 2 ^ (Fintype.card V - T.card) : ℕ) :=
        by exact_mod_cast this
      push_cast at this
      linarith
    · exact mul_nonneg (by positivity) hnn
  set d := (univ.filter (fun u => A v u ≠ 0)).card
  have key' : ((2 : ℚ) ^ C.card * 3 ^ (Fintype.card V - C.card))
      ≤ (2 : ℚ) ^ Fintype.card V * NM A 0 - 2 ^ Fintype.card V * NM A ℓ := by exact_mod_cast key
  have hm : Fintype.card V - C.card = Fintype.card V - 1 - d := by omega
  have hN : (2 : ℚ) ^ Fintype.card V = 2 ^ (Fintype.card V - 1 - d) * 2 ^ (d + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hm, hCc, hN] at key'
  generalize Fintype.card V - 1 - d = m at key' ⊢
  have hp : (0 : ℚ) < 2 ^ (d + 1) := by positivity
  have h3 : (3 : ℚ) ^ m ≤ 2 ^ m * ((NM A 0 : ℚ) - NM A ℓ) := by
    have : (2 : ℚ) ^ (d + 1) * 3 ^ m ≤ 2 ^ (d + 1) * (2 ^ m * ((NM A 0 : ℚ) - NM A ℓ)) := by
      linarith
    exact le_of_mul_le_mul_left this hp
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- `thm:Q4` (a), inequality: `N_0(G) ≥ L(n) = Σ_k C(n,k) 2^{-min(k,n-k)}`, i.e.
`Q(G;4) = 2^n N_0(G) ≥ 2^n L(n)`. -/
theorem Q4_lower (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) :
    ∑ k ∈ range (Fintype.card V + 1), ((Fintype.card V).choose k : ℚ) * (1 / 2) ^ min k (Fintype.card V - k)
      ≤ NM A 0 := by
  have h := cutrank_K A hs hd 0
  have hT : ∀ T : Finset V, (2 : ℤ) ^ (Fintype.card V - min T.card (Fintype.card V - T.card))
      ≤ (2 : ℤ) ^ (Fintype.card V - T.card) * ∑ β ∈ KT A T, χ (β ⬝ᵥ 0) := by
    intro T
    rw [charsum, if_pos (by simp)]
    have h1 := KT_bound A T
    have h2 : 1 ≤ (KT A T).card := card_pos.2 ⟨0, by simp [KT]⟩
    have hTn : T.card ≤ Fintype.card V := card_le_univ T
    rcases le_total T.card (Fintype.card V - T.card) with hm | hm
    · rw [min_eq_left hm]
      have : ((2 ^ T.card : ℕ) : ℤ) ≤ ((KT A T).card * 2 ^ (Fintype.card V - T.card) : ℕ) := by
        exact_mod_cast h1
      push_cast at this
      have h2' : (1 : ℤ) ≤ (KT A T).card := by exact_mod_cast h2
      have hp : (0 : ℤ) < 2 ^ (Fintype.card V - T.card) := by positivity
      nlinarith
    · rw [min_eq_right hm, show Fintype.card V - (Fintype.card V - T.card) = T.card by omega]
      have : ((2 ^ T.card : ℕ) : ℤ) ≤ ((KT A T).card * 2 ^ (Fintype.card V - T.card) : ℕ) := by
        exact_mod_cast h1
      push_cast at this; linarith
  have hsum : ∑ T : Finset V, (2 : ℤ) ^ (Fintype.card V - min T.card (Fintype.card V - T.card))
      ≤ 2 ^ Fintype.card V * NM A 0 := by
    rw [h]; exact sum_le_sum fun T _ => hT T
  have hsumQ : ∑ T : Finset V, (2 : ℚ) ^ (Fintype.card V - min T.card (Fintype.card V - T.card))
      ≤ 2 ^ Fintype.card V * NM A 0 := by exact_mod_cast hsum
  have hc : ∀ T : Finset V, (2 : ℚ) ^ (Fintype.card V - min T.card (Fintype.card V - T.card))
      = 2 ^ Fintype.card V * (1 / 2) ^ min T.card (Fintype.card V - T.card) := by
    intro T
    have : min T.card (Fintype.card V - T.card) ≤ Fintype.card V := (min_le_right _ _).trans (Nat.sub_le _ _)
    rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
      Nat.sub_add_cancel this]
  simp only [hc, ← mul_sum] at hsumQ
  have hp : (0 : ℚ) < 2 ^ Fintype.card V := by positivity
  have := le_of_mul_le_mul_left hsumQ hp
  rw [← powerset_univ, sum_powerset_apply_card (fun k => (1 / 2 : ℚ) ^ min k (Fintype.card V - k)),
    card_univ] at this
  simpa [nsmul_eq_mul] using this

/-! ## The cut-rank form `eq:cutrank` -/

attribute [local instance] Classical.propDecidable

/-- general character sum over an additive subgroup of `F_2^ι`. -/
theorem charsum_gen {ι : Type*} [Fintype ι] (W : Finset (ι → ZMod 2))
    (hW : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) (ℓ : ι → ZMod 2) :
    ∑ β ∈ W, χ (β ⬝ᵥ ℓ) = if ∀ β ∈ W, β ⬝ᵥ ℓ = 0 then (W.card : ℤ) else 0 := by
  split_ifs with h
  · rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun β hβ => ?_
    rw [h β hβ]; rfl
  · push Not at h
    obtain ⟨β0, hβ0, hne⟩ := h
    refine sum_involution (fun β _ => β + β0) (fun β hβ => ?_) (fun β hβ _ => ?_)
      (fun β hβ => hW β hβ β0 hβ0) (fun β _ => ?_)
    · rw [add_dotProduct, χ_add]
      have : χ (β0 ⬝ᵥ ℓ) = -1 := by unfold χ; rw [if_neg hne]
      rw [this]; ring
    · intro he
      apply hne
      have : β0 = 0 := by
        have := congrArg (· - β) he; simpa using this
      rw [this, zero_dotProduct]
    · rw [add_assoc, ← two_nsmul]
      have : (2 • β0 : ι → ZMod 2) = 0 := by
        funext v; simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat]
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      rw [this, add_zero]

/-- `A[T, V∖T]`. -/
def cutM (A : Matrix V V (ZMod 2)) (T : Finset V) : Matrix T {v // v ∉ T} (ZMod 2) :=
  fun u w => A u w

/-- the cut-rank `ρ_G(T) = rk_{F_2} A[T, V∖T]`. -/
noncomputable def ρ (A : Matrix V V (ZMod 2)) (T : Finset V) : ℕ := (cutM A T).rank

lemma card_submodule {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Submodule (ZMod 2) (ι → ZMod 2)) :
    (univ.filter (· ∈ P)).card = 2 ^ Module.finrank (ZMod 2) P := by
  classical
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- restriction to `T`. -/
def res (T : Finset V) (β : V → ZMod 2) : T → ZMod 2 := fun u => β u
/-- extension by zero. -/
def ext0 (T : Finset V) (γ : T → ZMod 2) : V → ZMod 2 := fun v => if h : v ∈ T then γ ⟨v, h⟩ else 0

lemma mulVec_ext0 (A : Matrix V V (ZMod 2)) (T : Finset V) (γ : T → ZMod 2) (w : V) :
    (A *ᵥ ext0 T γ) w = ∑ u : T, A w u * γ u := by
  simp only [mulVec, dotProduct, ext0]
  rw [← sum_subset (subset_univ T) (fun v _ hv => by simp [hv]), ← sum_coe_sort T]
  refine sum_congr rfl fun u _ => ?_
  simp [u.2]

lemma dot_ext0 (T : Finset V) (γ : T → ZMod 2) (ℓ : V → ZMod 2) :
    ext0 T γ ⬝ᵥ ℓ = γ ⬝ᵥ res T ℓ := by
  simp only [dotProduct, ext0, res]
  rw [← sum_subset (subset_univ T) (fun v _ hv => by simp [hv]), ← sum_coe_sort T]
  refine sum_congr rfl fun u _ => ?_
  simp [u.2]

lemma ext0_res (T : Finset V) (β : V → ZMod 2) (hβ : ∀ v, v ∉ T → β v = 0) :
    ext0 T (res T β) = β := by
  funext v; simp only [ext0, res]; split_ifs with h
  · rfl
  · exact (hβ v h).symm

/-- `K_T ≅ ker A[V∖T, T]`. -/
lemma KT_eq (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (T : Finset V) (γ : T → ZMod 2) :
    ext0 T γ ∈ KT A T ↔ γ ∈ LinearMap.ker (cutM A T)ᵀ.mulVecLin := by
  simp only [KT, mem_filter, mem_univ, true_and, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h
    funext w
    have := (h w.1 w.2).2
    rw [mulVec_ext0] at this
    simp only [mulVec, dotProduct, transpose_apply, cutM, Pi.zero_apply]
    rw [← this]
    refine sum_congr rfl fun u _ => ?_
    rw [show A u w = A w u from congrFun (congrFun hs w) u]
  · intro h v hv
    refine ⟨by simp [ext0, hv], ?_⟩
    rw [mulVec_ext0]
    have := congrFun h ⟨v, hv⟩
    simp only [mulVec, dotProduct, transpose_apply, cutM, Pi.zero_apply] at this
    rw [← this]
    refine sum_congr rfl fun u _ => ?_
    rw [show A u v = A v u from congrFun (congrFun hs v) u]

lemma KT_card (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (T : Finset V) :
    (KT A T).card = (univ.filter (· ∈ LinearMap.ker (cutM A T)ᵀ.mulVecLin)).card := by
  classical
  refine card_nbij' (res T) (ext0 T) (fun β hβ => ?_) (fun γ hγ => ?_) (fun β hβ => ?_)
    (fun γ _ => ?_)
  · have hβ' : β ∈ KT A T := hβ
    have hsupp : ∀ v, v ∉ T → β v = 0 := fun v hv => by
      simp only [KT, mem_filter, mem_univ, true_and] at hβ'; exact (hβ' v hv).1
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← KT_eq A hs, ext0_res T β hsupp]; exact hβ'
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hγ
    exact (KT_eq A hs T γ).2 hγ
  · have hβ' : β ∈ KT A T := hβ
    simp only [KT, mem_filter, mem_univ, true_and] at hβ'
    exact ext0_res T β (fun v hv => (hβ' v hv).1)
  · funext u; simp [res, ext0, u.2]

/-- `|K_T| = 2^{|T| - ρ_G(T)}`. -/
theorem KT_card_rank (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (T : Finset V) :
    (KT A T).card * 2 ^ ρ A T = 2 ^ T.card ∧ ρ A T ≤ T.card := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker (cutM A T)ᵀ.mulVecLin
  rw [finrank_range_mulVecLin, rank_transpose, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h1
  rw [KT_card A hs, card_submodule, ρ, ← pow_add]
  constructor
  · congr 1; omega
  · omega

/-- `ℓ_T ⊥ K_T` iff `ℓ_T ∈ im A[T, V∖T]`. -/
theorem orth_iff (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (T : Finset V) (ℓ : V → ZMod 2) :
    (∀ β ∈ KT A T, β ⬝ᵥ ℓ = 0) ↔ res T ℓ ∈ LinearMap.range (cutM A T).mulVecLin := by
  classical
  set M := cutM A T
  set Wk := LinearMap.ker Mᵀ.mulVecLin
  set W := univ.filter (· ∈ Wk)
  set Wp := univ.filter (fun x : T → ZMod 2 => ∀ γ ∈ W, γ ⬝ᵥ x = 0)
  set Rg := univ.filter (· ∈ LinearMap.range M.mulVecLin)
  have hWadd : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W := by
    intro a ha b hb
    simp only [W, mem_filter, mem_univ, true_and] at ha hb ⊢
    exact Wk.add_mem ha hb
  -- step 1: translate to `W`
  have step1 : (∀ β ∈ KT A T, β ⬝ᵥ ℓ = 0) ↔ res T ℓ ∈ Wp := by
    simp only [Wp, W, mem_filter, mem_univ, true_and]
    constructor
    · intro h γ hγ
      rw [← dot_ext0]; exact h _ ((KT_eq A hs T γ).2 hγ)
    · intro h β hβ
      have hsupp : ∀ v, v ∉ T → β v = 0 := fun v hv => by
        simp only [KT, mem_filter, mem_univ, true_and] at hβ; exact (hβ v hv).1
      rw [← ext0_res T β hsupp, dot_ext0]
      refine h _ ?_
      rw [← KT_eq A hs, ext0_res T β hsupp]; exact hβ
  -- step 2: `range M ⊆ W^⊥`
  have step2 : Rg ⊆ Wp := by
    intro x hx
    simp only [Rg, Wp, W, mem_filter, mem_univ, true_and, LinearMap.mem_range,
      mulVecLin_apply] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    intro γ hγ
    simp only [Wk, LinearMap.mem_ker, mulVecLin_apply] at hγ
    rw [dotProduct_mulVec, ← mulVec_transpose, hγ, zero_dotProduct]
  -- step 3: `|W| · |W^⊥| = 2^{|T|}`
  have step3 : (W.card : ℤ) * Wp.card = 2 ^ T.card := by
    have e : ∑ x : T → ZMod 2, ∑ γ ∈ W, χ (γ ⬝ᵥ x) = 2 ^ T.card := by
      rw [sum_comm]
      simp only [sum_χ_dot, Fintype.card_coe]
      rw [sum_ite_eq' W 0, if_pos]
      simp only [W, mem_filter, mem_univ, true_and]; exact Wk.zero_mem
    rw [← e]
    simp only [charsum_gen W hWadd]
    have hc : ∑ x ∈ Wp, (W.card : ℤ) = Wp.card * W.card := by rw [sum_const, nsmul_eq_mul]
    rw [mul_comm, ← hc]
    simp only [Wp, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  have hW : W.card * 2 ^ ρ A T = 2 ^ T.card := by
    have := (KT_card_rank A hs T).1; rwa [KT_card A hs] at this
  have hWp : Wp.card = 2 ^ ρ A T := by
    have h1 : ((W.card : ℤ)) * Wp.card = W.card * 2 ^ ρ A T := by
      rw [step3]; exact_mod_cast hW.symm
    have hpos : (W.card : ℤ) ≠ 0 := by
      have : 0 < W.card := card_pos.2 ⟨0, by simp [W, Wk]⟩
      exact_mod_cast this.ne'
    have := mul_left_cancel₀ hpos h1
    exact_mod_cast this
  have hRg : Rg.card = 2 ^ ρ A T := by
    simp only [Rg]; rw [card_submodule, finrank_range_mulVecLin]; rfl
  have heq : Rg = Wp := eq_of_subset_of_card_le step2 (by rw [hWp, hRg])
  rw [step1, ← heq]
  simp [Rg]

/-- `prop:cutrank`, `eq:cutrank`: `N_ℓ(G) = Σ_T 2^{-ρ_G(T)} [ℓ_T ∈ im A[T, V∖T]]`. Faithful. -/
theorem cutrank (A : Matrix V V (ZMod 2)) (hs : Aᵀ = A) (hd : ∀ v, A v v = 0) (ℓ : V → ZMod 2) :
    (NM A ℓ : ℚ) = ∑ T : Finset V, (1 / 2 : ℚ) ^ ρ A T *
      (if res T ℓ ∈ LinearMap.range (cutM A T).mulVecLin then 1 else 0) := by
  have h := cutrank_K A hs hd ℓ
  have hQ : (2 : ℚ) ^ Fintype.card V * NM A ℓ
      = ∑ T : Finset V, (2 : ℚ) ^ (Fintype.card V - T.card) * ∑ β ∈ KT A T, (χ (β ⬝ᵥ ℓ) : ℚ) := by
    exact_mod_cast h
  have hp : (2 : ℚ) ^ Fintype.card V ≠ 0 := by positivity
  rw [← mul_right_inj' hp, hQ, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  have hc : ∑ β ∈ KT A T, (χ (β ⬝ᵥ ℓ) : ℚ) = ((∑ β ∈ KT A T, χ (β ⬝ᵥ ℓ) : ℤ) : ℚ) := by push_cast; rfl
  rw [hc, charsum, ← orth_iff A hs T ℓ]
  obtain ⟨hK, hρ⟩ := KT_card_rank A hs T
  have hT : T.card ≤ Fintype.card V := card_le_univ T
  split_ifs with h1
  · have hKq : ((KT A T).card : ℚ) * 2 ^ ρ A T = 2 ^ T.card := by exact_mod_cast hK
    push_cast
    have e1 : (2 : ℚ) ^ Fintype.card V = 2 ^ (Fintype.card V - T.card) * 2 ^ T.card := by
      rw [← pow_add]; congr 1; omega
    rw [e1, ← hKq]
    have : (2 : ℚ) ^ ρ A T ≠ 0 := by positivity
    field_simp
    rw [mul_assoc, ← mul_pow]; norm_num
  · simp

end Cut
end ParitySets

#print axioms ParitySets.Cut.walsh
#print axioms ParitySets.Cut.cutrank_K
#print axioms ParitySets.Cut.N_le_N0
#print axioms ParitySets.Cut.upper_a
#print axioms ParitySets.Cut.Q4_lower
#print axioms ParitySets.Cut.KT_card_rank
#print axioms ParitySets.Cut.orth_iff
#print axioms ParitySets.Cut.cutrank
