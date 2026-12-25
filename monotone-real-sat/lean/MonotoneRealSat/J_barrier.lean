import Mathlib

/-!
# Article J — `prop:barrier` (borne de dimension) et `prop:limits`(a), partie quantitative

Cadre : `n` variables booléennes ; une clause est un ensemble d'au plus 3 littéraux ; un gabarit
a des clauses fixes `F` et des paquets optionnels `O_e`, `e ∈ U = 𝔽_q × 𝔽_q` ; pour un motif
`X ⊆ U`, un modèle satisfait `F` et tous les paquets `O_e`, `e ∉ X` (présents).
`barrier_dim` : si (i) chaque graphe `Γ(P)`, `P ∈ 𝒫_h`, a un modèle et (ii) aucun `Γ(P) \ {π}`
n'en a, alors `q^h ≤ ∑_{j ≤ 3h} C(n,j)` (preuve de l'article : polynômes multilinéaires de degré
`≤ 3h`, matrice diagonale permutée). `barrier` : si de plus `q ≥ 8`, `n ≥ (3/e) h q^{1/3}`.
Écart : les paquets ne sont pas supposés disjoints (inutile), les clauses ont au plus 3 littéraux
(sans exiger des variables distinctes).
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MonotoneRealSat

section graphB

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `P(a)` for the polynomial with coefficient vector `c` (degree `< h`). -/
def peval {h : ℕ} (c : Fin h → K) (a : K) : K := ∑ i : Fin h, c i * a ^ (i : ℕ)

/-- The graph `Γ(P) = {(a, P(a)) : a ∈ 𝔽_q}`. -/
def graph {h : ℕ} (c : Fin h → K) : Finset (K × K) := univ.image (fun a => (a, peval c a))

lemma mem_graph {h : ℕ} (c : Fin h → K) (p : K × K) : p ∈ graph c ↔ peval c p.1 = p.2 := by
  simp only [graph, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro hp; exact ⟨p.1, by rw [hp]⟩

lemma card_graph {h : ℕ} (c : Fin h → K) : (graph c).card = Fintype.card K := by
  rw [graph, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ]

/-- Interpolation count: at most `q^{h-m}` polynomials of degree `< h` have a given set `S` of
`m ≤ h` points in their graph. -/
lemma card_graph_supset {h : ℕ} (S : Finset (K × K)) (hm : S.card ≤ h) :
    (univ.filter (fun c : Fin h → K => S ⊆ graph c)).card ≤ Fintype.card K ^ (h - S.card) := by
  set m := S.card
  by_cases hinj : Set.InjOn Prod.fst (S : Set (K × K))
  · -- enumerate the points of `S`
    let e := S.equivFin.symm
    let a : Fin m → K := fun k => (e k).1.1
    let b : Fin m → K := fun k => (e k).1.2
    have ha : Function.Injective a := by
      intro k l hkl
      have := hinj (e k).2 (e l).2 hkl
      exact e.injective (Subtype.ext this)
    let tail : (Fin h → K) → (Fin (h - m) → K) := fun c i => c ⟨m + i, by omega⟩
    have hsol : ∀ c ∈ univ.filter (fun c : Fin h → K => S ⊆ graph c), ∀ k, peval c (a k) = b k := by
      intro c hc k
      rw [mem_filter] at hc
      exact (mem_graph c _).mp (hc.2 (e k).2)
    calc (univ.filter (fun c : Fin h → K => S ⊆ graph c)).card
        ≤ (univ : Finset (Fin (h - m) → K)).card := by
          apply card_le_card_of_injOn tail (fun _ _ => mem_univ _)
          intro c hc c' hc' htl
          -- the difference vanishes on the tail and at the `m` points
          funext i
          by_cases hi : (i : ℕ) < m
          · let δ : Fin m → K := fun k => c (Fin.castLE hm k) - c' (Fin.castLE hm k)
            have hvan : ∀ i : Fin h, m ≤ (i : ℕ) → c i - c' i = 0 := by
              intro i hi
              have := congrFun htl ⟨i - m, by omega⟩
              simp only [tail] at this
              have e1 : (⟨m + (i - m), by omega⟩ : Fin h) = i := Fin.ext (by simp; omega)
              rw [e1] at this; rw [this, sub_self]
            have hV : Matrix.vandermonde a *ᵥ δ = 0 := by
              funext k
              have h1 := hsol c hc k
              have h2 := hsol c' hc' k
              simp only [peval] at h1 h2
              have hdiff : ∑ i : Fin h, (c i - c' i) * a k ^ (i : ℕ) = 0 := by
                simp only [sub_mul, sum_sub_distrib, h1, h2, sub_self]
              have himg : ∑ x : Fin m, (c (Fin.castLE hm x) - c' (Fin.castLE hm x)) *
                  a k ^ ((Fin.castLE hm x : Fin h) : ℕ) =
                    ∑ i : Fin h, (c i - c' i) * a k ^ (i : ℕ) := by
                rw [← sum_image (s := univ) (g := Fin.castLE hm)
                  (f := fun i : Fin h => (c i - c' i) * a k ^ (i : ℕ))
                  (fun x _ y _ hxy => Fin.castLE_injective hm hxy)]
                · apply sum_subset (subset_univ _)
                  intro i _ hi
                  have : m ≤ (i : ℕ) := by
                    by_contra hlt; push Not at hlt
                    exact hi (mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, Fin.ext rfl⟩)
                  rw [hvan i this, zero_mul]
              simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde, Matrix.of_apply,
                Pi.zero_apply, δ]
              rw [← hdiff, ← himg]; apply sum_congr rfl; intro x _; rw [Fin.val_castLE]; ring
            have hδ := Matrix.eq_zero_of_mulVec_eq_zero
              (Matrix.det_vandermonde_ne_zero_iff.mpr ha) hV
            have := congrFun hδ ⟨i, hi⟩
            simp only [δ, Pi.zero_apply, sub_eq_zero] at this
            exact this
          · have := congrFun htl ⟨i - m, by omega⟩
            simp only [tail] at this
            have e1 : (⟨m + (i - m), by omega⟩ : Fin h) = i := Fin.ext (by simp; omega)
            rwa [e1] at this
      _ = Fintype.card K ^ (h - m) := by simp
  · -- two points of `S` share their first coordinate: no polynomial
    have : univ.filter (fun c : Fin h → K => S ⊆ graph c) = ∅ := by
      apply filter_false_of_mem
      intro c _ hc
      apply hinj
      intro p hp p' hp' hpp
      have h1 := (mem_graph c p).mp (hc hp)
      have h2 := (mem_graph c p').mp (hc hp')
      exact Prod.ext hpp (by rw [← h1, ← h2, hpp])
    rw [this]; simp


/-! ### Templates -/

variable {n : ℕ}

/-- A literal: a variable and the value that makes it true. -/
abbrev LitB (n : ℕ) := Fin n × Bool

/-- `z` satisfies the clause `C`. -/
def SatC (z : Fin n → Bool) (C : Finset (LitB n)) : Prop := ∃ l ∈ C, z l.1 = l.2

/-- A deletion template: fixed clauses and optional packets indexed by `U = K × K`. -/
structure Templ (K : Type*) (n : ℕ) where
  F : Finset (Finset (LitB n))
  O : K × K → Finset (Finset (LitB n))
  hO : ∀ e, ∀ C ∈ O e, C.card ≤ 3

/-- `z` is a model of the template for the pattern `X` (packets `e ∉ X` present). -/
def Templ.Model (T : Templ K n) (X : Finset (K × K)) (z : Fin n → Bool) : Prop :=
  (∀ C ∈ T.F, SatC z C) ∧ ∀ e, e ∉ X → ∀ C ∈ T.O e, SatC z C

/-! ### Multilinear functions of degree `≤ k` -/

/-- `χ_T(z) = ∏_{i ∈ T} z_i`. -/
def chi (T : Finset (Fin n)) (z : Fin n → Bool) : ℝ := if ∀ i ∈ T, z i = true then 1 else 0

/-- The span of the `χ_T`, `|T| ≤ k`. -/
noncomputable def Wd (n k : ℕ) : Submodule ℝ ((Fin n → Bool) → ℝ) :=
  Submodule.span ℝ (Set.image chi {T : Finset (Fin n) | T.card ≤ k})

lemma Wd_mono {a b : ℕ} (h : a ≤ b) : Wd n a ≤ Wd n b :=
  Submodule.span_mono (Set.image_mono (fun T hT => le_trans hT h))

lemma chi_mul (T S : Finset (Fin n)) : chi T * chi S = chi (T ∪ S) := by
  funext z; simp only [Pi.mul_apply, chi, Finset.forall_mem_union]
  by_cases h1 : ∀ i ∈ T, z i = true <;> by_cases h2 : ∀ i ∈ S, z i = true
  all_goals split_ifs <;> simp_all

lemma Wd_mul {a b : ℕ} {f g : (Fin n → Bool) → ℝ} (hf : f ∈ Wd n a) (hg : g ∈ Wd n b) :
    f * g ∈ Wd n (a + b) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨S, hS, rfl⟩ := hy
      rw [chi_mul]
      exact Submodule.subset_span ⟨T ∪ S, (card_union_le T S).trans (Nat.add_le_add hT hS), rfl⟩
    | zero => simp
    | add y y' _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add x x' _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-- `[ℓ false at z]`. -/
def litF (l : LitB n) (z : Fin n → Bool) : ℝ := if z l.1 = l.2 then 0 else 1

lemma litF_mem (l : LitB n) : litF l ∈ Wd n 1 := by
  obtain ⟨i, b⟩ := l
  cases b with
  | false =>
    have : litF (i, false) = chi {i} := by
      funext z; simp only [litF, chi, mem_singleton, forall_eq]; cases z i <;> simp
    rw [this]; exact Submodule.subset_span ⟨{i}, by simp, rfl⟩
  | true =>
    have : litF (i, true) = chi ∅ - chi {i} := by
      funext z; simp only [litF, chi, mem_singleton, forall_eq, Pi.sub_apply]
      cases z i <;> simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨∅, by simp, rfl⟩)
      (Submodule.subset_span ⟨{i}, by simp, rfl⟩)

/-- `v_C(z) = ∏_{ℓ ∈ C} [ℓ false at z]`. -/
def vC (C : Finset (LitB n)) : (Fin n → Bool) → ℝ := ∏ l ∈ C, litF l

lemma vC_mem (C : Finset (LitB n)) : vC C ∈ Wd n C.card := by
  induction C using Finset.induction_on with
  | empty =>
    have : vC (∅ : Finset (LitB n)) = chi ∅ := by funext z; simp [vC, chi]
    rw [this]; exact Submodule.subset_span ⟨∅, by simp, rfl⟩
  | insert l C hl ih =>
    rw [vC, prod_insert hl, card_insert_of_notMem hl, add_comm]
    exact Wd_mul (litF_mem l) ih

lemma vC_eq_zero_iff (C : Finset (LitB n)) (z : Fin n → Bool) : vC C z = 0 ↔ SatC z C := by
  simp only [vC, Finset.prod_apply, prod_eq_zero_iff, litF, SatC]
  constructor
  · rintro ⟨l, hl, h⟩; refine ⟨l, hl, ?_⟩; by_contra h'; rw [if_neg h'] at h; exact one_ne_zero h
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [if_pos h]⟩

lemma vC_nonneg (C : Finset (LitB n)) (z : Fin n → Bool) : 0 ≤ vC C z := by
  simp only [vC, Finset.prod_apply]; apply prod_nonneg; intro l _; simp only [litF]
  split_ifs <;> norm_num

lemma finrank_Wd_aux (k : ℕ) (Φ : ι → ((Fin n → Bool) → ℝ)) [Fintype ι]
    (hΦ : LinearIndependent ℝ Φ) (hmem : ∀ i, Φ i ∈ Wd n k) :
    Fintype.card ι ≤ ∑ j ∈ range (k + 1), n.choose j := by
  classical
  set w : Finset ((Fin n → Bool) → ℝ) := (univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).image chi
  have hspan : Set.range Φ ≤ Submodule.span ℝ (w : Set ((Fin n → Bool) → ℝ)) := by
    rintro _ ⟨i, rfl⟩
    have := hmem i
    unfold Wd at this
    have hw : (w : Set ((Fin n → Bool) → ℝ)) = chi '' {T | T.card ≤ k} := by ext f; simp [w]
    rw [hw]; exact this
  have h1 := linearIndependent_le_span_aux' Φ hΦ (w : Set ((Fin n → Bool) → ℝ)) hspan
  have hc : Fintype.card (w : Set ((Fin n → Bool) → ℝ)) = w.card := by
    rw [← Set.toFinset_card]; simp
  rw [hc] at h1
  refine h1.trans (card_image_le.trans ?_)
  have : univ.filter (fun T : Finset (Fin n) => T.card ≤ k) =
      (range (k + 1)).biUnion (fun j => powersetCard j univ) := by
    ext T; simp [mem_powersetCard, Nat.lt_succ_iff]
  rw [this]
  refine card_biUnion_le.trans (le_of_eq ?_)
  simp [card_powersetCard]

/-- `prop:barrier`, dimension count: `∑_{j ≤ 3h} C(n,j) ≥ q^h`. -/
theorem barrier_dim (h : ℕ) (hhq : h ≤ Fintype.card K) (T : Templ K n)
    (hi : ∀ c : Fin h → K, ∃ z, T.Model (graph c) z)
    (hii : ∀ c : Fin h → K, ∀ π ∈ graph c, ∀ z, ¬ T.Model ((graph c).erase π) z) :
    Fintype.card K ^ h ≤ ∑ j ∈ range (3 * h + 1), n.choose j := by
  classical
  -- `h` distinct points
  let a : Fin h → K := fun i => (Fintype.equivFin K).symm (Fin.castLE hhq i)
  have ha : Function.Injective a := fun i j hij =>
    Fin.castLE_injective hhq ((Fintype.equivFin K).symm.injective hij)
  -- interpolation: the values at the `a i` determine the polynomial
  have huniq : ∀ c c' : Fin h → K, (∀ i, peval c (a i) = peval c' (a i)) → c = c' := by
    intro c c' hcc
    set S : Finset (K × K) := univ.image (fun i => (a i, peval c (a i)))
    have hS : S.card = h := by
      rw [card_image_of_injective _ (fun i j hij => ha (Prod.mk.inj hij).1)]; simp
    have hle := card_graph_supset (h := h) S (by rw [hS])
    rw [hS, Nat.sub_self, pow_zero] at hle
    have hc : c ∈ univ.filter (fun c : Fin h → K => S ⊆ graph c) := by
      simp only [mem_filter, mem_univ, true_and]
      intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact (mem_graph c _).mpr rfl
    have hc' : c' ∈ univ.filter (fun c : Fin h → K => S ⊆ graph c) := by
      simp only [mem_filter, mem_univ, true_and]
      intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact (mem_graph c' _).mpr (hcc i).symm
    exact card_le_one.mp hle c hc c' hc'
  have hsurj : Function.Surjective (fun c : Fin h → K => fun i => peval c (a i)) := by
    apply Finite.injective_iff_surjective.mp
    intro c c' hcc; exact huniq c c' (fun i => congrFun hcc i)
  choose interp hinterp using hsurj
  choose zf hzf using hi
  -- `β_e = ∑_{C ∈ O_e} v_C`, `Φ_b = ∏_i β_{(a_i, b_i)}`
  let β : K × K → (Fin n → Bool) → ℝ := fun e => ∑ C ∈ T.O e, vC C
  have hβmem : ∀ e, β e ∈ Wd n 3 := fun e => Submodule.sum_mem _ (fun C hC =>
    Wd_mono (T.hO e C hC) (vC_mem C))
  have hβnn : ∀ e z, 0 ≤ β e z := fun e z => by
    simp only [β, Finset.sum_apply]; exact sum_nonneg (fun C _ => vC_nonneg C z)
  -- `β_{a,b}(z(P)) = 0` if `b ≠ P(a)`, `> 0` if `b = P(a)`
  have hβ0 : ∀ c : Fin h → K, ∀ e, e ∉ graph c → β e (zf c) = 0 := by
    intro c e he
    simp only [β, Finset.sum_apply]
    exact sum_eq_zero (fun C hC => (vC_eq_zero_iff C _).mpr ((hzf c).2 e he C hC))
  have hβpos : ∀ c : Fin h → K, ∀ e, e ∈ graph c → β e (zf c) ≠ 0 := by
    intro c e he h0
    apply hii c e he (zf c)
    refine ⟨(hzf c).1, fun e' he' C hC => ?_⟩
    by_cases hee : e' = e
    · subst hee
      simp only [β, Finset.sum_apply] at h0
      have := (sum_eq_zero_iff_of_nonneg (fun C _ => vC_nonneg C (zf c))).mp h0 C hC
      exact (vC_eq_zero_iff C _).mp this
    · exact (hzf c).2 e' (fun h => he' (mem_erase.mpr ⟨hee, h⟩)) C hC
  let Φ : (Fin h → K) → (Fin n → Bool) → ℝ := fun b => ∏ i, β (a i, b i)
  have hΦmem : ∀ b, Φ b ∈ Wd n (3 * h) := by
    intro b
    have : ∀ s : Finset (Fin h), ∏ i ∈ s, β (a i, b i) ∈ Wd n (3 * s.card) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : (∏ i ∈ (∅ : Finset (Fin h)), β (a i, b i)) = chi ∅ := by funext z; simp [chi]
        rw [this]; exact Submodule.subset_span ⟨∅, by simp, rfl⟩
      | insert i s hi ih =>
        rw [prod_insert hi, card_insert_of_notMem hi, mul_add, mul_one, add_comm]
        exact Wd_mul (hβmem _) ih
    simpa using this univ
  have hΦval : ∀ b b', Φ b (zf (interp b')) ≠ 0 ↔ b = b' := by
    intro b b'
    simp only [Φ, Finset.prod_apply, ne_eq, prod_eq_zero_iff, not_exists, not_and]
    constructor
    · intro hne
      funext i
      by_contra hbi
      apply hne i (mem_univ _)
      apply hβ0
      rw [mem_graph]; intro h'
      apply hbi
      have := congrFun (hinterp b') i
      simp only at this h'
      rw [← h', this]
    · rintro rfl i _
      apply hβpos
      rw [mem_graph]
      exact congrFun (hinterp b) i
  have hli : LinearIndependent ℝ Φ := by
    rw [linearIndependent_iff']
    intro s g hg b hb
    have := congrFun hg (zf (interp b))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [sum_eq_single b] at this
    · exact (mul_eq_zero.mp this).resolve_right ((hΦval b b).mpr rfl)
    · intro b' _ hb'
      have : Φ b' (zf (interp b)) = 0 := by
        by_contra h'; exact hb' ((hΦval b' b).mp h')
      rw [this, mul_zero]
    · intro h'; exact absurd hb h'
  have := finrank_Wd_aux (3 * h) Φ hli hΦmem
  simpa using this

/-! ### Numerical part -/

/-- `∑_{j ≤ k} C(n,j) ≤ (e n / k)^k` for `1 ≤ k ≤ n`. -/
lemma sum_choose_le_exp (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ((∑ j ∈ range (k + 1), n.choose j : ℕ) : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hk hkn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set x : ℝ := k / n with hx
  have hx0 : 0 < x := div_pos hkR hn
  have hx1 : x ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hkn)
  have hxk : 0 < x ^ k := pow_pos hx0 k
  have step1 : ((∑ j ∈ range (k + 1), n.choose j : ℕ) : ℝ) ≤
      (∑ j ∈ range (k + 1), (n.choose j : ℝ) * x ^ j) / x ^ k := by
    rw [le_div_iff₀ hxk, Nat.cast_sum, sum_mul]
    apply sum_le_sum; intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 hj') (Nat.cast_nonneg _)
  have step2 : (∑ j ∈ range (k + 1), (n.choose j : ℝ) * x ^ j) ≤ (x + 1) ^ n := by
    rw [add_pow]
    calc (∑ j ∈ range (k + 1), (n.choose j : ℝ) * x ^ j)
        ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * x ^ j :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
            (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _))
      _ = ∑ m ∈ range (n + 1), x ^ m * 1 ^ (n - m) * (n.choose m : ℝ) := by
          apply sum_congr rfl; intro m _; ring
  have step3 : (x + 1) ^ n ≤ Real.exp k := by
    calc (x + 1) ^ n ≤ (Real.exp x) ^ n :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) n
      _ = Real.exp k := by
          rw [← Real.exp_nat_mul]; congr 1; rw [hx]; field_simp
  calc ((∑ j ∈ range (k + 1), n.choose j : ℕ) : ℝ)
      ≤ (x + 1) ^ n / x ^ k := step1.trans (div_le_div_of_nonneg_right step2 hxk.le)
    _ ≤ Real.exp k / x ^ k := div_le_div_of_nonneg_right step3 hxk.le
    _ = (Real.exp 1 * n / k) ^ k := by
        rw [hx, div_pow, div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
        field_simp

/-- `prop:barrier`, as stated: under (i), (ii), with `q = |K| ≥ 8` and `1 ≤ h ≤ q`,
`∑_{j ≤ 3h} C(n,j) ≥ q^h` (`barrier_dim`) and `n ≥ (3/e) h q^{1/3}`.
Écart : aucun (la disjonction des paquets n'est pas utilisée). -/
theorem barrier (h : ℕ) (hh : 1 ≤ h) (hhq : h ≤ Fintype.card K) (hq : 8 ≤ Fintype.card K)
    (T : Templ K n)
    (hi : ∀ c : Fin h → K, ∃ z, T.Model (graph c) z)
    (hii : ∀ c : Fin h → K, ∀ π ∈ graph c, ∀ z, ¬ T.Model ((graph c).erase π) z) :
    Fintype.card K ^ h ≤ ∑ j ∈ range (3 * h + 1), n.choose j ∧
    3 / Real.exp 1 * h * (Fintype.card K : ℝ) ^ ((1 : ℝ) / 3) ≤ n := by
  have hd := barrier_dim h hhq T hi hii
  refine ⟨hd, ?_⟩
  set q := Fintype.card K
  by_cases h3 : 3 * h ≤ n
  · have hb := sum_choose_le_exp n (3 * h) (by omega) h3
    have hqR : ((q ^ h : ℕ) : ℝ) ≤ (Real.exp 1 * n / (3 * h : ℕ)) ^ (3 * h) :=
      (Nat.cast_le.mpr hd).trans hb
    set Q : ℝ := (q : ℝ) ^ ((1 : ℝ) / 3)
    have hQ0 : 0 ≤ Q := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hQ3 : Q ^ 3 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hA0 : 0 ≤ Real.exp 1 * n / (3 * h : ℕ) := by positivity
    have hpow : Q ^ (3 * h) ≤ (Real.exp 1 * n / (3 * h : ℕ)) ^ (3 * h) := by
      rw [pow_mul, hQ3]; push_cast at hqR ⊢; exact hqR
    have hQle := (pow_le_pow_iff_left₀ hQ0 hA0 (by omega : 3 * h ≠ 0)).mp hpow
    have he := Real.exp_pos 1
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    push_cast at hQle
    rw [le_div_iff₀ (by positivity)] at hQle
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ he]
    nlinarith
  · exfalso
    push Not at h3
    have hsum : ∑ j ∈ range (3 * h + 1), n.choose j = 2 ^ n := by
      rw [← Nat.sum_range_choose]
      symm; apply sum_subset (range_subset_range.mpr (by omega))
      intro j hj hj'; apply Nat.choose_eq_zero_of_lt
      have := mem_range.mp hj; have := mem_range.not.mp hj'; omega
    rw [hsum] at hd
    have e8 : 2 ^ (3 * h) = 8 ^ h := by rw [pow_mul]; norm_num
    have h8 : 8 ^ h ≤ q ^ h := Nat.pow_le_pow_left hq h
    have h2 : 2 ^ n < 2 ^ (3 * h) := Nat.pow_lt_pow_right (by norm_num) h3
    rw [e8] at h2
    exact absurd (h8.trans (hd.trans h2.le)) (by
      intro hc; exact (lt_irrefl _ (lt_of_le_of_lt (h8.trans hd) h2)))

end graphB

end MonotoneRealSat

#print axioms MonotoneRealSat.barrier_dim
#print axioms MonotoneRealSat.barrier
