import Mathlib
import IsingMinusTwo.I_FptCore

/-!
# Article I — Theorem C (`cor:lambdastar`, `thm:lambdaprime`)

Algorithm (`lpAlgo`): peel the vertices of degree `≤ 1` into the field (`lem:fold`), split the
2-core into connected components; on a component `C` call the ADE oracle if `A[C] + 2I ⪰ 0`,
otherwise enumerate the `2^{|C|}` colourings (`minE`, by definition a minimum over all subsets).
Cost model: one unit per oracle call and `2^{|C|}` units for an enumeration (each unit is one
polynomial evaluation of `E`); see `I_Fpt` for the oracle specification.

The structure theorem of Acharya–Jiang [AJ24] is an external, explicit hypothesis `AJHyp λ̃ N`:
every connected graph on more than `N` vertices with `-λ̃ < λ_min < -2` has a vertex of degree
`1` ([AJ24, Cor. 1.7] gives `λ̃ = λ*`, `N = 17`; [AJ24, Thm 8.1] gives, for every
`λ̃ ∈ (λ*, λ')`, some `N(λ̃)`: augmented path extensions have a leaf).

* `thm_C` : if `λ_min(A) > -λ̃` and `AJHyp λ̃ N`, `lpAlgo` returns `min E_{A,h}` with at most
  `n (1 + 2^N)` units of cost (and it does not use `λ̃` or `N`).
* `cor_lambdastar` : `λ̃ = λ*`, `N = 17`: cost `≤ n (1 + 2^17)`.
* `thm_lambdaprime` : for every `λ < λ'` (given [AJ24, Thm 8.1] for all `λ̃ < λ'`) and graphs
  with `λ_min ≥ -λ`, cost `≤ n (1 + 2^{N(λ)})`.
-/

namespace IsingMinusTwo.ThmC

open Finset IsingMinusTwo.Fpt IsingMinusTwo.FptCore

variable {n : ℕ}

/-- `A[C] + t I ≻ 0`, i.e. `λ_min(A[C]) > -t`. -/
def PDon (A : Fin n → Fin n → ℤ) (C : Finset (Fin n)) (t : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, i ∉ C → x i = 0) → x ≠ 0 →
    0 < ∑ i, ∑ j, x i * ((A i j : ℝ) + if i = j then t else 0) * x j

/-- **Acharya–Jiang** (external, explicit hypothesis): every connected graph (here: a connected
induced subgraph `A[C]` of a graph) on more than `N` vertices with `-λ̃ < λ_min < -2` has a
vertex of degree `1`. -/
def AJHyp (lt : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℤ), (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i j, A i j = 0 ∨ A i j = 1) → ∀ C : Finset (Fin n),
    (∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (Adj A C) v w) → N < C.card →
    PDon A C lt → ¬ PSDon A C → ∃ v ∈ C, deg A C v ≤ 1

/-- Solve one component. -/
def solveComp (A : Fin n → Fin n → ℤ) (O : Oracles n) (C : Finset (Fin n)) (h : Fin n → ℚ) :
    ℚ × ℕ :=
  if O.psd C then (O.ade C h, 1) else (minE A C h, 2 ^ C.card)

/-- The algorithm of Theorem C. -/
def lpAlgo (A : Fin n → Fin n → ℤ) (O : Oracles n) (h : Fin n → ℚ) : ℚ × ℕ :=
  ((peel A n Finset.univ h).2.2 +
    ((compList A (peel A n Finset.univ h).1 n (peel A n Finset.univ h).1).map
      fun C => (solveComp A O C (peel A n Finset.univ h).2.1).1).sum,
   ((compList A (peel A n Finset.univ h).1 n (peel A n Finset.univ h).1).map
      fun C => (solveComp A O C (peel A n Finset.univ h).2.1).2).sum)

lemma deg_comp (A : Fin n → Fin n → ℤ) (K : Finset (Fin n)) {v x : Fin n} (hv : v ∈ K)
    (hx : x ∈ comp A K v) : deg A (comp A K v) x = deg A K x := by
  unfold deg
  congr 1
  ext w
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hw, h1, h2⟩; exact ⟨comp_sub A K hv hw, h1, h2⟩
  · rintro ⟨hw, h1, h2⟩; exact ⟨comp_closed A K hx hw h2, h1, h2⟩

/-- **Theorem C, general form.** -/
theorem thm_C {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) (he : ∀ i j, A i j = 0 ∨ A i j = 1)
    {lt : ℝ} {N : ℕ} (hAJ : AJHyp lt N) (hpd : PDon A Finset.univ lt) (h : Fin n → ℚ) :
    (lpAlgo A O h).1 = minE A Finset.univ h ∧ (lpAlgo A O h).2 ≤ n * (1 + 2 ^ N) := by
  set K := (peel A n Finset.univ h).1
  obtain ⟨p1, -, p3, -⟩ := peel_spec A hs hd n Finset.univ h (by simp)
  have hKK : ∀ v ∈ K, comp A K v ⊆ K := fun v hv => comp_sub A K hv
  obtain ⟨c1, c2, c3⟩ := compList_spec A K hs (peel A n Finset.univ h).2.1 n K subset_rfl hKK
    (by simpa using Finset.card_le_univ K)
  constructor
  · show _ + _ = _
    rw [p1, c2]
    have : ∀ C ∈ compList A K n K, (solveComp A O C (peel A n Finset.univ h).2.1).1 =
        minE A C (peel A n Finset.univ h).2.1 := by
      intro C _
      unfold solveComp
      split_ifs with hp
      · exact hO.2 _ _ ((hO.1 C).mp hp)
      · rfl
    rw [List.map_congr_left this]; ring
  · show (List.map _ _).sum ≤ _
    have hb : ∀ x ∈ (compList A K n K).map
        (fun C => (solveComp A O C (peel A n Finset.univ h).2.1).2), x ≤ 1 + 2 ^ N := by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hvK, rfl⟩ := c1 C hC
      unfold solveComp
      split_ifs with hp
      · simp
      · have hnp : ¬ PSDon A (comp A K v) := by rw [← hO.1]; simpa using hp
        have hcard : (comp A K v).card ≤ N := by
          by_contra hgt; push Not at hgt
          have hconn : ∀ a ∈ comp A K v, ∀ b ∈ comp A K v,
              Relation.ReflTransGen (Adj A (comp A K v)) a b := by
            -- reachability inside the component
            have hsub : ∀ a b, Adj A K a b → a ∈ comp A K v → Adj A (comp A K v) a b := by
              intro a b hab ha
              exact ⟨ha, comp_closed A K ha hab.2.1 hab.2.2, hab.2.2⟩
            have key : ∀ b, Relation.ReflTransGen (Adj A K) v b →
                Relation.ReflTransGen (Adj A (comp A K v)) v b := by
              intro b hb
              induction hb with
              | refl => exact Relation.ReflTransGen.refl
              | tail hab hbc ih =>
                rename_i b' c'
                have hb'm : b' ∈ comp A K v := (mem_comp_iff A K hs hvK b').mpr hab
                exact Relation.ReflTransGen.tail ih (hsub _ _ hbc hb'm)
            have hsymm : ∀ a b, Adj A (comp A K v) a b → Adj A (comp A K v) b a :=
              fun a b hab => ⟨hab.2.1, hab.1, by rw [hs]; exact hab.2.2⟩
            intro a ha b hb
            have h1 := key a ((mem_comp_iff A K hs hvK a).mp ha)
            have h2 := key b ((mem_comp_iff A K hs hvK b).mp hb)
            exact (rtg_symm hsymm h1).trans h2
          have hpdC : PDon A (comp A K v) lt := fun x _ hx0 => hpd x (fun i hi => absurd
            (Finset.mem_univ i) hi) hx0
          obtain ⟨x, hx, hxd⟩ := hAJ n A hs hd he (comp A K v) hconn hgt hpdC hnp
          have h2 : 2 ≤ deg A K x := p3 x (comp_sub A K hvK hx)
          rw [deg_comp A K hvK hx] at hxd
          omega
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hcard
        omega
    have := List.sum_le_card_nsmul _ _ hb
    rw [List.length_map, smul_eq_mul] at this
    have hl : (compList A K n K).length ≤ n := le_trans c3 (by simpa using Finset.card_le_univ K)
    exact le_trans this (Nat.mul_le_mul_right _ hl)

/-- **`cor:lambdastar`** (Theorem C, first case): for graphs with `λ_min > -λ*`, given
[AJ24, Cor. 1.7] in the form `AJHyp λ* 17`, `lpAlgo` computes `min E_{A,h}` with
`≤ n (1 + 2^17)` units of cost (`O(2^17) · poly`). `λ*` is passed as a parameter `ls`
(the article's `λ* = ρ^{1/2} + ρ^{-1/2} ≈ 2.01980`). -/
theorem cor_lambdastar {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) (he : ∀ i j, A i j = 0 ∨ A i j = 1)
    {ls : ℝ} (hAJ : AJHyp ls 17) (hpd : PDon A Finset.univ ls) (h : Fin n → ℚ) :
    (lpAlgo A O h).1 = minE A Finset.univ h ∧ (lpAlgo A O h).2 ≤ n * (1 + 2 ^ 17) :=
  thm_C hO hs hd he hAJ hpd h

/-- **`thm:lambdaprime`.** Assume [AJ24, Thm 8.1] in the form: for every `λ̃ < λ'` there is `N`
with `AJHyp λ̃ N` (`λ'` passed as `lp`, the article's `λ' ≈ 2.02124`). Then for every
`λ < λ'` there is `N(λ)` such that for every graph with `λ_min ≥ -λ` (i.e. `A + λI ⪰ 0`),
`lpAlgo` computes `min E_{A,h}` with `≤ n (1 + 2^{N(λ)})` units of cost. -/
theorem thm_lambdaprime {lp : ℝ} (hAJ : ∀ lt < lp, ∃ N, AJHyp lt N) {l : ℝ} (hl : l < lp) :
    ∃ N : ℕ, ∀ {n : ℕ} {A : Fin n → Fin n → ℤ} {O : Oracles n}, OracleSpec A O →
      (∀ i j, A i j = A j i) → (∀ i, A i i = 0) → (∀ i j, A i j = 0 ∨ A i j = 1) →
      (∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * ((A i j : ℝ) + if i = j then l else 0) * x j) →
      ∀ h : Fin n → ℚ,
        (lpAlgo A O h).1 = minE A Finset.univ h ∧ (lpAlgo A O h).2 ≤ n * (1 + 2 ^ N) := by
  obtain ⟨N, hN⟩ := hAJ ((l + lp) / 2) (by linarith)
  refine ⟨N, fun {n A O} hO hs hd he hpsd h => thm_C hO hs hd he hN ?_ h⟩
  intro x _ hx0
  have h1 := hpsd x
  have hS : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    have hi' : x i ≠ 0 := by simpa using hi
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have e : ∀ t : ℝ, ∑ i, ∑ j, x i * ((A i j : ℝ) + if i = j then t else 0) * x j =
      ∑ i, ∑ j, x i * (A i j : ℝ) * x j + t * ∑ i, x i ^ 2 := by
    intro t
    simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h1 ⊢
  nlinarith

end IsingMinusTwo.ThmC

#print axioms IsingMinusTwo.ThmC.thm_C
#print axioms IsingMinusTwo.ThmC.cor_lambdastar
#print axioms IsingMinusTwo.ThmC.thm_lambdaprime
