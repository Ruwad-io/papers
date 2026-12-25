-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/ExtendedCapProduct.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.`/`Papers.`/`TauCeti.` -> `CompleteInstances.Ext.<same>`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
module

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Cap-Set Products, Ternary Admissible Sets, and Edel's Conjecture

This module develops Edel's extended product construction for building large cap sets in
`Fin D → ZMod 3` from extendable cap-set triples and ternary admissible sets, together with
constant-weight admissible sets, recursive extendability, explicit constructions, and the open
Edel admissible-set conjecture:

1. **Direct Products and Powers of Cap Sets (`Finset.capProd`, `Finset.capPow`)**: The coordinate
   direct product of cap sets in `Fin n → ZMod 3` and `Fin m → ZMod 3` is a cap set in
   `Fin (n + m) → ZMod 3` of size `A.card * B.card`, and the `m`-fold Cartesian power of a cap
   set in `Fin n → ZMod 3` is a cap set in `Fin (m * n) → ZMod 3` of size `A.card ^ m`.
2. **Extendable Collections (`Finset.IsExtendableCapTriple`)**: A triple `(A₀, A₁, A₂)` of cap
   sets in `Fin d → ZMod 3` with no zero-sum triples in `A₀ × A₀ × (A₁ ∪ A₂)` or `A₀ × A₁ × A₂`
   (in particular `A₀` is disjoint from `A₁` and `A₂`).
3. **Admissible and Recursively Admissible Ternary Sets (`Finset.IsAdmissibleTernary`,
   `Finset.IsRecursivelyAdmissible`)**: Universe-polymorphic predicates on `Finset (ι → Fin 3)`
   governing the extended product `Finset.extendedCapProduct A₀ A₁ A₂ S` in
   `Fin (m * n) → ZMod 3` (`Finset.isCapSet_extendedCapProduct`), recursive extendability
   (`Finset.isExtendableCapTriple_extendedCapProduct`), and the constant-weight cardinality
   formula `Finset.card_extendedCapProduct_of_isConstWeightAdmissible`.
4. **Unconditional Constructions, Non-Vacuity, and Canonical Conjecture
   (`Finset.exists_constWeightRecAdmissible_pred`, `Additive.EdelAdmissibleSetConjecture`)**:
   Explicit constructions of constant-weight admissible sets `I(m, 0)`, `I(m, 1)`, `I(m, m)`, and
   recursively admissible `\tilde{I}(m, m - 1)` for `m ≥ 2`, positive and negative witnesses,
   and the canonical open conjecture `Additive.EdelAdmissibleSetConjecture`.

## Main declarations

* `Additive.capPairEquiv`, `Finset.capProd`, `Finset.capPow`, `Finset.IsCapSet.capProd`,
  `Finset.IsCapSet.capPow`: direct products and powers of cap sets.
* `Finset.IsExtendableCapTriple`, `Finset.isExtendableCapTriple_def`,
  `Finset.isExtendableCapTriple_iff`, `Finset.IsExtendableCapTriple.disjoint_zero_one`,
  `Finset.IsExtendableCapTriple.disjoint_zero_two`: extendable cap-set triples.
* `Ternary.IsGoodTriple`, `Finset.IsAdmissibleTernary`, `Finset.IsRecursivelyAdmissible`:
  admissible and recursively admissible ternary sets.
* `Additive.blockWordEquiv`, `Finset.extendedCapBlock`, `Finset.extendedCapProduct`,
  `Finset.isCapSet_extendedCapProduct`, `Finset.isExtendableCapTriple_extendedCapProduct`:
  Edel's extended product theorem and recursive extendability theorem.
* `Finset.ternaryWeight`, `Finset.IsConstWeightAdmissible`, `Finset.IsConstWeightRecAdmissible`,
  `Finset.card_extendedCapProduct_of_isConstWeightAdmissible`: constant-weight admissible sets
  and extended product cardinality formula.
* `Finset.exists_constWeightAdmissible_zero`, `Finset.exists_constWeightAdmissible_one`,
  `Finset.exists_constWeightAdmissible_self`, `Finset.exists_constWeightRecAdmissible_pred`:
  unconditional constructions of constant-weight admissible sets.
* `Additive.EdelAdmissibleSetConjecture`, `Additive.edelAdmissibleSetConjecture_def`,
  `Additive.edelAdmissibleSetConjecture_iff`: canonical open conjecture on constant-weight
  admissible sets.
* `Finset.isExtendableCapTriple_finTwo_witness`, `Finset.not_isExtendableCapTriple_finOne`,
  `Finset.not_isAdmissibleTernary_pairOnly`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open scoped BigOperators

namespace Additive

section Equivs

/-- Additive equivalence identifying `Fin n → ZMod 3` × `Fin m → ZMod 3` with
`Fin (n + m) → ZMod 3` via `finSumFinEquiv`. -/
def capPairEquiv (n m : ℕ) :
    ((Fin n → ZMod 3) × (Fin m → ZMod 3)) ≃+ (Fin (n + m) → ZMod 3) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun f := (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j)))
  left_inv p := by
    ext i <;> simp
  right_inv f := by
    ext i
    rcases hx : finSumFinEquiv.symm i with a | b
    · simp only [hx, Sum.elim_inl]
      rw [← hx, finSumFinEquiv.apply_symm_apply]
    · simp only [hx, Sum.elim_inr]
      rw [← hx, finSumFinEquiv.apply_symm_apply]
  map_add' p q := by
    ext i
    rcases hx : finSumFinEquiv.symm i with a | b <;> simp [hx]

theorem capPairEquiv_def (n m : ℕ) :
    capPairEquiv n m =
      { toFun := fun p i ↦ Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
        invFun := fun f ↦
          (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j)))
        left_inv := fun p ↦ by ext i <;> simp
        right_inv := fun f ↦ by
          ext i
          rcases hx : finSumFinEquiv.symm i with a | b
          · simp only [hx, Sum.elim_inl]
            rw [← hx, finSumFinEquiv.apply_symm_apply]
          · simp only [hx, Sum.elim_inr]
            rw [← hx, finSumFinEquiv.apply_symm_apply]
        map_add' := fun p q ↦ by
          ext i
          rcases hx : finSumFinEquiv.symm i with a | b <;> simp [hx] } :=
  rfl

@[simp]
theorem capPairEquiv_symm_apply_fst {n m : ℕ} (f : Fin (n + m) → ZMod 3) (i : Fin n) :
    ((capPairEquiv n m).symm f).1 i = f (finSumFinEquiv (Sum.inl i)) :=
  rfl

@[simp]
theorem capPairEquiv_symm_apply_snd {n m : ℕ} (f : Fin (n + m) → ZMod 3) (j : Fin m) :
    ((capPairEquiv n m).symm f).2 j = f (finSumFinEquiv (Sum.inr j)) :=
  rfl

@[simp]
theorem capPairEquiv_apply_inl {n m : ℕ} (a : Fin n → ZMod 3) (b : Fin m → ZMod 3) (i : Fin n) :
    capPairEquiv n m (a, b) (Fin.castAdd m i) = a i := by
  rw [← finSumFinEquiv_apply_left]
  simp [capPairEquiv]

@[simp]
theorem capPairEquiv_apply_inr {n m : ℕ} (a : Fin n → ZMod 3) (b : Fin m → ZMod 3) (j : Fin m) :
    capPairEquiv n m (a, b) (Fin.natAdd n j) = b j := by
  rw [← finSumFinEquiv_apply_right]
  simp [capPairEquiv]

/-- Additive equivalence identifying `Fin m → Fin n → ZMod 3` with `Fin (m * n) → ZMod 3` via
`finProdFinEquiv`. -/
def blockWordEquiv (m n : ℕ) :
    (Fin m → (Fin n → ZMod 3)) ≃+ (Fin (m * n) → ZMod 3) where
  toFun f p := f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  invFun g i j := g (finProdFinEquiv (i, j))
  left_inv f := by ext i j; simp
  right_inv g := by
    ext p
    exact congrArg g (finProdFinEquiv.apply_symm_apply p)
  map_add' _ _ := rfl

theorem blockWordEquiv_def (m n : ℕ) :
    blockWordEquiv m n =
      { toFun := fun f p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
        invFun := fun g i j ↦ g (finProdFinEquiv (i, j))
        left_inv := fun f ↦ by ext i j; simp
        right_inv := fun g ↦ by ext p; exact congrArg g (finProdFinEquiv.apply_symm_apply p)
        map_add' := fun _ _ ↦ rfl } :=
  rfl

@[simp]
theorem blockWordEquiv_symm_apply {m n : ℕ} (g : Fin (m * n) → ZMod 3) (i : Fin m) (j : Fin n) :
    (blockWordEquiv m n).symm g i j = g (finProdFinEquiv (i, j)) :=
  rfl

@[simp]
theorem blockWordEquiv_apply_finProdFinEquiv {m n : ℕ} (f : Fin m → Fin n → ZMod 3)
    (i : Fin m) (j : Fin n) :
    blockWordEquiv m n f (finProdFinEquiv (i, j)) = f i j := by
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
  rw [Equiv.symm_apply_apply]

end Equivs

end Additive

namespace Finset

section DirectProduct

/-- Direct product of two finite subsets `A ⊆ Fin n → ZMod 3` and `B ⊆ Fin m → ZMod 3` embedded in
`Fin (n + m) → ZMod 3` via `Additive.capPairEquiv`. -/
def capProd {n m : ℕ} (A : Finset (Fin n → ZMod 3)) (B : Finset (Fin m → ZMod 3)) :
    Finset (Fin (n + m) → ZMod 3) :=
  (A ×ˢ B).map (Additive.capPairEquiv n m).toEquiv.toEmbedding

theorem capProd_def {n m : ℕ} (A : Finset (Fin n → ZMod 3)) (B : Finset (Fin m → ZMod 3)) :
    capProd A B = (A ×ˢ B).map (Additive.capPairEquiv n m).toEquiv.toEmbedding :=
  rfl

@[simp, grind =]
theorem mem_capProd_iff {n m : ℕ} {A : Finset (Fin n → ZMod 3)} {B : Finset (Fin m → ZMod 3)}
    {x : Fin (n + m) → ZMod 3} :
    x ∈ capProd A B ↔
      ((Additive.capPairEquiv n m).symm x).1 ∈ A ∧
      ((Additive.capPairEquiv n m).symm x).2 ∈ B := by
  simp only [capProd, mem_map, mem_product, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    simpa using ⟨hp1, hp2⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨(Additive.capPairEquiv n m).symm x, ⟨hx1, hx2⟩,
      (Additive.capPairEquiv n m).apply_symm_apply x⟩

@[simp]
theorem card_capProd {n m : ℕ} (A : Finset (Fin n → ZMod 3)) (B : Finset (Fin m → ZMod 3)) :
    (capProd A B).card = A.card * B.card := by
  rw [capProd_def, card_map, card_product]

/-- The direct product of two cap sets in `Fin n → ZMod 3` and `Fin m → ZMod 3` is a cap set in
`Fin (n + m) → ZMod 3`. -/
theorem IsCapSet.capProd {n m : ℕ} {A : Finset (Fin n → ZMod 3)} {B : Finset (Fin m → ZMod 3)}
    (hA : A.IsCapSet) (hB : B.IsCapSet) : (capProd A B).IsCapSet := by
  intro x hx y hy z hz hxyz
  rw [mem_capProd_iff] at hx hy hz
  have hmap := congrArg (Additive.capPairEquiv n m).symm hxyz
  simp only [map_add, map_zero] at hmap
  have hfst : ((Additive.capPairEquiv n m).symm x).1 + ((Additive.capPairEquiv n m).symm y).1 +
      ((Additive.capPairEquiv n m).symm z).1 = 0 := congrArg Prod.fst hmap
  have hsnd : ((Additive.capPairEquiv n m).symm x).2 + ((Additive.capPairEquiv n m).symm y).2 +
      ((Additive.capPairEquiv n m).symm z).2 = 0 := congrArg Prod.snd hmap
  obtain ⟨h1xy, h1yz⟩ := hA _ hx.1 _ hy.1 _ hz.1 hfst
  obtain ⟨h2xy, h2yz⟩ := hB _ hx.2 _ hy.2 _ hz.2 hsnd
  constructor
  · exact (Additive.capPairEquiv n m).symm.injective (Prod.ext h1xy h2xy)
  · exact (Additive.capPairEquiv n m).symm.injective (Prod.ext h1yz h2yz)

/-- The `m`-fold Cartesian power of `A ⊆ Fin n → ZMod 3` embedded in `Fin (m * n) → ZMod 3` via
`Additive.blockWordEquiv`. -/
def capPow {n : ℕ} (A : Finset (Fin n → ZMod 3)) (m : ℕ) : Finset (Fin (m * n) → ZMod 3) :=
  (Fintype.piFinset fun _ : Fin m ↦ A).map (Additive.blockWordEquiv m n).toEquiv.toEmbedding

theorem capPow_def {n : ℕ} (A : Finset (Fin n → ZMod 3)) (m : ℕ) :
    capPow A m =
      (Fintype.piFinset fun _ : Fin m ↦ A).map
        (Additive.blockWordEquiv m n).toEquiv.toEmbedding :=
  rfl

@[simp, grind =]
theorem mem_capPow_iff {n m : ℕ} {A : Finset (Fin n → ZMod 3)} {x : Fin (m * n) → ZMod 3} :
    x ∈ capPow A m ↔ ∀ i : Fin m, (Additive.blockWordEquiv m n).symm x i ∈ A := by
  simp only [capPow, mem_map, Fintype.mem_piFinset, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    simpa using hf i
  · intro hx
    exact ⟨(Additive.blockWordEquiv m n).symm x, hx,
      (Additive.blockWordEquiv m n).apply_symm_apply x⟩

@[simp]
theorem card_capPow {n : ℕ} (A : Finset (Fin n → ZMod 3)) (m : ℕ) :
    (capPow A m).card = A.card ^ m := by
  rw [capPow_def, card_map, Fintype.card_piFinset]
  simp

/-- Every Cartesian power of a cap set in `Fin n → ZMod 3` is a cap set in
`Fin (m * n) → ZMod 3`. -/
theorem IsCapSet.capPow {n : ℕ} {A : Finset (Fin n → ZMod 3)} (hA : A.IsCapSet) (m : ℕ) :
    (capPow A m).IsCapSet := by
  intro x hx y hy z hz hxyz
  rw [mem_capPow_iff] at hx hy hz
  have hmap := congrArg (Additive.blockWordEquiv m n).symm hxyz
  simp only [map_add, map_zero] at hmap
  have hcoord : ∀ i : Fin m,
      (Additive.blockWordEquiv m n).symm x i = (Additive.blockWordEquiv m n).symm y i ∧
      (Additive.blockWordEquiv m n).symm y i = (Additive.blockWordEquiv m n).symm z i := fun i ↦
    hA _ (hx i) _ (hy i) _ (hz i) (congrFun hmap i)
  constructor
  · exact (Additive.blockWordEquiv m n).symm.injective (funext fun i ↦ (hcoord i).1)
  · exact (Additive.blockWordEquiv m n).symm.injective (funext fun i ↦ (hcoord i).2)

end DirectProduct

section Extendable

/-- A triple `(A₀, A₁, A₂)` of cap sets in `Fin d → ZMod 3` is *extendable* if there are no
zero-sum triples `(x, y, z)` with `x, y ∈ A₀, z ∈ A₁ ∪ A₂` or with `x ∈ A₀, y ∈ A₁, z ∈ A₂`. -/
def IsExtendableCapTriple {d : ℕ} (A₀ A₁ A₂ : Finset (Fin d → ZMod 3)) : Prop :=
  A₀.IsCapSet ∧ A₁.IsCapSet ∧ A₂.IsCapSet ∧
    (∀ x ∈ A₀, ∀ y ∈ A₀, ∀ z, z ∈ A₁ ∨ z ∈ A₂ → x + y + z ≠ 0) ∧
    (∀ x ∈ A₀, ∀ y ∈ A₁, ∀ z ∈ A₂, x + y + z ≠ 0)

theorem isExtendableCapTriple_def {d : ℕ} (A₀ A₁ A₂ : Finset (Fin d → ZMod 3)) :
    IsExtendableCapTriple A₀ A₁ A₂ =
      (A₀.IsCapSet ∧ A₁.IsCapSet ∧ A₂.IsCapSet ∧
        (∀ x ∈ A₀, ∀ y ∈ A₀, ∀ z, z ∈ A₁ ∨ z ∈ A₂ → x + y + z ≠ 0) ∧
        (∀ x ∈ A₀, ∀ y ∈ A₁, ∀ z ∈ A₂, x + y + z ≠ 0)) :=
  rfl

@[simp, grind =]
theorem isExtendableCapTriple_iff {d : ℕ} {A₀ A₁ A₂ : Finset (Fin d → ZMod 3)} :
    IsExtendableCapTriple A₀ A₁ A₂ ↔
      A₀.IsCapSet ∧ A₁.IsCapSet ∧ A₂.IsCapSet ∧
        (∀ x ∈ A₀, ∀ y ∈ A₀, ∀ z, z ∈ A₁ ∨ z ∈ A₂ → x + y + z ≠ 0) ∧
        (∀ x ∈ A₀, ∀ y ∈ A₁, ∀ z ∈ A₂, x + y + z ≠ 0) :=
  Iff.rfl

private lemma add_self_add_self_eq_zero {d : ℕ} (x : Fin d → ZMod 3) : x + x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc x i + x i + x i = (3 : ZMod 3) * x i := by ring
    _ = 0 := by rw [h3, zero_mul]

/-- In any extendable collection `(A₀, A₁, A₂)`, the set `A₀` is disjoint from `A₁`. -/
theorem IsExtendableCapTriple.disjoint_zero_one {d : ℕ} {A₀ A₁ A₂ : Finset (Fin d → ZMod 3)}
    (h : IsExtendableCapTriple A₀ A₁ A₂) : Disjoint A₀ A₁ := by
  rw [disjoint_left]
  intro x hx0 hx1
  exact h.2.2.2.1 x hx0 x hx0 x (Or.inl hx1) (add_self_add_self_eq_zero x)

/-- In any extendable collection `(A₀, A₁, A₂)`, the set `A₀` is disjoint from `A₂`. -/
theorem IsExtendableCapTriple.disjoint_zero_two {d : ℕ} {A₀ A₁ A₂ : Finset (Fin d → ZMod 3)}
    (h : IsExtendableCapTriple A₀ A₁ A₂) : Disjoint A₀ A₂ := by
  rw [disjoint_left]
  intro x hx0 hx2
  exact h.2.2.2.1 x hx0 x hx0 x (Or.inr hx2) (add_self_add_self_eq_zero x)

end Extendable

end Finset

namespace Ternary

/-- A triple `(a, b, c) : Fin 3 × Fin 3 × Fin 3` is *admissible* (i.e., forms the multiset
`{0, 1, 2}`, `{0, 0, 1}`, or `{0, 0, 2}`) if either exactly one entry is nonzero or all three
entries are pairwise distinct. -/
def IsGoodTriple (a b c : Fin 3) : Prop :=
  (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨
  (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨
  (a ≠ b ∧ b ≠ c ∧ a ≠ c)

theorem isGoodTriple_def (a b c : Fin 3) :
    IsGoodTriple a b c =
      ((a = 0 ∧ b = 0 ∧ c ≠ 0) ∨
       (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨
       (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨
       (a ≠ b ∧ b ≠ c ∧ a ≠ c)) :=
  rfl

@[simp, grind =]
theorem isGoodTriple_iff (a b c : Fin 3) :
    IsGoodTriple a b c ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨
      (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨
      (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨
      (a ≠ b ∧ b ≠ c ∧ a ≠ c) :=
  Iff.rfl

instance instDecidableIsGoodTriple (a b c : Fin 3) : Decidable (IsGoodTriple a b c) :=
  inferInstanceAs (Decidable ((a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨
    (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c)))

/-- Equivalence between `Ternary.IsGoodTriple a b c` and multiset membership in
`{{0, 1, 2}, {0, 0, 1}, {0, 0, 2}}`. -/
theorem isGoodTriple_iff_multiset (a b c : Fin 3) :
    IsGoodTriple a b c ↔
      ({a, b, c} : Multiset (Fin 3)) = {0, 1, 2} ∨
      ({a, b, c} : Multiset (Fin 3)) = {0, 0, 1} ∨
      ({a, b, c} : Multiset (Fin 3)) = {0, 0, 2} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Swapping `1` and `2` in `Fin 3`, fixing `0`. -/
def swapOneTwo (x : Fin 3) : Fin 3 :=
  match x with
  | 0 => 0
  | 1 => 2
  | 2 => 1

theorem swapOneTwo_def (x : Fin 3) :
    swapOneTwo x = match x with | 0 => 0 | 1 => 2 | 2 => 1 :=
  rfl

@[simp]
theorem swapOneTwo_zero : swapOneTwo 0 = 0 := rfl

@[simp]
theorem swapOneTwo_one : swapOneTwo 1 = 2 := rfl

@[simp]
theorem swapOneTwo_two : swapOneTwo 2 = 1 := rfl

@[simp]
theorem swapOneTwo_involutive (x : Fin 3) : swapOneTwo (swapOneTwo x) = x := by
  fin_cases x <;> rfl

theorem swapOneTwo_injective : Function.Injective swapOneTwo := by
  intro a b h
  fin_cases a <;> fin_cases b <;> cases h <;> rfl

@[simp]
theorem swapOneTwo_eq_zero_iff (x : Fin 3) : swapOneTwo x = 0 ↔ x = 0 := by
  fin_cases x <;> decide

theorem isGoodTriple_swapOneTwo_iff (a b c : Fin 3) :
    IsGoodTriple (swapOneTwo a) (swapOneTwo b) (swapOneTwo c) ↔ IsGoodTriple a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end Ternary

namespace Finset

section Admissible

/-- A finite subset `S ⊆ ι → Fin 3` is *admissible* if every distinct pair `s ≠ s'` in `S` has
coordinates `i, j` with `s i = 0 ≠ s' i` and `s j ≠ 0 = s' j`, and every distinct triple
`s, s', s'' ∈ S` has a coordinate `k` with `Ternary.IsGoodTriple (s k) (s' k) (s'' k)`. -/
def IsAdmissibleTernary {ι : Type*} (S : Finset (ι → Fin 3)) : Prop :=
  (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
    (∃ i : ι, s i = 0 ∧ s' i ≠ 0) ∧ (∃ j : ι, s j ≠ 0 ∧ s' j = 0)) ∧
  (∀ s ∈ S, ∀ s' ∈ S, ∀ s'' ∈ S, s ≠ s' → s' ≠ s'' → s ≠ s'' →
    ∃ k : ι, Ternary.IsGoodTriple (s k) (s' k) (s'' k))

theorem isAdmissibleTernary_def {ι : Type*} (S : Finset (ι → Fin 3)) :
    S.IsAdmissibleTernary =
      ((∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
          (∃ i : ι, s i = 0 ∧ s' i ≠ 0) ∧ (∃ j : ι, s j ≠ 0 ∧ s' j = 0)) ∧
        (∀ s ∈ S, ∀ s' ∈ S, ∀ s'' ∈ S, s ≠ s' → s' ≠ s'' → s ≠ s'' →
          ∃ k : ι, Ternary.IsGoodTriple (s k) (s' k) (s'' k))) :=
  rfl

@[simp, grind =]
theorem isAdmissibleTernary_iff {ι : Type*} {S : Finset (ι → Fin 3)} :
    S.IsAdmissibleTernary ↔
      (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
        (∃ i : ι, s i = 0 ∧ s' i ≠ 0) ∧ (∃ j : ι, s j ≠ 0 ∧ s' j = 0)) ∧
      (∀ s ∈ S, ∀ s' ∈ S, ∀ s'' ∈ S, s ≠ s' → s' ≠ s'' → s ≠ s'' →
        ∃ k : ι, Ternary.IsGoodTriple (s k) (s' k) (s'' k)) :=
  Iff.rfl

theorem IsAdmissibleTernary.subset {ι : Type*} {S T : Finset (ι → Fin 3)}
    (hT : T.IsAdmissibleTernary) (hST : S ⊆ T) : S.IsAdmissibleTernary :=
  ⟨fun s hs s' hs' hne ↦ hT.1 s (hST hs) s' (hST hs') hne,
   fun s hs s' hs' s'' hs'' h1 h2 h3 ↦ hT.2 s (hST hs) s' (hST hs') s'' (hST hs'') h1 h2 h3⟩

/-- Swapping `1` and `2` coordinatewise preserves `Finset.IsAdmissibleTernary`. -/
theorem IsAdmissibleTernary.swapOneTwo {ι : Type*} [DecidableEq (ι → Fin 3)]
    {S : Finset (ι → Fin 3)} (hS : S.IsAdmissibleTernary) :
    (S.image (fun s i ↦ Ternary.swapOneTwo (s i))).IsAdmissibleTernary := by
  constructor
  · intro s hs s' hs' hne
    rw [mem_image] at hs hs'
    rcases hs with ⟨u, hu, rfl⟩
    rcases hs' with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (by rw [h])
    obtain ⟨⟨i, hi0, hi1⟩, ⟨j, hj1, hj0⟩⟩ := hS.1 u hu v hv huv
    exact ⟨⟨i, by simp [hi0], by simp [hi1]⟩, ⟨j, by simp [hj1], by simp [hj0]⟩⟩
  · intro s hs s' hs' s'' hs'' h1 h2 h3
    rw [mem_image] at hs hs' hs''
    rcases hs with ⟨u, hu, rfl⟩
    rcases hs' with ⟨v, hv, rfl⟩
    rcases hs'' with ⟨w, hw, rfl⟩
    have huv : u ≠ v := fun h ↦ h1 (by rw [h])
    have hvw : v ≠ w := fun h ↦ h2 (by rw [h])
    have huw : u ≠ w := fun h ↦ h3 (by rw [h])
    obtain ⟨k, hk⟩ := hS.2 u hu v hv w hw huv hvw huw
    exact ⟨k, (Ternary.isGoodTriple_swapOneTwo_iff _ _ _).mpr hk⟩

/-- A finite subset `S ⊆ ι → Fin 3` is *recursively admissible* if it is admissible, has
`2 ≤ S.card`, and for all distinct `s, s' ∈ S` either there are coordinates `i, j` with
`{s i, s' i} = {0, 1}` and `{s j, s' j} = {0, 2}`, or there is a coordinate `k` with
`s k = 0 ∧ s' k = 0`. -/
def IsRecursivelyAdmissible {ι : Type*} (S : Finset (ι → Fin 3)) : Prop :=
  S.IsAdmissibleTernary ∧ 2 ≤ S.card ∧
    ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
      ((∃ i : ι, (s i = 0 ∧ s' i = 1) ∨ (s i = 1 ∧ s' i = 0)) ∧
       (∃ j : ι, (s j = 0 ∧ s' j = 2) ∨ (s j = 2 ∧ s' j = 0))) ∨
      (∃ k : ι, s k = 0 ∧ s' k = 0)

theorem isRecursivelyAdmissible_def {ι : Type*} (S : Finset (ι → Fin 3)) :
    S.IsRecursivelyAdmissible =
      (S.IsAdmissibleTernary ∧ 2 ≤ S.card ∧
        ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
          ((∃ i : ι, (s i = 0 ∧ s' i = 1) ∨ (s i = 1 ∧ s' i = 0)) ∧
           (∃ j : ι, (s j = 0 ∧ s' j = 2) ∨ (s j = 2 ∧ s' j = 0))) ∨
          (∃ k : ι, s k = 0 ∧ s' k = 0)) :=
  rfl

@[simp, grind =]
theorem isRecursivelyAdmissible_iff {ι : Type*} {S : Finset (ι → Fin 3)} :
    S.IsRecursivelyAdmissible ↔
      S.IsAdmissibleTernary ∧ 2 ≤ S.card ∧
        ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
          ((∃ i : ι, (s i = 0 ∧ s' i = 1) ∨ (s i = 1 ∧ s' i = 0)) ∧
           (∃ j : ι, (s j = 0 ∧ s' j = 2) ∨ (s j = 2 ∧ s' j = 0))) ∨
          (∃ k : ι, s k = 0 ∧ s' k = 0) :=
  Iff.rfl

end Admissible

section ExtendedProduct

/-- Single-pattern block product `s(A₀, A₁, A₂) ⊆ Fin (m * n) → ZMod 3` associated to
`s : Fin m → Fin 3`. -/
def extendedCapBlock {m n : ℕ} (A₀ A₁ A₂ : Finset (Fin n → ZMod 3)) (s : Fin m → Fin 3) :
    Finset (Fin (m * n) → ZMod 3) :=
  (Fintype.piFinset fun i : Fin m ↦
    match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).map
    (Additive.blockWordEquiv m n).toEquiv.toEmbedding

theorem extendedCapBlock_def {m n : ℕ} (A₀ A₁ A₂ : Finset (Fin n → ZMod 3)) (s : Fin m → Fin 3) :
    extendedCapBlock A₀ A₁ A₂ s =
      (Fintype.piFinset fun i : Fin m ↦
        match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).map
        (Additive.blockWordEquiv m n).toEquiv.toEmbedding :=
  rfl

@[simp, grind =]
theorem mem_extendedCapBlock_iff {m n : ℕ} {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)}
    {s : Fin m → Fin 3} {x : Fin (m * n) → ZMod 3} :
    x ∈ extendedCapBlock A₀ A₁ A₂ s ↔
      ∀ i : Fin m, (Additive.blockWordEquiv m n).symm x i ∈
        (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂) := by
  simp only [extendedCapBlock, mem_map, Fintype.mem_piFinset, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    change (Additive.blockWordEquiv m n).symm (Additive.blockWordEquiv m n f) i ∈ _
    rw [AddEquiv.symm_apply_apply]
    exact hf i
  · intro hx
    exact ⟨(Additive.blockWordEquiv m n).symm x, hx,
      (Additive.blockWordEquiv m n).apply_symm_apply x⟩

theorem card_extendedCapBlock {m n : ℕ} (A₀ A₁ A₂ : Finset (Fin n → ZMod 3))
    (s : Fin m → Fin 3) :
    (extendedCapBlock A₀ A₁ A₂ s).card =
      ∏ i : Fin m, (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card := by
  rw [extendedCapBlock_def, card_map, Fintype.card_piFinset]

private lemma match_fin3_isCapSet {d : ℕ} {A₀ A₁ A₂ : Finset (Fin d → ZMod 3)}
    (h0 : A₀.IsCapSet) (h1 : A₁.IsCapSet) (h2 : A₂.IsCapSet) (a : Fin 3) :
    (match a with | 0 => A₀ | 1 => A₁ | 2 => A₂).IsCapSet := by
  fin_cases a <;> assumption

private theorem isCapSet_extendedCapBlock {m n : ℕ} {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)}
    (h0 : A₀.IsCapSet) (h1 : A₁.IsCapSet) (h2 : A₂.IsCapSet) (s : Fin m → Fin 3) :
    (extendedCapBlock A₀ A₁ A₂ s).IsCapSet := by
  intro x hx y hy z hz hxyz
  rw [mem_extendedCapBlock_iff] at hx hy hz
  have hmap := congrArg (Additive.blockWordEquiv m n).symm hxyz
  simp only [map_add, map_zero] at hmap
  have hcoord : ∀ i : Fin m,
      (Additive.blockWordEquiv m n).symm x i = (Additive.blockWordEquiv m n).symm y i ∧
      (Additive.blockWordEquiv m n).symm y i = (Additive.blockWordEquiv m n).symm z i := by
    intro i
    exact match_fin3_isCapSet h0 h1 h2 (s i) _ (hx i) _ (hy i) _ (hz i) (congrFun hmap i)
  constructor
  · exact (Additive.blockWordEquiv m n).symm.injective (funext fun i ↦ (hcoord i).1)
  · exact (Additive.blockWordEquiv m n).symm.injective (funext fun i ↦ (hcoord i).2)

/-- Edel's extended product `S(A₀, A₁, A₂) ⊆ Fin (m * n) → ZMod 3`. -/
def extendedCapProduct {m n : ℕ} (A₀ A₁ A₂ : Finset (Fin n → ZMod 3))
    (S : Finset (Fin m → Fin 3)) : Finset (Fin (m * n) → ZMod 3) :=
  S.biUnion (extendedCapBlock A₀ A₁ A₂)

theorem extendedCapProduct_def {m n : ℕ} (A₀ A₁ A₂ : Finset (Fin n → ZMod 3))
    (S : Finset (Fin m → Fin 3)) :
    extendedCapProduct A₀ A₁ A₂ S = S.biUnion (extendedCapBlock A₀ A₁ A₂) :=
  rfl

@[simp, grind =]
theorem mem_extendedCapProduct_iff {m n : ℕ} {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)}
    {S : Finset (Fin m → Fin 3)} {x : Fin (m * n) → ZMod 3} :
    x ∈ extendedCapProduct A₀ A₁ A₂ S ↔ ∃ s ∈ S, x ∈ extendedCapBlock A₀ A₁ A₂ s := by
  simp [extendedCapProduct]

private lemma mem_nonzero_block {d : ℕ} {A₀ A₁ A₂ : Finset (Fin d → ZMod 3)}
    {a : Fin 3} (ha : a ≠ 0) {v : Fin d → ZMod 3}
    (hv : v ∈ match a with | 0 => A₀ | 1 => A₁ | 2 => A₂) :
    v ∈ A₁ ∨ v ∈ A₂ := by
  fin_cases a
  · exact absurd rfl ha
  · exact Or.inl hv
  · exact Or.inr hv

private lemma sum3_eq_zero_perm {α : Type*} [AddCommMonoid α] {a b c : α} (h : a + b + c = 0) :
    a + c + b = 0 ∧ b + a + c = 0 ∧ b + c + a = 0 ∧ c + a + b = 0 ∧ c + b + a = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc a + c + b = a + (c + b) := add_assoc _ _ _
      _ = a + (b + c) := by rw [add_comm c b]
      _ = a + b + c := (add_assoc _ _ _).symm
      _ = 0 := h
  · rw [add_comm b a]; exact h
  · calc b + c + a = a + (b + c) := add_comm _ _
      _ = a + b + c := (add_assoc _ _ _).symm
      _ = 0 := h
  · calc c + a + b = c + (a + b) := add_assoc _ _ _
      _ = a + b + c := add_comm _ _
      _ = 0 := h
  · calc c + b + a = a + (c + b) := add_comm _ _
      _ = a + (b + c) := by rw [add_comm c b]
      _ = a + b + c := (add_assoc _ _ _).symm
      _ = 0 := h

private lemma goodTriple_zero_sum_contra {d : ℕ} {A₀ A₁ A₂ : Finset (Fin d → ZMod 3)}
    (hA : IsExtendableCapTriple A₀ A₁ A₂) {a b c : Fin 3} (hgood : Ternary.IsGoodTriple a b c)
    {u : Fin d → ZMod 3} (hu : u ∈ match a with | 0 => A₀ | 1 => A₁ | 2 => A₂)
    {v : Fin d → ZMod 3} (hv : v ∈ match b with | 0 => A₀ | 1 => A₁ | 2 => A₂)
    {w : Fin d → ZMod 3} (hw : w ∈ match c with | 0 => A₀ | 1 => A₁ | 2 => A₂)
    (hsum : u + v + w = 0) : False := by
  have hp := sum3_eq_zero_perm hsum
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hgood
  · exact hA.2.2.2.1 u hu v hv w (Or.inl hw) hsum
  · exact hA.2.2.2.1 u hu v hv w (Or.inr hw) hsum
  · exact hA.2.2.2.1 u hu w hw v (Or.inl hv) hp.1
  · exact hA.2.2.2.2 u hu v hv w hw hsum
  · exact hA.2.2.2.1 u hu w hw v (Or.inr hv) hp.1
  · exact hA.2.2.2.2 u hu w hw v hv hp.1
  · exact hA.2.2.2.1 v hv w hw u (Or.inl hu) hp.2.2.1
  · exact hA.2.2.2.2 v hv u hu w hw hp.2.1
  · exact hA.2.2.2.2 w hw u hu v hv hp.2.2.2.1
  · exact hA.2.2.2.1 v hv w hw u (Or.inr hu) hp.2.2.1
  · exact hA.2.2.2.2 v hv w hw u hu hp.2.2.1
  · exact hA.2.2.2.2 w hw v hv u hu hp.2.2.2.2

/-- **Edel's Extended Product Theorem**: if `(A₀, A₁, A₂)` is an extendable collection of cap sets
in `Fin n → ZMod 3` and `S ⊆ Fin m → Fin 3` is admissible, then `extendedCapProduct A₀ A₁ A₂ S`
is a cap set in `Fin (m * n) → ZMod 3`. -/
theorem isCapSet_extendedCapProduct {m n : ℕ} {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)}
    {S : Finset (Fin m → Fin 3)} (hA : IsExtendableCapTriple A₀ A₁ A₂)
    (hS : S.IsAdmissibleTernary) :
    (extendedCapProduct A₀ A₁ A₂ S).IsCapSet := by
  intro x hx y hy z hz hxyz
  rw [mem_extendedCapProduct_iff] at hx hy hz
  rcases hx with ⟨s₁, hs₁, hx₁⟩
  rcases hy with ⟨s₂, hs₂, hy₂⟩
  rcases hz with ⟨s₃, hs₃, hz₃⟩
  have hmap := congrArg (Additive.blockWordEquiv m n).symm hxyz
  simp only [map_add, map_zero] at hmap
  rw [mem_extendedCapBlock_iff] at hx₁ hy₂ hz₃
  by_cases h12 : s₁ = s₂
  · subst h12
    by_cases h23 : s₁ = s₃
    · subst h23
      exact isCapSet_extendedCapBlock hA.1 hA.2.1 hA.2.2.1 s₁
        x (mem_extendedCapBlock_iff.mpr hx₁)
        y (mem_extendedCapBlock_iff.mpr hy₂)
        z (mem_extendedCapBlock_iff.mpr hz₃) hxyz
    · obtain ⟨⟨i, hi0, hi1⟩, _⟩ := hS.1 s₁ hs₁ s₃ hs₃ h23
      have hx' := hx₁ i; have hy' := hy₂ i; have hz' := hz₃ i
      rw [hi0] at hx' hy'
      exact absurd (congrFun hmap i)
        (hA.2.2.2.1 _ hx' _ hy' _ (mem_nonzero_block hi1 hz'))
  · by_cases h13 : s₁ = s₃
    · subst h13
      obtain ⟨⟨i, hi0, hi1⟩, _⟩ := hS.1 s₁ hs₁ s₂ hs₂ h12
      have hx' := hx₁ i; have hy' := hy₂ i; have hz' := hz₃ i
      rw [hi0] at hx' hz'
      have hp := sum3_eq_zero_perm (show (Additive.blockWordEquiv m n).symm x i +
        (Additive.blockWordEquiv m n).symm y i +
        (Additive.blockWordEquiv m n).symm z i = 0 from congrFun hmap i)
      exact absurd hp.1 (hA.2.2.2.1 _ hx' _ hz' _ (mem_nonzero_block hi1 hy'))
    · by_cases h23 : s₂ = s₃
      · subst h23
        obtain ⟨⟨i, hi0, hi1⟩, _⟩ := hS.1 s₂ hs₂ s₁ hs₁ (Ne.symm h12)
        have hx' := hx₁ i; have hy' := hy₂ i; have hz' := hz₃ i
        rw [hi0] at hy' hz'
        have hp := sum3_eq_zero_perm (show (Additive.blockWordEquiv m n).symm x i +
          (Additive.blockWordEquiv m n).symm y i +
          (Additive.blockWordEquiv m n).symm z i = 0 from congrFun hmap i)
        exact absurd hp.2.2.1 (hA.2.2.2.1 _ hy' _ hz' _ (mem_nonzero_block hi1 hx'))
      · obtain ⟨k, hk⟩ := hS.2 s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h23 h13
        exact absurd (congrFun hmap k)
          (fun hs ↦ goodTriple_zero_sum_contra hA hk (hx₁ k) (hy₂ k) (hz₃ k) hs)

private lemma exists_mem_ne_of_two_le_card {α : Type*} {S : Finset α} (hcard : 2 ≤ S.card)
    (s : α) : ∃ s' ∈ S, s' ≠ s := by
  by_contra h
  push Not at h
  have hsub : S ⊆ {s} := fun x hx ↦ mem_singleton.mpr (h x hx)
  have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- **Edel's Recursive Extendability Theorem**: if `(A₀, A₁, A₂)` is an extendable collection of
cap sets in `Fin n → ZMod 3` and `S ⊆ Fin m → Fin 3` is recursively admissible, then
`(extendedCapProduct A₀ A₁ A₂ S, A₁.capPow m, A₂.capPow m)` is an extendable collection of cap
sets in `Fin (m * n) → ZMod 3`. -/
theorem isExtendableCapTriple_extendedCapProduct {m n : ℕ}
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} {S : Finset (Fin m → Fin 3)}
    (hA : IsExtendableCapTriple A₀ A₁ A₂) (hS : S.IsRecursivelyAdmissible) :
    IsExtendableCapTriple (extendedCapProduct A₀ A₁ A₂ S) (A₁.capPow m) (A₂.capPow m) := by
  refine ⟨isCapSet_extendedCapProduct hA hS.1, hA.2.1.capPow m, hA.2.2.1.capPow m, ?_, ?_⟩
  · intro x hx y hy z hz hxyz
    rw [mem_extendedCapProduct_iff] at hx hy
    rcases hx with ⟨s₁, hs₁, hx₁⟩
    rcases hy with ⟨s₂, hs₂, hy₂⟩
    rw [mem_extendedCapBlock_iff] at hx₁ hy₂
    have hz_mem : ∀ i : Fin m, (Additive.blockWordEquiv m n).symm z i ∈ A₁ ∨
        (Additive.blockWordEquiv m n).symm z i ∈ A₂ := by
      rcases hz with hz1 | hz2
      · rw [mem_capPow_iff] at hz1; exact fun i ↦ Or.inl (hz1 i)
      · rw [mem_capPow_iff] at hz2; exact fun i ↦ Or.inr (hz2 i)
    have hmap := congrArg (Additive.blockWordEquiv m n).symm hxyz
    simp only [map_add, map_zero] at hmap
    by_cases h12 : s₁ = s₂
    · subst h12
      obtain ⟨s', hs', hne⟩ := exists_mem_ne_of_two_le_card hS.2.1 s₁
      obtain ⟨⟨i, hi0, _⟩, _⟩ := hS.1.1 s₁ hs₁ s' hs' hne.symm
      have hx' := hx₁ i; have hy' := hy₂ i
      rw [hi0] at hx' hy'
      exact hA.2.2.2.1 _ hx' _ hy' _ (hz_mem i) (congrFun hmap i)
    · rcases hS.2.2 s₁ hs₁ s₂ hs₂ h12 with ⟨⟨i, hi01⟩, ⟨j, hj02⟩⟩ | ⟨k, hk1, hk2⟩
      · rcases hz with hz1 | hz2
        · rw [mem_capPow_iff] at hz1
          have hp := sum3_eq_zero_perm (show (Additive.blockWordEquiv m n).symm x j +
            (Additive.blockWordEquiv m n).symm y j +
            (Additive.blockWordEquiv m n).symm z j = 0 from congrFun hmap j)
          rcases hj02 with ⟨hj0, hj2⟩ | ⟨hj2, hj0⟩
          · have hx' := hx₁ j; have hy' := hy₂ j
            rw [hj0] at hx'; rw [hj2] at hy'
            exact hA.2.2.2.2 _ hx' _ (hz1 j) _ hy' hp.1
          · have hx' := hx₁ j; have hy' := hy₂ j
            rw [hj2] at hx'; rw [hj0] at hy'
            exact hA.2.2.2.2 _ hy' _ (hz1 j) _ hx' hp.2.2.1
        · rw [mem_capPow_iff] at hz2
          have hp := sum3_eq_zero_perm (show (Additive.blockWordEquiv m n).symm x i +
            (Additive.blockWordEquiv m n).symm y i +
            (Additive.blockWordEquiv m n).symm z i = 0 from congrFun hmap i)
          rcases hi01 with ⟨hi0, hi1⟩ | ⟨hi1, hi0⟩
          · have hx' := hx₁ i; have hy' := hy₂ i
            rw [hi0] at hx'; rw [hi1] at hy'
            exact hA.2.2.2.2 _ hx' _ hy' _ (hz2 i) (congrFun hmap i)
          · have hx' := hx₁ i; have hy' := hy₂ i
            rw [hi1] at hx'; rw [hi0] at hy'
            exact hA.2.2.2.2 _ hy' _ hx' _ (hz2 i) hp.2.1
      · have hx' := hx₁ k; have hy' := hy₂ k
        rw [hk1] at hx'; rw [hk2] at hy'
        exact hA.2.2.2.1 _ hx' _ hy' _ (hz_mem k) (congrFun hmap k)
  · intro x hx y hy z hz hxyz
    rw [mem_extendedCapProduct_iff] at hx
    rcases hx with ⟨s, hs, hx⟩
    rw [mem_extendedCapBlock_iff] at hx
    rw [mem_capPow_iff] at hy hz
    obtain ⟨s', hs', hne⟩ := exists_mem_ne_of_two_le_card hS.2.1 s
    obtain ⟨⟨k, hk0, _⟩, _⟩ := hS.1.1 s hs s' hs' hne.symm
    have hx' := hx k; rw [hk0] at hx'
    have hmap := congrArg (Additive.blockWordEquiv m n).symm hxyz
    simp only [map_add, map_zero] at hmap
    exact hA.2.2.2.2 _ hx' _ (hy k) _ (hz k) (congrFun hmap k)

end ExtendedProduct

section ConstantWeight

/-- Weight (number of nonzero entries) of a ternary vector `s : ι → Fin 3`. -/
def ternaryWeight {ι : Type*} [Fintype ι] (s : ι → Fin 3) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ s i ≠ 0).card

theorem ternaryWeight_def {ι : Type*} [Fintype ι] (s : ι → Fin 3) :
    ternaryWeight s = (Finset.univ.filter fun i : ι ↦ s i ≠ 0).card :=
  rfl

theorem ternaryWeight_le_card {ι : Type*} [Fintype ι] (s : ι → Fin 3) :
    ternaryWeight s ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- A finite set `S ⊆ Fin m → Fin 3` is a constant-weight admissible set `I(m, w)` if it is
admissible, has cardinality `m.choose w`, and every vector in `S` has weight `w`. -/
def IsConstWeightAdmissible (m w : ℕ) (S : Finset (Fin m → Fin 3)) : Prop :=
  S.IsAdmissibleTernary ∧ S.card = m.choose w ∧ ∀ s ∈ S, ternaryWeight s = w

theorem isConstWeightAdmissible_def (m w : ℕ) (S : Finset (Fin m → Fin 3)) :
    IsConstWeightAdmissible m w S =
      (S.IsAdmissibleTernary ∧ S.card = m.choose w ∧ ∀ s ∈ S, ternaryWeight s = w) :=
  rfl

@[simp, grind =]
theorem isConstWeightAdmissible_iff {m w : ℕ} {S : Finset (Fin m → Fin 3)} :
    IsConstWeightAdmissible m w S ↔
      S.IsAdmissibleTernary ∧ S.card = m.choose w ∧ ∀ s ∈ S, ternaryWeight s = w :=
  Iff.rfl

/-- A finite set `S ⊆ Fin m → Fin 3` is a constant-weight recursively admissible set
`\tilde{I}(m, w)` if it is recursively admissible, has cardinality `m.choose w`, and every vector
in `S` has weight `w`. -/
def IsConstWeightRecAdmissible (m w : ℕ) (S : Finset (Fin m → Fin 3)) : Prop :=
  S.IsRecursivelyAdmissible ∧ S.card = m.choose w ∧ ∀ s ∈ S, ternaryWeight s = w

theorem isConstWeightRecAdmissible_def (m w : ℕ) (S : Finset (Fin m → Fin 3)) :
    IsConstWeightRecAdmissible m w S =
      (S.IsRecursivelyAdmissible ∧ S.card = m.choose w ∧ ∀ s ∈ S, ternaryWeight s = w) :=
  rfl

@[simp, grind =]
theorem isConstWeightRecAdmissible_iff {m w : ℕ} {S : Finset (Fin m → Fin 3)} :
    IsConstWeightRecAdmissible m w S ↔
      S.IsRecursivelyAdmissible ∧ S.card = m.choose w ∧ ∀ s ∈ S, ternaryWeight s = w :=
  Iff.rfl

/-- Every `IsConstWeightRecAdmissible` set is `IsConstWeightAdmissible`. -/
theorem IsConstWeightRecAdmissible.isConstWeightAdmissible {m w : ℕ}
    {S : Finset (Fin m → Fin 3)} (hS : IsConstWeightRecAdmissible m w S) :
    IsConstWeightAdmissible m w S :=
  ⟨hS.1.1, hS.2⟩

/-- In an admissible product `extendedCapProduct A₀ A₁ A₂ S` with `A₀` disjoint from `A₁` and
`A₂`, blocks corresponding to distinct `s ≠ s'` in `S` are pairwise disjoint. -/
theorem pairwiseDisjoint_extendedCapBlock {m n : ℕ} {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)}
    {S : Finset (Fin m → Fin 3)} (h01 : Disjoint A₀ A₁) (h02 : Disjoint A₀ A₂)
    (hS : S.IsAdmissibleTernary) :
    (S : Set (Fin m → Fin 3)).PairwiseDisjoint (extendedCapBlock A₀ A₁ A₂) := by
  intro s hs s' hs' hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxs hxs'
  rw [mem_extendedCapBlock_iff] at hxs hxs'
  obtain ⟨⟨i, hi0, hi_nz⟩, _⟩ := hS.1 s hs s' hs' hne
  have h1 := hxs i
  have h2 := hxs' i
  rw [hi0] at h1
  rcases mem_nonzero_block hi_nz h2 with h21 | h22
  · exact (Finset.disjoint_left.mp h01) h1 h21
  · exact (Finset.disjoint_left.mp h02) h1 h22

/-- Cardinality of `extendedCapProduct A₀ A₁ A₂ S` when `(A₀, A₁, A₂)` is extendable,
`A₁.card = A₂.card`, and `S` is a constant-weight admissible set `I(m, w)`. -/
theorem card_extendedCapProduct_of_isConstWeightAdmissible {m n w : ℕ}
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} {S : Finset (Fin m → Fin 3)}
    (hA : IsExtendableCapTriple A₀ A₁ A₂) (hcard12 : A₁.card = A₂.card)
    (hS : IsConstWeightAdmissible m w S) :
    (extendedCapProduct A₀ A₁ A₂ S).card =
      m.choose w * A₀.card ^ (m - w) * A₁.card ^ w := by
  rw [extendedCapProduct_def, card_biUnion
    (pairwiseDisjoint_extendedCapBlock hA.disjoint_zero_one hA.disjoint_zero_two hS.1)]
  have hblock : ∀ s ∈ S, (extendedCapBlock A₀ A₁ A₂ s).card = A₀.card ^ (m - w) * A₁.card ^ w := by
    intro s hs
    rw [card_extendedCapBlock]
    let nz : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ s i ≠ 0
    have hnz_card : nz.card = w := hS.2.2 s hs
    have hz_card : (Finset.univ \ nz).card = m - w := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ nz), Finset.card_univ, Fintype.card_fin,
        hnz_card]
    rw [← Finset.prod_sdiff (Finset.subset_univ nz), mul_comm]
    have hprod0 : ∏ i ∈ Finset.univ \ nz,
        (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card = A₀.card ^ (m - w) := by
      calc ∏ i ∈ Finset.univ \ nz, (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card
          = ∏ _i ∈ Finset.univ \ nz, A₀.card := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h0 : s i = 0 := by
              have hmem := (Finset.mem_sdiff.mp hi).2
              simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
              exact hmem
            simp [h0]
        _ = A₀.card ^ (m - w) := by rw [Finset.prod_const, hz_card]
    have hprod1 : ∏ i ∈ nz, (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card =
        A₁.card ^ w := by
      calc ∏ i ∈ nz, (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card
          = ∏ _i ∈ nz, A₁.card := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : s i ≠ 0 := (Finset.mem_filter.mp hi).2
            match hsi : s i with
            | 0 => exact absurd hsi hne
            | 1 => rfl
            | 2 => exact hcard12.symm
        _ = A₁.card ^ w := by rw [Finset.prod_const, hnz_card]
    rw [hprod0, hprod1, mul_comm]
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, hS.2.1, smul_eq_mul, mul_assoc]

end ConstantWeight

section Constructions

/-- Unconditional existence of `I(m, 0)` for every `m : ℕ`. -/
theorem exists_constWeightAdmissible_zero (m : ℕ) :
    ∃ S : Finset (Fin m → Fin 3), IsConstWeightAdmissible m 0 S := by
  refine ⟨{fun _ ↦ 0}, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs s' hs' hne
    rw [Finset.mem_singleton] at hs hs'
    exact absurd (hs.trans hs'.symm) hne
  · intro s hs s' hs' s'' hs'' hne
    rw [Finset.mem_singleton] at hs hs'
    exact absurd (hs.trans hs'.symm) hne
  · simp
  · intro s hs
    rw [Finset.mem_singleton.mp hs, ternaryWeight_def]
    simp

/-- Unconditional existence of `I(m, 1)` for every `m : ℕ`. -/
theorem exists_constWeightAdmissible_one (m : ℕ) :
    ∃ S : Finset (Fin m → Fin 3), IsConstWeightAdmissible m 1 S := by
  let e : Fin m → (Fin m → Fin 3) := fun k i ↦ if i = k then 1 else 0
  have he_inj : Function.Injective e := fun k₁ k₂ h ↦ by
    by_contra hne
    have h0 := congrFun h k₁
    simp [e, hne] at h0
  refine ⟨Finset.univ.image e, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs s' hs' hne
    rw [mem_image] at hs hs'
    rcases hs with ⟨k₁, _, rfl⟩
    rcases hs' with ⟨k₂, _, rfl⟩
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
    exact ⟨⟨k₂, by simp [e, Ne.symm hk], by simp [e]⟩,
      ⟨k₁, by simp [e], by simp [e, hk]⟩⟩
  · intro s hs s' hs' s'' hs'' h12 h23 h13
    rw [mem_image] at hs hs' hs''
    rcases hs with ⟨k₁, _, rfl⟩
    rcases hs' with ⟨k₂, _, rfl⟩
    rcases hs'' with ⟨k₃, _, rfl⟩
    have hk12 : k₁ ≠ k₂ := fun h ↦ h12 (by rw [h])
    have hk13 : k₁ ≠ k₃ := fun h ↦ h13 (by rw [h])
    refine ⟨k₁, Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))⟩
    · simp [e]
    · simp [e, hk12]
    · simp [e, hk13]
  · rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin,
      Nat.choose_one_right]
  · intro s hs
    rw [mem_image] at hs
    rcases hs with ⟨k, _, rfl⟩
    rw [ternaryWeight_def]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ e k i ≠ 0) = {k} := by
      ext i
      simp [e]
    rw [hfilt, Finset.card_singleton]

/-- Unconditional existence of `I(m, m)` for every `m : ℕ`. -/
theorem exists_constWeightAdmissible_self (m : ℕ) :
    ∃ S : Finset (Fin m → Fin 3), IsConstWeightAdmissible m m S := by
  refine ⟨{fun _ ↦ 1}, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs s' hs' hne
    rw [Finset.mem_singleton] at hs hs'
    exact absurd (hs.trans hs'.symm) hne
  · intro s hs s' hs' s'' hs'' hne
    rw [Finset.mem_singleton] at hs hs'
    exact absurd (hs.trans hs'.symm) hne
  · simp
  · intro s hs
    rw [Finset.mem_singleton.mp hs, ternaryWeight_def]
    simp

private lemma isGoodTriple_swap12 {a b c : Fin 3} (h : Ternary.IsGoodTriple a b c) :
    Ternary.IsGoodTriple b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Ternary.IsGoodTriple]

private lemma isGoodTriple_swap23 {a b c : Fin 3} (h : Ternary.IsGoodTriple a b c) :
    Ternary.IsGoodTriple a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Ternary.IsGoodTriple]

private def predVec (m : ℕ) (i j : Fin m) : Fin 3 :=
  if j < i then 1 else if j = i then 0 else 2

private lemma predVec_good_of_lt {m : ℕ} {a b c : Fin m} (hab : a < b) (hbc : b < c) :
    Ternary.IsGoodTriple (predVec m a b) (predVec m b b) (predVec m c b) := by
  have h1 : predVec m a b = 2 := by
    simp only [predVec, not_lt_of_gt hab, ↓reduceIte, hab.ne.symm]
  have h2 : predVec m b b = 0 := by
    simp only [predVec, lt_self_iff_false, ↓reduceIte]
  have h3 : predVec m c b = 1 := by
    simp only [predVec, hbc, ↓reduceIte]
  rw [h1, h2, h3]
  decide

/-- **Edel's `Ĩ(m, m - 1)` Construction**: for every `m ≥ 2`, there exists a recursively
admissible constant-weight set `\tilde{I}(m, m - 1)` of size `m` consisting of all vectors with
a unique `0` coordinate, `1` before the `0`, and `2` after the `0`. -/
theorem exists_constWeightRecAdmissible_pred {m : ℕ} (hm : 2 ≤ m) :
    ∃ S : Finset (Fin m → Fin 3), IsConstWeightRecAdmissible m (m - 1) S := by
  have hv_inj : Function.Injective (predVec m) := fun i₁ i₂ h ↦ by
    have h0 := congrFun h i₁
    simp only [predVec, lt_self_iff_false, ↓reduceIte] at h0
    by_cases hlt : i₁ < i₂
    · simp [hlt] at h0
    · by_cases heq : i₁ = i₂
      · exact heq
      · simp [hlt, heq] at h0
  refine ⟨Finset.univ.image (predVec m), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs s' hs' hne
    rw [mem_image] at hs hs'
    rcases hs with ⟨i₁, _, rfl⟩
    rcases hs' with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    refine ⟨⟨i₁, ?_, ?_⟩, ⟨i₂, ?_, ?_⟩⟩
    · simp [predVec]
    · by_cases h : i₁ < i₂ <;> simp [predVec, h, hi]
    · by_cases h : i₂ < i₁ <;> simp [predVec, h, hi.symm]
    · simp [predVec]
  · intro s hs s' hs' s'' hs'' h12 h23 h13
    rw [mem_image] at hs hs' hs''
    rcases hs with ⟨i₁, _, rfl⟩
    rcases hs' with ⟨i₂, _, rfl⟩
    rcases hs'' with ⟨i₃, _, rfl⟩
    have hne12 : i₁ ≠ i₂ := fun h ↦ h12 (by rw [h])
    have hne23 : i₂ ≠ i₃ := fun h ↦ h23 (by rw [h])
    have hne13 : i₁ ≠ i₃ := fun h ↦ h13 (by rw [h])
    rcases lt_or_gt_of_ne hne12 with h12lt | h21lt
    · rcases lt_or_gt_of_ne hne23 with h23lt | h32lt
      · exact ⟨i₂, predVec_good_of_lt h12lt h23lt⟩
      · rcases lt_or_gt_of_ne hne13 with h13lt | h31lt
        · exact ⟨i₃, isGoodTriple_swap23 (predVec_good_of_lt h13lt h32lt)⟩
        · exact ⟨i₁, isGoodTriple_swap23 (isGoodTriple_swap12 (predVec_good_of_lt h31lt h12lt))⟩
    · rcases lt_or_gt_of_ne hne13 with h13lt | h31lt
      · exact ⟨i₁, isGoodTriple_swap12 (predVec_good_of_lt h21lt h13lt)⟩
      · rcases lt_or_gt_of_ne hne23 with h23lt | h32lt
        · exact ⟨i₃, isGoodTriple_swap12 (isGoodTriple_swap23 (predVec_good_of_lt h23lt h31lt))⟩
        · exact ⟨i₂, isGoodTriple_swap12
            (isGoodTriple_swap23 (isGoodTriple_swap12 (predVec_good_of_lt h32lt h21lt)))⟩
  · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    exact hm
  · intro s hs s' hs' hne
    rw [mem_image] at hs hs'
    rcases hs with ⟨i₁, _, rfl⟩
    rcases hs' with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · refine Or.inl ⟨⟨i₁, Or.inl ⟨by simp [predVec], by simp [predVec, hlt]⟩⟩,
        ⟨i₂, Or.inr ⟨by simp [predVec, not_lt_of_gt hlt, hi.symm], by simp [predVec]⟩⟩⟩
    · refine Or.inl ⟨⟨i₂, Or.inr ⟨by simp [predVec, hlt], by simp [predVec]⟩⟩,
        ⟨i₁, Or.inl ⟨by simp [predVec], by simp [predVec, not_lt_of_gt hlt, hi]⟩⟩⟩
  · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    have hm1 : 1 ≤ m := by omega
    rw [Nat.choose_symm hm1, Nat.choose_one_right]
  · intro s hs
    rw [mem_image] at hs
    rcases hs with ⟨i, _, rfl⟩
    rw [ternaryWeight_def]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ predVec m i j ≠ 0) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      by_cases hij : j = i
      · subst hij; simp [predVec]
      · by_cases hlt : j < i <;> simp [predVec, hij, hlt]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

end Constructions

end Finset

namespace Additive

section OpenConjecture

/-- **Edel–Tyrrell Constant-Weight Admissible-Set Conjecture**: for all integers `m > w > 0`,
there exists a constant-weight admissible ternary set `I(m, w)` of cardinality `m.choose w`
in `Fin m → Fin 3`. -/
def EdelAdmissibleSetConjecture : Prop :=
  ∀ m w : ℕ, 0 < w → w < m → ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m w S

theorem edelAdmissibleSetConjecture_def :
    EdelAdmissibleSetConjecture =
      (∀ m w : ℕ, 0 < w → w < m →
        ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m w S) :=
  rfl

@[simp, grind =]
theorem edelAdmissibleSetConjecture_iff :
    EdelAdmissibleSetConjecture ↔
      ∀ m w : ℕ, 0 < w → w < m →
        ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m w S :=
  Iff.rfl

end OpenConjecture

end Additive

namespace Finset

section Witnesses

/-- Positive non-vacuity witness for `IsExtendableCapTriple`: in `Fin 2 → ZMod 3`, the triple
`A₀ = {![0, 0]}`, `A₁ = A₂ = {![0, 1], ![1, 0], ![1, 1]}` is extendable. -/
theorem isExtendableCapTriple_finTwo_witness :
    IsExtendableCapTriple
      ({![0, 0]} : Finset (Fin 2 → ZMod 3))
      ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3))
      ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) := by
  have hsq : ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)).IsCapSet :=
    isCapSet_finTwo_unitSquare.1.subset (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp)
  have h0 : (![0, 0] : Fin 2 → ZMod 3) = 0 := by ext i; fin_cases i <;> rfl
  refine ⟨isCapSet_singleton _, hsq, hsq, ?_, ?_⟩
  · intro x hx y hy z hz hxyz
    rw [mem_singleton.mp hx, mem_singleton.mp hy, h0, zero_add, zero_add] at hxyz
    rcases hz with hz | hz <;>
      · simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact absurd (congrFun hxyz 1) (by decide)
        · exact absurd (congrFun hxyz 0) (by decide)
        · exact absurd (congrFun hxyz 0) (by decide)
  · intro x hx y hy z hz hxyz
    rw [mem_singleton.mp hx, h0, zero_add] at hxyz
    simp only [mem_insert, mem_singleton] at hy hz
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · exact absurd (congrFun hxyz 1) (by decide)
    · exact absurd (congrFun hxyz 0) (by decide)
    · exact absurd (congrFun hxyz 0) (by decide)
    · exact absurd (congrFun hxyz 0) (by decide)
    · exact absurd (congrFun hxyz 0) (by decide)
    · exact absurd (congrFun hxyz 1) (by decide)
    · exact absurd (congrFun hxyz 0) (by decide)
    · exact absurd (congrFun hxyz 1) (by decide)
    · exact absurd (congrFun hxyz 0) (by decide)

/-- Negative sharpness witness: in `Fin 1 → ZMod 3`, the disjoint cap sets `{![0]}`, `{![1]}`,
`{![2]}` fail `IsExtendableCapTriple` because `![0] + ![1] + ![2] = 0`. -/
theorem not_isExtendableCapTriple_finOne :
    ¬ IsExtendableCapTriple
      ({![0]} : Finset (Fin 1 → ZMod 3))
      ({![1]} : Finset (Fin 1 → ZMod 3))
      ({![2]} : Finset (Fin 1 → ZMod 3)) := by
  intro h
  have hsum : (![0] : Fin 1 → ZMod 3) + ![1] + ![2] = 0 := by
    ext i; fin_cases i; decide
  exact h.2.2.2.2 ![0] (mem_singleton_self _) ![1] (mem_singleton_self _)
    ![2] (mem_singleton_self _) hsum

/-- Negative sharpness witness: the 3-element set `{![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}` satisfies
the pairwise support condition of admissibility yet fails `IsAdmissibleTernary` because no
coordinate forms `{0, 1, 2}`, `{0, 0, 1}`, or `{0, 0, 2}`. -/
theorem not_isAdmissibleTernary_pairOnly :
    ¬ ({![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} : Finset (Fin 3 → Fin 3)).IsAdmissibleTernary := by
  intro h
  have h12 : (![0, 1, 1] : Fin 3 → Fin 3) ≠ ![1, 0, 1] := fun eq ↦
    absurd (congrFun eq 0) (by decide)
  have h23 : (![1, 0, 1] : Fin 3 → Fin 3) ≠ ![1, 1, 0] := fun eq ↦
    absurd (congrFun eq 1) (by decide)
  have h13 : (![0, 1, 1] : Fin 3 → Fin 3) ≠ ![1, 1, 0] := fun eq ↦
    absurd (congrFun eq 0) (by decide)
  obtain ⟨k, hk⟩ := h.2 ![0, 1, 1] (by simp) ![1, 0, 1] (by simp) ![1, 1, 0] (by simp)
    h12 h23 h13
  fin_cases k <;> simp at hk

end Witnesses

end Finset
