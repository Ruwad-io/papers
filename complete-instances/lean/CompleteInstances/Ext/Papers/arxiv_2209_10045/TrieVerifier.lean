-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/TrieVerifier.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.`/`Papers.`/`TauCeti.` -> `CompleteInstances.Ext.<same>`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Tyrrell, "New Lower Bounds for Cap
   Sets", arXiv:2209.10045, https://arxiv.org/abs/2209.10045, DOI:
   https://doi.org/10.19086/da.91076. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.ExtendedCapProduct
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Ternary-Trie Kernel Verifier for Admissible and Meta-Extendable Sets

This module implements a branch-pruning ternary trie `TTrie` and reflexive kernel checkers
(`TTrie.c1`, `TTrie.c2`, `TTrie.c3`, `TTrie.uniqueSupports`, `TTrie.hasConstWeight`) together with
inductive soundness theorems proving `Finset.IsAdmissibleTernary`, `Finset.IsConstWeightAdmissible`,
and `IsMetaExtendable` from kernel `rfl` reductions.

## Main declarations

* `Papers.arxiv_2209_10045.TTrie`: depth-indexed ternary trie over `{0, 1, 2}^d`.
* `Papers.arxiv_2209_10045.TTrie.toFinset`: finite subset of `Fin d → Fin 3` represented by a
  trie.
* `Papers.arxiv_2209_10045.TTrie.isConstWeightAdmissible_of_checks`: soundness of
  `isClean`, `hasConstWeight`, `uniqueSupports`, `size`, and `c1` for `IsConstWeightAdmissible`.
* `Papers.arxiv_2209_10045.TTrie.isMetaExtendable_of_checks`: soundness of `c2`, `c3`, and
  constant weights for `IsMetaExtendable`.
* `Papers.arxiv_2209_10045.TTrie.swap`: coordinatewise `1 ↔ 2` swap on tries preserving
  `toFinset` under `Ternary.swapOneTwo`.

## Source correspondence

Supports computational verification of Lemma `computer caps` (`I(11,7)`, `I(11,6)`, `I(10,6)`) and
Lemma `metacoll` (`S₀ ⊆ I(11,3)`) in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10045

/-- Ternary trie representing a finite subset of `Fin d → Fin 3`. -/
inductive TTrie : Type
  | e : TTrie
  | l : TTrie
  | n : TTrie → TTrie → TTrie → TTrie
  deriving DecidableEq

namespace TTrie

/-- Boolean membership of `v : Fin d → Fin 3` in a `TTrie`. -/
def mem : {d : ℕ} → (Fin d → Fin 3) → TTrie → Bool
  | 0, _, .l => true
  | 0, _, _ => false
  | _ + 1, v, .n c0 c1 c2 =>
    match v 0 with
    | 0 => c0.mem (v ∘ Fin.succ)
    | 1 => c1.mem (v ∘ Fin.succ)
    | 2 => c2.mem (v ∘ Fin.succ)
  | _ + 1, _, _ => false

/-- Finite set `Finset (Fin d → Fin 3)` decoded from a `TTrie`. -/
def toFinset (d : ℕ) (t : TTrie) : Finset (Fin d → Fin 3) :=
  Finset.univ.filter fun v ↦ t.mem v = true

@[simp]
theorem mem_toFinset_iff {d : ℕ} {t : TTrie} {v : Fin d → Fin 3} :
    v ∈ t.toFinset d ↔ t.mem v = true := by
  simp [toFinset]

/-- Well-formedness check ensuring `.l` appears only at depth `0` and `.n` only at nonzero
depths (`.e` is allowed at any depth). -/
def isClean : ℕ → TTrie → Bool
  | _, .e => true
  | 0, .l => true
  | d + 1, .n c0 c1 c2 => c0.isClean d && c1.isClean d && c2.isClean d
  | _, _ => false

/-- Number of `.l` leaves at depth `d`. -/
def size : ℕ → TTrie → ℕ
  | _, .e => 0
  | 0, .l => 1
  | d + 1, .n c0 c1 c2 => c0.size d + c1.size d + c2.size d
  | _, _ => 0

/-- Checks that every vector in `t` at depth `d` has exact ternary weight `w`. -/
def hasConstWeight : ℕ → ℕ → TTrie → Bool
  | _, _, .e => true
  | 0, 0, .l => true
  | d + 1, w, .n c0 c1 c2 =>
    c0.hasConstWeight d w &&
      match w with
      | 0 => c1 == .e && c2 == .e
      | w' + 1 => c1.hasConstWeight d w' && c2.hasConstWeight d w'
  | _, _, _ => false

/-- Checks that no two vectors in `a` and `b` share the same support (zero/nonzero pattern). -/
def suppDisjoint : TTrie → TTrie → Bool
  | .e, _ => true
  | _, .e => true
  | .l, .l => false
  | .n a0 a1 a2, .n b0 b1 b2 =>
    suppDisjoint a0 b0 && suppDisjoint a1 b1 && suppDisjoint a1 b2 &&
      suppDisjoint a2 b1 && suppDisjoint a2 b2
  | _, _ => false

/-- Checks that all vectors in a trie have pairwise distinct supports. -/
def uniqueSupports : TTrie → Bool
  | .e => true
  | .l => true
  | .n c0 c1 c2 =>
    c0.uniqueSupports && c1.uniqueSupports && c2.uniqueSupports && suppDisjoint c1 c2

/-- Coordinatewise `1 ↔ 2` swap on a `TTrie`. -/
def swap : TTrie → TTrie
  | .e => .e
  | .l => .l
  | .n c0 c1 c2 => .n c0.swap c2.swap c1.swap

/-- Checks that every triple `(x, y, z) ∈ t1 × t2 × t3` (without distinctness) has a good
coordinate `Ternary.IsGoodTriple (x k) (y k) (z k)`. -/
def c3 : TTrie → TTrie → TTrie → Bool
  | .e, _, _ => true
  | _, .e, _ => true
  | _, _, .e => true
  | .n a0 a1 a2, .n b0 b1 b2, .n d0 d1 d2 =>
    c3 a0 b0 d0 && c3 a1 b1 d1 && c3 a2 b2 d2 &&
      c3 a0 b1 d1 && c3 a0 b2 d2 && c3 a1 b0 d1 &&
      c3 a2 b0 d2 && c3 a1 b1 d0 && c3 a2 b2 d0 &&
      c3 a1 b1 d2 && c3 a1 b2 d1 && c3 a2 b1 d1 &&
      c3 a2 b2 d1 && c3 a2 b1 d2 && c3 a1 b2 d2
  | _, _, _ => false

/-- Checks that every `(x, y, z)` with distinct `x ≠ y` in `t12` and `z ∈ t3` has a good
coordinate. -/
def c2 : TTrie → TTrie → Bool
  | .e, _ => true
  | _, .e => true
  | .l, .l => true
  | .n a0 a1 a2, .n b0 b1 b2 =>
    c2 a0 b0 && c2 a1 b1 && c2 a2 b2 &&
      c2 a1 b0 && c2 a2 b0 && c2 a1 b2 && c2 a2 b1 &&
      c3 a0 a1 b1 && c3 a0 a2 b2 &&
      c3 a1 a0 b1 && c3 a2 a0 b2 &&
      c3 a1 a2 b1 && c3 a1 a2 b2 &&
      c3 a2 a1 b1 && c3 a2 a1 b2
  | _, _ => false

/-- Checks that every pairwise distinct triple `(x, y, z)` in `t` has a good coordinate. -/
def c1 : TTrie → Bool
  | .e => true
  | .l => true
  | .n c0 c1_ c2_ =>
    c1 c0 && c1 c1_ && c1 c2_ &&
      c2 c1_ c0 && c2 c2_ c0 && c2 c1_ c2_ && c2 c2_ c1_

@[simp]
theorem toFinset_e (d : ℕ) : TTrie.e.toFinset d = ∅ := by
  ext v
  cases d <;> simp [toFinset, mem]

private lemma mem_n_iff {d : ℕ} {c0 c1 c2 : TTrie} {v : Fin (d + 1) → Fin 3} :
    (TTrie.n c0 c1 c2).mem v = true ↔
      (v 0 = 0 ∧ c0.mem (v ∘ Fin.succ) = true) ∨
      (v 0 = 1 ∧ c1.mem (v ∘ Fin.succ) = true) ∨
      (v 0 = 2 ∧ c2.mem (v ∘ Fin.succ) = true) := by
  simp only [mem]
  match v 0 with
  | 0 => simp
  | 1 => simp
  | 2 => simp

private def branchEquiv (d : ℕ) : (Fin (d + 1) → Fin 3) ≃ Fin 3 × (Fin d → Fin 3) where
  toFun v := (v 0, v ∘ Fin.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ by simp) i
  right_inv p := by
    ext
    · simp
    · simp

theorem size_eq_card {d : ℕ} {t : TTrie} (h : t.isClean d = true) :
    (t.toFinset d).card = t.size d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | e => simp [size]
    | l =>
      have hu : TTrie.l.toFinset 0 = Finset.univ := by
        ext v; simp [toFinset, mem]
      rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
      rfl
    | n _ _ _ => simp [isClean] at h
  | succ d ih =>
    cases t with
    | e => simp [size]
    | l => simp [isClean] at h
    | n c0 c1 c2 =>
      simp only [isClean, Bool.and_eq_true] at h
      rcases h with ⟨⟨h0, h1⟩, h2⟩
      let f : (Fin (d + 1) → Fin 3) ≃ Fin 3 × (Fin d → Fin 3) := branchEquiv d
      have hcard : (toFinset (d + 1) (.n c0 c1 c2)).card =
          ((toFinset (d + 1) (.n c0 c1 c2)).image f).card :=
        (Finset.card_image_of_injective _ f.injective).symm
      rw [hcard]
      have himg : (toFinset (d + 1) (.n c0 c1 c2)).image f =
          ({0} ×ˢ c0.toFinset d) ∪ ({1} ×ˢ c1.toFinset d) ∪ ({2} ×ˢ c2.toFinset d) := by
        ext ⟨a, w⟩
        simp only [Finset.mem_image, mem_toFinset_iff, Finset.mem_union, Finset.mem_product,
          Finset.mem_singleton]
        constructor
        · rintro ⟨v, hv, hfv⟩
          have hfa : a = v 0 := (Prod.ext_iff.mp hfv).1.symm
          have hfw : w = v ∘ Fin.succ := (Prod.ext_iff.mp hfv).2.symm
          subst hfa hfw
          rw [mem_n_iff] at hv
          rcases hv with ⟨h0', m0⟩ | ⟨h1', m1⟩ | ⟨h2', m2⟩
          · exact Or.inl (Or.inl ⟨h0', m0⟩)
          · exact Or.inl (Or.inr ⟨h1', m1⟩)
          · exact Or.inr ⟨h2', m2⟩
        · intro hx
          refine ⟨f.symm (a, w), ?_, f.apply_symm_apply (a, w)⟩
          have hf0 : f.symm (a, w) 0 = a := by simp [f, branchEquiv]
          have hfs : f.symm (a, w) ∘ Fin.succ = w := by ext i; simp [f, branchEquiv]
          rw [mem_n_iff, hf0, hfs]
          rcases hx with (⟨rfl, m0⟩ | ⟨rfl, m1⟩) | ⟨rfl, m2⟩
          · exact Or.inl ⟨rfl, m0⟩
          · exact Or.inr (Or.inl ⟨rfl, m1⟩)
          · exact Or.inr (Or.inr ⟨rfl, m2⟩)
      rw [himg, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · simp [size, ih h0, ih h1, ih h2]
      · rw [Finset.disjoint_left]
        rintro ⟨a, w⟩ hL hR
        simp only [Finset.mem_product, Finset.mem_singleton] at hL hR
        have : (0 : Fin 3) = 1 := hL.1.symm.trans hR.1
        contradiction
      · rw [Finset.disjoint_left]
        rintro ⟨a, w⟩ hL hR
        simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hL hR
        rcases hL with hL0 | hL1
        · exact absurd (hL0.1.symm.trans hR.1) (by decide)
        · exact absurd (hL1.1.symm.trans hR.1) (by decide)

private lemma ternaryWeight_cons {d : ℕ} (v : Fin (d + 1) → Fin 3) :
    Finset.ternaryWeight v =
      (if v 0 = 0 then 0 else 1) + Finset.ternaryWeight (v ∘ Fin.succ) := by
  simp only [Finset.ternaryWeight_def]
  have heq : (Finset.univ.filter fun i : Fin (d + 1) ↦ v i ≠ 0) =
      (if v 0 = 0 then ∅ else {0}) ∪
        ((Finset.univ.filter fun j : Fin d ↦ (v ∘ Fin.succ) j ≠ 0).map
          (Fin.succEmb d)) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · by_cases h0 : v 0 = 0 <;> simp [h0]
    · intro j
      by_cases h0 : v 0 = 0 <;> simp [h0, Fin.succ_ne_zero]
  rw [heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_map]
    by_cases h0 : v 0 = 0 <;> simp [h0]
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
    rcases hi2 with ⟨j, _, hj⟩
    change Fin.succ j = i at hj
    subst hj
    by_cases h0 : v 0 = 0
    · simp [h0] at hi1
    · simp [h0, Fin.succ_ne_zero] at hi1

theorem hasConstWeight_sound {d w : ℕ} {t : TTrie} (h : t.hasConstWeight d w = true) :
    ∀ v ∈ t.toFinset d, Finset.ternaryWeight v = w := by
  induction d generalizing w t with
  | zero =>
    intro v hv
    cases t with
    | e => simp at hv
    | l =>
      cases w with
      | zero =>
        simp only [Finset.ternaryWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact i.elim0
      | succ _ => simp [hasConstWeight] at h
    | n _ _ _ => simp [hasConstWeight] at h
  | succ d ih =>
    intro v hv
    cases t with
    | e => simp at hv
    | l => simp [hasConstWeight] at h
    | n c0 c1 c2 =>
      rw [mem_toFinset_iff, mem_n_iff] at hv
      rw [ternaryWeight_cons]
      cases w with
      | zero =>
        simp only [hasConstWeight, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨h0, rfl, rfl⟩
        rcases hv with ⟨hv0, m0⟩ | ⟨hv1, m1⟩ | ⟨hv2, m2⟩
        · rw [hv0]; simp [ih h0 (v ∘ Fin.succ) (mem_toFinset_iff.mpr m0)]
        · cases d <;> simp [mem] at m1
        · cases d <;> simp [mem] at m2
      | succ w' =>
        simp only [hasConstWeight, Bool.and_eq_true] at h
        rcases h with ⟨h0, h1, h2⟩
        rcases hv with ⟨hv0, m0⟩ | ⟨hv1, m1⟩ | ⟨hv2, m2⟩
        · rw [hv0]; simp [ih h0 (v ∘ Fin.succ) (mem_toFinset_iff.mpr m0)]
        · rw [hv1, ite_eq_right_iff.mpr (fun he ↦ absurd he (by decide)),
            ih h1 (v ∘ Fin.succ) (mem_toFinset_iff.mpr m1), add_comm]
        · rw [hv2, ite_eq_right_iff.mpr (fun he ↦ absurd he (by decide)),
            ih h2 (v ∘ Fin.succ) (mem_toFinset_iff.mpr m2), add_comm]

private lemma suppDisjoint_sound {d : ℕ} {a b : TTrie} (h : suppDisjoint a b = true)
    {x y : Fin d → Fin 3} (hx : x ∈ a.toFinset d) (hy : y ∈ b.toFinset d) :
    ∃ k : Fin d, (x k = 0 ∧ y k ≠ 0) ∨ (x k ≠ 0 ∧ y k = 0) := by
  induction d generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp_all [suppDisjoint, toFinset, mem]
  | succ d ih =>
    cases a with
    | e => simp at hx
    | l => simp [toFinset, mem] at hx
    | n a0 a1 a2 =>
      cases b with
      | e => simp at hy
      | l => simp [toFinset, mem] at hy
      | n b0 b1 b2 =>
        simp only [suppDisjoint, Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨⟨h00, h11⟩, h12⟩, h21⟩, h22⟩
        rw [mem_toFinset_iff, mem_n_iff] at hx hy
        rcases hx with ⟨hx0, mx0⟩ | ⟨hx1, mx1⟩ | ⟨hx2, mx2⟩ <;>
          rcases hy with ⟨hy0, my0⟩ | ⟨hy1, my1⟩ | ⟨hy2, my2⟩
        · obtain ⟨k, hk⟩ := ih h00 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my0)
          exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, Or.inl ⟨hx0, by simp [hy1]⟩⟩
        · exact ⟨0, Or.inl ⟨hx0, by simp [hy2]⟩⟩
        · exact ⟨0, Or.inr ⟨by simp [hx1], hy0⟩⟩
        · obtain ⟨k, hk⟩ := ih h11 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
          exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := ih h12 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my2)
          exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, Or.inr ⟨by simp [hx2], hy0⟩⟩
        · obtain ⟨k, hk⟩ := ih h21 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my1)
          exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := ih h22 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
          exact ⟨Fin.succ k, hk⟩

theorem uniqueSupports_sound {d : ℕ} {t : TTrie} (h : t.uniqueSupports = true)
    {x y : Fin d → Fin 3} (hx : x ∈ t.toFinset d) (hy : y ∈ t.toFinset d) (hne : x ≠ y) :
    ∃ k : Fin d, (x k = 0 ∧ y k ≠ 0) ∨ (x k ≠ 0 ∧ y k = 0) := by
  induction d generalizing t with
  | zero =>
    exact absurd (funext fun i ↦ i.elim0) hne
  | succ d ih =>
    cases t with
    | e => simp at hx
    | l => simp [toFinset, mem] at hx
    | n c0 c1 c2 =>
      simp only [uniqueSupports, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hu0, hu1⟩, hu2⟩, h12⟩
      rw [mem_toFinset_iff, mem_n_iff] at hx hy
      have hs : x 0 = y 0 → x ∘ Fin.succ ≠ y ∘ Fin.succ := fun h0 hsuc ↦
        hne (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hsuc j) i)
      rcases hx with ⟨hx0, mx0⟩ | ⟨hx1, mx1⟩ | ⟨hx2, mx2⟩ <;>
        rcases hy with ⟨hy0, my0⟩ | ⟨hy1, my1⟩ | ⟨hy2, my2⟩
      · obtain ⟨k, hk⟩ := ih hu0 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my0)
          (hs (hx0.trans hy0.symm))
        exact ⟨Fin.succ k, hk⟩
      · exact ⟨0, Or.inl ⟨hx0, by simp [hy1]⟩⟩
      · exact ⟨0, Or.inl ⟨hx0, by simp [hy2]⟩⟩
      · exact ⟨0, Or.inr ⟨by simp [hx1], hy0⟩⟩
      · obtain ⟨k, hk⟩ := ih hu1 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
          (hs (hx1.trans hy1.symm))
        exact ⟨Fin.succ k, hk⟩
      · obtain ⟨k, hk⟩ := suppDisjoint_sound h12 (mem_toFinset_iff.mpr mx1)
          (mem_toFinset_iff.mpr my2)
        exact ⟨Fin.succ k, hk⟩
      · exact ⟨0, Or.inr ⟨by simp [hx2], hy0⟩⟩
      · obtain ⟨k, hk⟩ := suppDisjoint_sound h12 (mem_toFinset_iff.mpr my1)
          (mem_toFinset_iff.mpr mx2)
        rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
        · exact ⟨Fin.succ k, Or.inr ⟨hk2, hk1⟩⟩
        · exact ⟨Fin.succ k, Or.inl ⟨hk2, hk1⟩⟩
      · obtain ⟨k, hk⟩ := ih hu2 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
          (hs (hx2.trans hy2.symm))
        exact ⟨Fin.succ k, hk⟩

private lemma pair_support_of_constWeight {d w : ℕ} {x y : Fin d → Fin 3}
    (hxw : Finset.ternaryWeight x = w) (hyw : Finset.ternaryWeight y = w)
    (hdiff : ∃ k : Fin d, (x k = 0 ∧ y k ≠ 0) ∨ (x k ≠ 0 ∧ y k = 0)) :
    (∃ i : Fin d, x i = 0 ∧ y i ≠ 0) ∧ (∃ j : Fin d, x j ≠ 0 ∧ y j = 0) := by
  let sx := Finset.univ.filter fun i : Fin d ↦ x i ≠ 0
  let sy := Finset.univ.filter fun i : Fin d ↦ y i ≠ 0
  have hcx : sx.card = w := hxw
  have hcy : sy.card = w := hyw
  have hne : sx ≠ sy := by
    intro eq
    rcases hdiff with ⟨k, ⟨hk0, hk1⟩ | ⟨hk1, hk0⟩⟩
    · have hk_y : k ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
      rw [← eq] at hk_y
      exact (Finset.mem_filter.mp hk_y).2 hk0
    · have hk_x : k ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
      rw [eq] at hk_x
      exact (Finset.mem_filter.mp hk_x).2 hk0
  have hex1 : ∃ i, i ∈ sy \ sx := by
    by_contra h
    push Not at h
    have hsub : sy ⊆ sx := fun i hi ↦ by
      by_contra hi'
      exact h i (Finset.mem_sdiff.mpr ⟨hi, hi'⟩)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hex2 : ∃ j, j ∈ sx \ sy := by
    by_contra h
    push Not at h
    have hsub : sx ⊆ sy := fun j hj ↦ by
      by_contra hj'
      exact h j (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  rcases hex1 with ⟨i, hi⟩
  rcases hex2 with ⟨j, hj⟩
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi hj
  exact ⟨⟨i, by simpa using hi.2, hi.1.2⟩, ⟨j, hj.1.2, by simpa using hj.2⟩⟩

theorem c3_sound {d : ℕ} {a b c : TTrie} (h : c3 a b c = true)
    {x y z : Fin d → Fin 3} (hx : x ∈ a.toFinset d) (hy : y ∈ b.toFinset d)
    (hz : z ∈ c.toFinset d) : ∃ k : Fin d, Ternary.IsGoodTriple (x k) (y k) (z k) := by
  induction d generalizing a b c with
  | zero =>
    cases a <;> cases b <;> cases c <;> simp_all [c3, toFinset, mem]
  | succ d ih =>
    cases a with
    | e => simp at hx
    | l => simp [toFinset, mem] at hx
    | n a0 a1 a2 =>
      cases b with
      | e => simp at hy
      | l => simp [toFinset, mem] at hy
      | n b0 b1 b2 =>
        cases c with
        | e => simp at hz
        | l => simp [toFinset, mem] at hz
        | n d0 d1 d2 =>
          simp only [c3, Bool.and_eq_true] at h
          rcases h with
            ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h000, h111⟩, h222⟩, h011⟩, h022⟩, h101⟩, h202⟩, h110⟩,
              h220⟩, h112⟩, h121⟩, h211⟩, h221⟩, h212⟩, h122⟩
          rw [mem_toFinset_iff, mem_n_iff] at hx hy hz
          rcases hx with ⟨hx0, mx0⟩ | ⟨hx1, mx1⟩ | ⟨hx2, mx2⟩ <;>
            rcases hy with ⟨hy0, my0⟩ | ⟨hy1, my1⟩ | ⟨hy2, my2⟩ <;>
            rcases hz with ⟨hz0, mz0⟩ | ⟨hz1, mz1⟩ | ⟨hz2, mz2⟩
          · obtain ⟨k, hk⟩ := ih h000 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my0)
              (mem_toFinset_iff.mpr mz0); exact ⟨Fin.succ k, hk⟩
          · exact ⟨0, by rw [hx0, hy0, hz1]; decide⟩
          · exact ⟨0, by rw [hx0, hy0, hz2]; decide⟩
          · exact ⟨0, by rw [hx0, hy1, hz0]; decide⟩
          · obtain ⟨k, hk⟩ := ih h011 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my1)
              (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
          · exact ⟨0, by rw [hx0, hy1, hz2]; decide⟩
          · exact ⟨0, by rw [hx0, hy2, hz0]; decide⟩
          · exact ⟨0, by rw [hx0, hy2, hz1]; decide⟩
          · obtain ⟨k, hk⟩ := ih h022 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my2)
              (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
          · exact ⟨0, by rw [hx1, hy0, hz0]; decide⟩
          · obtain ⟨k, hk⟩ := ih h101 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my0)
              (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
          · exact ⟨0, by rw [hx1, hy0, hz2]; decide⟩
          · obtain ⟨k, hk⟩ := ih h110 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
              (mem_toFinset_iff.mpr mz0); exact ⟨Fin.succ k, hk⟩
          · obtain ⟨k, hk⟩ := ih h111 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
              (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
          · obtain ⟨k, hk⟩ := ih h112 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
              (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
          · exact ⟨0, by rw [hx1, hy2, hz0]; decide⟩
          · obtain ⟨k, hk⟩ := ih h121 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my2)
              (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
          · obtain ⟨k, hk⟩ := ih h122 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my2)
              (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
          · exact ⟨0, by rw [hx2, hy0, hz0]; decide⟩
          · exact ⟨0, by rw [hx2, hy0, hz1]; decide⟩
          · obtain ⟨k, hk⟩ := ih h202 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my0)
              (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
          · exact ⟨0, by rw [hx2, hy1, hz0]; decide⟩
          · obtain ⟨k, hk⟩ := ih h211 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my1)
              (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
          · obtain ⟨k, hk⟩ := ih h212 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my1)
              (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
          · obtain ⟨k, hk⟩ := ih h220 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
              (mem_toFinset_iff.mpr mz0); exact ⟨Fin.succ k, hk⟩
          · obtain ⟨k, hk⟩ := ih h221 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
              (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
          · obtain ⟨k, hk⟩ := ih h222 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
              (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩

theorem c2_sound {d : ℕ} {a b : TTrie} (h : c2 a b = true)
    {x y z : Fin d → Fin 3} (hx : x ∈ a.toFinset d) (hy : y ∈ a.toFinset d)
    (hz : z ∈ b.toFinset d) (hne : x ≠ y) :
    ∃ k : Fin d, Ternary.IsGoodTriple (x k) (y k) (z k) := by
  induction d generalizing a b with
  | zero =>
    exact absurd (funext fun i ↦ i.elim0) hne
  | succ d ih =>
    cases a with
    | e => simp at hx
    | l => simp [toFinset, mem] at hx
    | n a0 a1 a2 =>
      cases b with
      | e => simp at hz
      | l => simp [toFinset, mem] at hz
      | n b0 b1 b2 =>
        simp only [c2, Bool.and_eq_true] at h
        rcases h with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h11⟩, h22⟩, h10⟩, h20⟩, h12⟩, h21⟩, h011⟩, h022⟩,
            h101⟩, h202⟩, h121⟩, h122⟩, h211⟩, h212⟩
        rw [mem_toFinset_iff, mem_n_iff] at hx hy hz
        have hs : x 0 = y 0 → x ∘ Fin.succ ≠ y ∘ Fin.succ := fun h0 hsuc ↦
          hne (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hsuc j) i)
        rcases hx with ⟨hx0, mx0⟩ | ⟨hx1, mx1⟩ | ⟨hx2, mx2⟩ <;>
          rcases hy with ⟨hy0, my0⟩ | ⟨hy1, my1⟩ | ⟨hy2, my2⟩ <;>
          rcases hz with ⟨hz0, mz0⟩ | ⟨hz1, mz1⟩ | ⟨hz2, mz2⟩
        · obtain ⟨k, hk⟩ := ih h00 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my0)
            (mem_toFinset_iff.mpr mz0) (hs (hx0.trans hy0.symm)); exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, by rw [hx0, hy0, hz1]; decide⟩
        · exact ⟨0, by rw [hx0, hy0, hz2]; decide⟩
        · exact ⟨0, by rw [hx0, hy1, hz0]; decide⟩
        · obtain ⟨k, hk⟩ := c3_sound h011 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my1)
            (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, by rw [hx0, hy1, hz2]; decide⟩
        · exact ⟨0, by rw [hx0, hy2, hz0]; decide⟩
        · exact ⟨0, by rw [hx0, hy2, hz1]; decide⟩
        · obtain ⟨k, hk⟩ := c3_sound h022 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my2)
            (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, by rw [hx1, hy0, hz0]; decide⟩
        · obtain ⟨k, hk⟩ := c3_sound h101 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my0)
            (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, by rw [hx1, hy0, hz2]; decide⟩
        · obtain ⟨k, hk⟩ := ih h10 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
            (mem_toFinset_iff.mpr mz0) (hs (hx1.trans hy1.symm)); exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := ih h11 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
            (mem_toFinset_iff.mpr mz1) (hs (hx1.trans hy1.symm)); exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := ih h12 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
            (mem_toFinset_iff.mpr mz2) (hs (hx1.trans hy1.symm)); exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, by rw [hx1, hy2, hz0]; decide⟩
        · obtain ⟨k, hk⟩ := c3_sound h121 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my2)
            (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := c3_sound h122 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my2)
            (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, by rw [hx2, hy0, hz0]; decide⟩
        · exact ⟨0, by rw [hx2, hy0, hz1]; decide⟩
        · obtain ⟨k, hk⟩ := c3_sound h202 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my0)
            (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
        · exact ⟨0, by rw [hx2, hy1, hz0]; decide⟩
        · obtain ⟨k, hk⟩ := c3_sound h211 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my1)
            (mem_toFinset_iff.mpr mz1); exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := c3_sound h212 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my1)
            (mem_toFinset_iff.mpr mz2); exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := ih h20 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
            (mem_toFinset_iff.mpr mz0) (hs (hx2.trans hy2.symm)); exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := ih h21 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
            (mem_toFinset_iff.mpr mz1) (hs (hx2.trans hy2.symm)); exact ⟨Fin.succ k, hk⟩
        · obtain ⟨k, hk⟩ := ih h22 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
            (mem_toFinset_iff.mpr mz2) (hs (hx2.trans hy2.symm)); exact ⟨Fin.succ k, hk⟩

private lemma isGoodTriple_swap12_tr {a b c : Fin 3} (h : Ternary.IsGoodTriple a b c) :
    Ternary.IsGoodTriple b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma isGoodTriple_swap23_tr {a b c : Fin 3} (h : Ternary.IsGoodTriple a b c) :
    Ternary.IsGoodTriple a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

theorem c1_sound {d : ℕ} {t : TTrie} (h : c1 t = true)
    {x y z : Fin d → Fin 3} (hx : x ∈ t.toFinset d) (hy : y ∈ t.toFinset d)
    (hz : z ∈ t.toFinset d) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ k : Fin d, Ternary.IsGoodTriple (x k) (y k) (z k) := by
  induction d generalizing t with
  | zero =>
    exact absurd (funext fun i ↦ i.elim0) hxy
  | succ d ih =>
    cases t with
    | e => simp at hx
    | l => simp [toFinset, mem] at hx
    | n a0 a1 a2 =>
      simp only [c1, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h10⟩, h20⟩, h12⟩, h21⟩
      rw [mem_toFinset_iff, mem_n_iff] at hx hy hz
      have hs : ∀ u v : Fin (d + 1) → Fin 3, u ≠ v → u 0 = v 0 → u ∘ Fin.succ ≠ v ∘ Fin.succ :=
        fun u v huv h0 hsuc ↦ huv (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hsuc j) i)
      rcases hx with ⟨hx0, mx0⟩ | ⟨hx1, mx1⟩ | ⟨hx2, mx2⟩ <;>
        rcases hy with ⟨hy0, my0⟩ | ⟨hy1, my1⟩ | ⟨hy2, my2⟩ <;>
        rcases hz with ⟨hz0, mz0⟩ | ⟨hz1, mz1⟩ | ⟨hz2, mz2⟩
      · obtain ⟨k, hk⟩ := ih h0 (mem_toFinset_iff.mpr mx0) (mem_toFinset_iff.mpr my0)
          (mem_toFinset_iff.mpr mz0) (hs _ _ hxy (hx0.trans hy0.symm))
          (hs _ _ hyz (hy0.trans hz0.symm)) (hs _ _ hxz (hx0.trans hz0.symm))
        exact ⟨Fin.succ k, hk⟩
      · exact ⟨0, by rw [hx0, hy0, hz1]; decide⟩
      · exact ⟨0, by rw [hx0, hy0, hz2]; decide⟩
      · exact ⟨0, by rw [hx0, hy1, hz0]; decide⟩
      · obtain ⟨k, hk⟩ := c2_sound h10 (mem_toFinset_iff.mpr my1) (mem_toFinset_iff.mpr mz1)
          (mem_toFinset_iff.mpr mx0) (hs _ _ hyz (hy1.trans hz1.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap12_tr (isGoodTriple_swap23_tr hk)⟩
      · exact ⟨0, by rw [hx0, hy1, hz2]; decide⟩
      · exact ⟨0, by rw [hx0, hy2, hz0]; decide⟩
      · exact ⟨0, by rw [hx0, hy2, hz1]; decide⟩
      · obtain ⟨k, hk⟩ := c2_sound h20 (mem_toFinset_iff.mpr my2) (mem_toFinset_iff.mpr mz2)
          (mem_toFinset_iff.mpr mx0) (hs _ _ hyz (hy2.trans hz2.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap12_tr (isGoodTriple_swap23_tr hk)⟩
      · exact ⟨0, by rw [hx1, hy0, hz0]; decide⟩
      · obtain ⟨k, hk⟩ := c2_sound h10 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr mz1)
          (mem_toFinset_iff.mpr my0) (hs _ _ hxz (hx1.trans hz1.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap23_tr hk⟩
      · exact ⟨0, by rw [hx1, hy0, hz2]; decide⟩
      · obtain ⟨k, hk⟩ := c2_sound h10 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
          (mem_toFinset_iff.mpr mz0) (hs _ _ hxy (hx1.trans hy1.symm))
        exact ⟨Fin.succ k, hk⟩
      · obtain ⟨k, hk⟩ := ih h1 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
          (mem_toFinset_iff.mpr mz1) (hs _ _ hxy (hx1.trans hy1.symm))
          (hs _ _ hyz (hy1.trans hz1.symm)) (hs _ _ hxz (hx1.trans hz1.symm))
        exact ⟨Fin.succ k, hk⟩
      · obtain ⟨k, hk⟩ := c2_sound h12 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr my1)
          (mem_toFinset_iff.mpr mz2) (hs _ _ hxy (hx1.trans hy1.symm))
        exact ⟨Fin.succ k, hk⟩
      · exact ⟨0, by rw [hx1, hy2, hz0]; decide⟩
      · obtain ⟨k, hk⟩ := c2_sound h12 (mem_toFinset_iff.mpr mx1) (mem_toFinset_iff.mpr mz1)
          (mem_toFinset_iff.mpr my2) (hs _ _ hxz (hx1.trans hz1.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap23_tr hk⟩
      · obtain ⟨k, hk⟩ := c2_sound h21 (mem_toFinset_iff.mpr my2) (mem_toFinset_iff.mpr mz2)
          (mem_toFinset_iff.mpr mx1) (hs _ _ hyz (hy2.trans hz2.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap12_tr (isGoodTriple_swap23_tr hk)⟩
      · exact ⟨0, by rw [hx2, hy0, hz0]; decide⟩
      · exact ⟨0, by rw [hx2, hy0, hz1]; decide⟩
      · obtain ⟨k, hk⟩ := c2_sound h20 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr mz2)
          (mem_toFinset_iff.mpr my0) (hs _ _ hxz (hx2.trans hz2.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap23_tr hk⟩
      · exact ⟨0, by rw [hx2, hy1, hz0]; decide⟩
      · obtain ⟨k, hk⟩ := c2_sound h12 (mem_toFinset_iff.mpr my1) (mem_toFinset_iff.mpr mz1)
          (mem_toFinset_iff.mpr mx2) (hs _ _ hyz (hy1.trans hz1.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap12_tr (isGoodTriple_swap23_tr hk)⟩
      · obtain ⟨k, hk⟩ := c2_sound h21 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr mz2)
          (mem_toFinset_iff.mpr my1) (hs _ _ hxz (hx2.trans hz2.symm))
        exact ⟨Fin.succ k, isGoodTriple_swap23_tr hk⟩
      · obtain ⟨k, hk⟩ := c2_sound h20 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
          (mem_toFinset_iff.mpr mz0) (hs _ _ hxy (hx2.trans hy2.symm))
        exact ⟨Fin.succ k, hk⟩
      · obtain ⟨k, hk⟩ := c2_sound h21 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
          (mem_toFinset_iff.mpr mz1) (hs _ _ hxy (hx2.trans hy2.symm))
        exact ⟨Fin.succ k, hk⟩
      · obtain ⟨k, hk⟩ := ih h2 (mem_toFinset_iff.mpr mx2) (mem_toFinset_iff.mpr my2)
          (mem_toFinset_iff.mpr mz2) (hs _ _ hxy (hx2.trans hy2.symm))
          (hs _ _ hyz (hy2.trans hz2.symm)) (hs _ _ hxz (hx2.trans hz2.symm))
        exact ⟨Fin.succ k, hk⟩

/-- Main soundness theorem for constant-weight admissible tries `I(d, w)`. -/
theorem isConstWeightAdmissible_of_checks {d w : ℕ} {t : TTrie}
    (hclean : t.isClean d = true) (hwt : t.hasConstWeight d w = true)
    (huniq : t.uniqueSupports = true) (hsize : t.size d = d.choose w)
    (hc1 : t.c1 = true) : Finset.IsConstWeightAdmissible d w (t.toFinset d) := by
  refine ⟨⟨?_, ?_⟩, ?_, hasConstWeight_sound hwt⟩
  · intro x hx y hy hne
    exact pair_support_of_constWeight (hasConstWeight_sound hwt x hx)
      (hasConstWeight_sound hwt y hy) (uniqueSupports_sound huniq hx hy hne)
  · intro x hx y hy z hz hxy hyz hxz
    exact c1_sound hc1 hx hy hz hxy hyz hxz
  · rw [size_eq_card hclean, hsize]

/-- Decomposes `c1 (.n a0 a1 a2) = true` for chunked `by rfl` witness proofs. -/
theorem c1_node_of {a0 a1 a2 : TTrie}
    (h0 : a0.c1 = true) (h1 : a1.c1 = true) (h2 : a2.c1 = true)
    (h10 : a1.c2 a0 = true) (h20 : a2.c2 a0 = true)
    (h12 : a1.c2 a2 = true) (h21 : a2.c2 a1 = true) :
    (TTrie.n a0 a1 a2).c1 = true := by
  simp [c1, h0, h1, h2, h10, h20, h12, h21]

/-- Decomposes `c2 (.n a0 a1 a2) (.n b0 b1 b2) = true` for chunked `by rfl` proofs. -/
theorem c2_node_of {a0 a1 a2 b0 b1 b2 : TTrie}
    (h00 : c2 a0 b0 = true) (h11 : c2 a1 b1 = true) (h22 : c2 a2 b2 = true)
    (h10 : c2 a1 b0 = true) (h20 : c2 a2 b0 = true) (h12 : c2 a1 b2 = true)
    (h21 : c2 a2 b1 = true)
    (k011 : c3 a0 a1 b1 = true) (k022 : c3 a0 a2 b2 = true)
    (k101 : c3 a1 a0 b1 = true) (k202 : c3 a2 a0 b2 = true)
    (k121 : c3 a1 a2 b1 = true) (k122 : c3 a1 a2 b2 = true)
    (k211 : c3 a2 a1 b1 = true) (k212 : c3 a2 a1 b2 = true) :
    c2 (TTrie.n a0 a1 a2) (TTrie.n b0 b1 b2) = true := by
  simp [c2, h00, h11, h22, h10, h20, h12, h21, k011, k022, k101, k202, k121, k122, k211, k212]

/-- Swapping `1 ↔ 2` in a `TTrie` implements `Ternary.swapOneTwo` on `toFinset`. -/
theorem toFinset_swap {d : ℕ} (t : TTrie) :
    t.swap.toFinset d = (t.toFinset d).image (fun s i ↦ Ternary.swapOneTwo (s i)) := by
  ext v
  simp only [mem_toFinset_iff, Finset.mem_image]
  constructor
  · intro hv
    refine ⟨fun i ↦ Ternary.swapOneTwo (v i), ?_, funext fun i ↦ Ternary.swapOneTwo_involutive _⟩
    induction d generalizing t with
    | zero =>
      cases t with
      | e => simp [swap, mem] at hv
      | l => simp [mem]
      | n _ _ _ => simp [swap, mem] at hv
    | succ d ih =>
      cases t with
      | e => simp [swap, mem] at hv
      | l => simp [swap, mem] at hv
      | n c0 c1 c2 =>
        simp only [swap, mem] at hv ⊢
        match h0 : v 0 with
        | 0 =>
          rw [h0] at hv
          simp only [Ternary.swapOneTwo_zero]
          exact ih c0 (v ∘ Fin.succ) hv
        | 1 =>
          rw [h0] at hv
          simp only [Ternary.swapOneTwo_one]
          exact ih c2 (v ∘ Fin.succ) hv
        | 2 =>
          rw [h0] at hv
          simp only [Ternary.swapOneTwo_two]
          exact ih c1 (v ∘ Fin.succ) hv
  · rintro ⟨u, hu, rfl⟩
    induction d generalizing t with
    | zero =>
      cases t with
      | e => simp [mem] at hu
      | l => simp [swap, mem]
      | n _ _ _ => simp [mem] at hu
    | succ d ih =>
      cases t with
      | e => simp [mem] at hu
      | l => simp [mem] at hu
      | n c0 c1 c2 =>
        simp only [swap, mem] at hu ⊢
        match h0 : u 0 with
        | 0 =>
          rw [h0] at hu
          simp only [Ternary.swapOneTwo_zero]
          exact ih c0 (u ∘ Fin.succ) hu
        | 1 =>
          rw [h0] at hu
          simp only [Ternary.swapOneTwo_one]
          exact ih c1 (u ∘ Fin.succ) hu
        | 2 =>
          rw [h0] at hu
          simp only [Ternary.swapOneTwo_two]
          exact ih c2 (u ∘ Fin.succ) hu

/-- Soundness of `TTrie` checks for `IsMetaExtendable` on constant-weight tries. -/
theorem isMetaExtendable_of_checks {d w₀ w₁ : ℕ} {t0 t1 t2 : TTrie}
    (ha0 : (t0.toFinset d).IsAdmissibleTernary)
    (ha1 : (t1.toFinset d).IsAdmissibleTernary)
    (ha2 : (t2.toFinset d).IsAdmissibleTernary)
    (hw0 : t0.hasConstWeight d w₀ = true)
    (hw1 : t1.hasConstWeight d w₁ = true)
    (hw2 : t2.hasConstWeight d w₁ = true)
    (hwlt : w₀ < w₁)
    (hc2_01 : c2 t0 t1 = true)
    (hc2_02 : c2 t0 t2 = true)
    (hc3_012 : c3 t0 t1 t2 = true) :
    IsMetaExtendable (t0.toFinset d) (t1.toFinset d) (t2.toFinset d) := by
  rw [isMetaExtendable_iff]
  refine ⟨ha0, ha1, ha2, ?_, ?_, ?_⟩
  · intro s hs s' hs'
    rw [hasConstWeight_sound hw0 s hs]
    rcases hs' with hs1 | hs2
    · rwa [hasConstWeight_sound hw1 s' hs1]
    · rwa [hasConstWeight_sound hw2 s' hs2]
  · intro x hx y hy z hz
    by_cases hxy : x = y
    · subst hxy
      have hwx := hasConstWeight_sound hw0 x hx
      have hwz : Finset.ternaryWeight z = w₁ := by
        rcases hz with hz1 | hz2
        · exact hasConstWeight_sound hw1 z hz1
        · exact hasConstWeight_sound hw2 z hz2
      have hlt : Finset.ternaryWeight x < Finset.ternaryWeight z := by omega
      have hex : ∃ k : Fin d, x k = 0 ∧ z k ≠ 0 := by
        by_contra h
        push Not at h
        have hsub : (Finset.univ.filter fun k : Fin d ↦ z k ≠ 0) ⊆
            (Finset.univ.filter fun k : Fin d ↦ x k ≠ 0) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          intro hx0; exact hk (h k hx0)
        have hle := Finset.card_le_card hsub
        change Finset.ternaryWeight z ≤ Finset.ternaryWeight x at hle
        omega
      rcases hex with ⟨k, hk0, hkz⟩
      exact ⟨k, Or.inl ⟨hk0, hk0, hkz⟩⟩
    · rcases hz with hz1 | hz2
      · exact c2_sound hc2_01 hx hy hz1 hxy
      · exact c2_sound hc2_02 hx hy hz2 hxy
  · intro x hx y hy z hz
    exact c3_sound hc3_012 hx hy hz

end TTrie

end Papers.arxiv_2209_10045
