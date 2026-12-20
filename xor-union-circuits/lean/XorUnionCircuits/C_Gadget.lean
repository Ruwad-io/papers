import XorUnionCircuits.C_Basic

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Finset

namespace XorUnionCircuits

/-- `𝟙_i`. -/
def unit {k : ℕ} (i : Fin k) : Fin k → ZMod 2 := Pi.single i 1

/-- **`def:gadget`.** A gadget on the block `Fin k` (ports `0` and `1`, the article's `1` and `2`). -/
structure IsGadget {k : ℕ} (R P : Finset (Fin k → ZMod 2)) : Prop where
  three : 3 ≤ P.card
  sub : P ⊆ R
  G1 : ∀ A A' : Finset (Fin k → ZMod 2), A.Nonempty → A'.Nonempty → P ⊆ image₂ (· + ·) A A' →
    image₂ (· + ·) A A' ⊆ R → A.card = 1 ∨ A'.card = 1
  G2 : ∀ i, ∃ a ∈ P, ∃ a' ∈ P, a i ≠ a' i
  G3 : 0 ∈ R ∧ (∀ h : 2 ≤ k, unit ⟨0, by omega⟩ ∈ R ∧ unit ⟨1, by omega⟩ ∈ R)

/-- A partial assignment `ρ` (assigned coordinates `I`, values `v`) and compatibility. -/
def Compat {k : ℕ} (I : Finset (Fin k)) (v x : Fin k → ZMod 2) : Prop := ∀ i ∈ I, x i = v i

/-- Forcing number at most `κ` (`def:gadget`); positively forced if the assigned values are all `1`. -/
def ForcingLe {k : ℕ} (R P : Finset (Fin k → ZMod 2)) (κ : ℕ) (pos : Bool) : Prop :=
  ∀ ξ ∈ P, ∃ I : Finset (Fin k), ∃ v : Fin k → ZMod 2, I.card ≤ κ ∧ (pos → ∀ i ∈ I, v i = 1) ∧
    ∀ x ∈ R, Compat I v x ↔ x = ξ

/-- **`lem:affine`.** If `(B, R, P)` is a gadget, no affine subspace `L` satisfies `P ⊆ L ⊆ R`. -/
theorem gadget_not_affine {k : ℕ} {R P : Finset (Fin k → ZMod 2)} (hg : IsGadget R P)
    (L : Finset (Fin k → ZMod 2)) (hL : ∃ A : AffineSubspace (ZMod 2) (Fin k → ZMod 2), (A : Set (Fin k → ZMod 2)) = ↑L) :
    ¬ (P ⊆ L ∧ L ⊆ R) := by
  rintro ⟨hPL, hLR⟩
  obtain ⟨A, hA⟩ := hL
  obtain ⟨p₁, h₁, p₂, h₂, hne⟩ := one_lt_card.1 (by have := hg.three; omega : 1 < P.card)
  have hp₁ : p₁ ∈ A := by rw [← SetLike.mem_coe, hA]; exact hPL h₁
  have hp₂ : p₂ ∈ A := by rw [← SetLike.mem_coe, hA]; exact hPL h₂
  have hu : p₂ - p₁ ∈ A.direction := AffineSubspace.vsub_mem_direction hp₂ hp₁
  have hsum : image₂ (· + ·) ({0, p₂ - p₁} : Finset _) L = L := by
    apply Subset.antisymm
    · intro x hx
      simp only [mem_image₂, mem_insert, mem_singleton] at hx
      obtain ⟨u, hu', y, hy, rfl⟩ := hx
      have hyA : y ∈ A := by rw [← SetLike.mem_coe, hA]; exact hy
      rcases hu' with rfl | rfl
      · simpa using hy
      · have := AffineSubspace.vadd_mem_of_mem_direction hu hyA
        rw [← Finset.mem_coe, ← hA]; exact this
    · intro x hx; exact mem_image₂.2 ⟨0, by simp, x, hx, zero_add x⟩
  have hc := hg.G1 {0, p₂ - p₁} L (by simp) ⟨p₁, hPL h₁⟩ (by rw [hsum]; exact hPL) (by rw [hsum]; exact hLR)
  have hu0 : p₂ - p₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rcases hc with h | h
  · rw [card_pair (Ne.symm hu0)] at h; omega
  · have := card_le_card hPL; have := hg.three; omega

/-- The edge gadget: `R = P = {00, 01, 10}` on `Fin 2`. -/
def edgeR : Finset (Fin 2 → ZMod 2) := {![0, 0], ![0, 1], ![1, 0]}

/-- **`lem:edge`.** The edge gadget is a gadget with forcing number at most `2`. -/
theorem edge_gadget : IsGadget edgeR edgeR ∧ ForcingLe edgeR edgeR 2 false := by
  refine ⟨⟨by decide, subset_rfl, ?_, by decide, ?_⟩, ?_⟩
  · decide
  · exact ⟨by decide, fun _ => ⟨(by decide : unit (0 : Fin 2) ∈ edgeR), (by decide : unit (1 : Fin 2) ∈ edgeR)⟩⟩
  · intro ξ hξ
    simp only [edgeR, mem_insert, mem_singleton] at hξ
    rcases hξ with rfl | rfl | rfl
    · exact ⟨{0, 1}, 0, by decide, by simp, by unfold Compat; decide⟩
    · exact ⟨{1}, ![0, 1], by decide, by simp, by unfold Compat; decide⟩
    · exact ⟨{0}, ![1, 0], by decide, by simp, by unfold Compat; decide⟩

/-! ### The six-site gadget (`lem:six`) -/

def ξ₁ : Fin 6 → ZMod 2 := ![1, 1, 1, 0, 0, 0]
def ξ₂ : Fin 6 → ZMod 2 := ![0, 0, 0, 1, 1, 1]
def ξ₃ : Fin 6 → ZMod 2 := ![1, 0, 0, 1, 0, 0]
def one6 : Fin 6 → ZMod 2 := fun _ => 1

/-- `R₆ = {z : |z| ≤ 2} ∪ {ξ₁, ξ₂}`. -/
def R6 : Finset (Fin 6 → ZMod 2) := univ.filter (fun z => wt z ≤ 2 ∨ z = ξ₁ ∨ z = ξ₂)
def P6 : Finset (Fin 6 → ZMod 2) := {ξ₁, ξ₂, ξ₃}

/-- The only complementary words of `R₆` are `ξ₁, ξ₂`. -/
theorem R6_compl : ∀ x : Fin 6 → ZMod 2, x ∈ R6 → x + one6 ∈ R6 → x = ξ₁ ∨ x = ξ₂ := by
  unfold R6 wt; decide

theorem six_core {A A' : Finset (Fin 6 → ZMod 2)} {a b d : Fin 6 → ZMod 2} (ha : a ∈ A)
    (h1 : a + b = ξ₁) (h2 : a + d = ξ₂) (hsub : ∀ x ∈ A, ∀ y ∈ A', x + y ∈ R6)
    (hb : b ∈ A') (hd : d ∈ A') (h3 : ∃ x ∈ A, ∃ y ∈ A', x + y = ξ₃) : A = {a} := by
  have hbd : b + d = one6 := by
    have : (a + b) + (a + d) = b + d := by
      rw [show a + b + (a + d) = b + d + (a + a) by abel, add_self', add_zero]
    rw [← this, h1, h2]; decide
  have hA : ∀ x ∈ A, x = a ∨ x = a + one6 := by
    intro x hx
    have e : x + d = x + b + one6 := by
      rw [← hbd, show x + b + (b + d) = x + d + (b + b) by abel, add_self', add_zero]
    rcases R6_compl (x + b) (hsub x hx b hb) (e ▸ hsub x hx d hd) with h | h
    · left
      have : x = (x + b) + b := by rw [add_assoc, add_self', add_zero]
      rw [this, h, ← h1, add_assoc, add_self', add_zero]
    · right
      have : x = (x + b) + b := by rw [add_assoc, add_self', add_zero]
      rw [this, h, ← h2, ← hbd]
      abel
  have hnot : a + one6 ∉ A := by
    intro ha1
    obtain ⟨x, hx, y, hy, hxy⟩ := h3
    have c1 := R6_compl (a + y) (hsub a ha y hy) (by
      rw [show a + y + one6 = a + one6 + y by abel]; exact hsub _ ha1 y hy)
    have c2 := R6_compl (a + one6 + y) (hsub _ ha1 y hy) (by
      rw [show a + one6 + y + one6 = a + y + (one6 + one6) by abel, add_self', add_zero]
      exact hsub a ha y hy)
    rcases hA x hx with rfl | rfl
    · rw [hxy] at c1; revert c1; decide
    · rw [hxy] at c2; revert c2; decide
  ext x
  simp only [mem_singleton]
  constructor
  · intro hx
    rcases hA x hx with h | h
    · exact h
    · exact absurd (h ▸ hx) hnot
  · rintro rfl; exact ha

/-- The `18` clauses of `lem:six` (as sets of variables `{i,j,l}`, clause `¬xᵢ ∨ ¬xⱼ ∨ ¬xₗ`). -/
def clauses6 : Finset (Finset (Fin 6)) :=
  (univ.powersetCard 3 : Finset (Finset (Fin 6))).filter (fun c => c ≠ {0, 1, 2} ∧ c ≠ {3, 4, 5})

set_option maxRecDepth 100000 in
theorem clauses6_card : clauses6.card = 18 ∧ ∀ i, (clauses6.filter (fun c => i ∈ c)).card = 9 := by
  unfold clauses6; decide +kernel

set_option maxRecDepth 100000 in
theorem R6_models : ∀ x : Fin 6 → ZMod 2, x ∈ R6 ↔ ∀ c ∈ clauses6, ∃ i ∈ c, x i = 0 := by
  unfold R6 wt clauses6; decide +kernel

/-- **`lem:six`.** `(Fin 6, R₆, {ξ₁, ξ₂, ξ₃})` is a positively forced gadget with forcing number at most `3`;
`R₆` is the model set of the `18` clauses `¬xᵢ ∨ ¬xⱼ ∨ ¬xₗ`, `{i,j,l} ≠ {1,2,3}, {4,5,6}`, and every variable
occurs in `9` of them. -/
theorem six_gadget :
    IsGadget R6 P6 ∧ ForcingLe R6 P6 3 true ∧
    clauses6.card = 18 ∧ (∀ i, (clauses6.filter (fun c => i ∈ c)).card = 9) ∧
     ∀ x : Fin 6 → ZMod 2, x ∈ R6 ↔ ∀ c ∈ clauses6, ∃ i ∈ c, x i = 0 := by
  refine ⟨⟨by decide, by unfold P6 R6 wt; decide, ?_, by unfold P6; decide, ?_⟩, ?_, clauses6_card.1,
    clauses6_card.2, R6_models⟩
  · intro A A' hA hA' hP hR
    have hsub : ∀ x ∈ A, ∀ y ∈ A', x + y ∈ R6 := fun x hx y hy => hR (mem_image₂_of_mem hx hy)
    have g1 := hP (show ξ₁ ∈ P6 by decide)
    have g2 := hP (show ξ₂ ∈ P6 by decide)
    have g3 := hP (show ξ₃ ∈ P6 by decide)
    obtain ⟨a, ha, b, hb, hab⟩ := mem_image₂.1 g1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_image₂.1 g2
    obtain ⟨x₃, hx₃, y₃, hy₃, h₃⟩ := mem_image₂.1 g3
    have hadR := hsub a ha d hd
    have hcbR := hsub c hc b hb
    have hsum : (a + d) + (c + b) = one6 := by
      rw [show a + d + (c + b) = (a + b) + (c + d) by abel, hab, hcd]; decide
    have e : c + b = a + d + one6 := by
      rw [← hsum, show a + d + (a + d + (c + b)) = c + b + ((a + d) + (a + d)) by abel, add_self', add_zero]
    rcases R6_compl (a + d) hadR (e ▸ hcbR) with h | h
    · -- a + d = ξ₁ = a + b, so d = b: the second factor is a singleton
      right
      have hdb : d = b := add_left_cancel (h.trans hab.symm)
      have hsub' : ∀ y ∈ A', ∀ x ∈ A, y + x ∈ R6 := fun y hy x hx => by rw [add_comm]; exact hsub x hx y hy
      have := six_core (A := A') (A' := A) (a := b) (b := a) (d := c) hb (by rw [add_comm]; exact hab)
        (by rw [add_comm, ← hdb]; exact hcd) hsub' ha hc ⟨y₃, hy₃, x₃, hx₃, by rw [add_comm]; exact h₃⟩
      rw [this, card_singleton]
    · -- a + d = ξ₂ = c + d, so a = c: the first factor is a singleton
      left
      have hac : a = c := add_right_cancel (h.trans hcd.symm)
      have := six_core (A := A) (A' := A') (a := a) (b := b) (d := d) ha hab h hsub hb hd
        ⟨x₃, hx₃, y₃, hy₃, h₃⟩
      rw [this, card_singleton]
  · exact ⟨by unfold R6 wt; decide, fun _ => ⟨(by unfold R6 wt; decide : unit (0 : Fin 6) ∈ R6),
      (by unfold R6 wt; decide : unit (1 : Fin 6) ∈ R6)⟩⟩
  · intro ξ hξ
    simp only [P6, mem_insert, mem_singleton] at hξ
    rcases hξ with rfl | rfl | rfl
    · exact ⟨{0, 1, 2}, one6, by decide, by simp [one6], by unfold Compat R6 wt; decide⟩
    · exact ⟨{3, 4, 5}, one6, by decide, by simp [one6], by unfold Compat R6 wt; decide⟩
    · exact ⟨{0, 3}, one6, by decide, by simp [one6], by unfold Compat R6 wt; decide⟩

end XorUnionCircuits

#print axioms XorUnionCircuits.gadget_not_affine
#print axioms XorUnionCircuits.edge_gadget
#print axioms XorUnionCircuits.six_gadget
