import ThreeColourProofs.UniformRise
import ThreeColourProofs.PHCover
import Mathlib.Data.Nat.Log

/-!
The maximum of n parameters is supplied in height 1+⌈log₂ n⌉. An atomic cut splits the list of
possible witnesses in two.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Cover
variable {d n b h : ℕ} {Γ : Seqn n} {F : Amount n}

theorem need_when (u : Term n) (hu : u.depth ≤ 1) (hm : need F ∈ Γ)
    (h : ∀ ρ, ok Γ ρ ∨ F ρ ≤ u.eval ρ) : U d 1 Γ := by
  let R : Env (n+1) → Prop := fun ρ => F (tail ρ) ≤ ρ 0
  apply U.ex (B := .atom R) u hu hm (List.Subset.refl _)
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  rcases h ρ with hl|hr
  · exact hl.more _
  · exact ⟨_,.head _,by simpa [R] using hr⟩

theorem need_balanced (hm : need F ∈ Γ) (L : List (Fin n)) (hl : L.length ≤ 2^h)
    (hc : ∀ ρ, ok Γ ρ ∨ F ρ ≤ 0 ∨ ∃ i ∈ L, F ρ ≤ ρ i) : U d (h+1) Γ := by
  induction h generalizing Γ L with
  | zero =>
    cases L with
    | nil =>
      apply need_when .zero (by simp [Term.depth]) hm
      simpa [Term.eval] using hc
    | cons i L =>
      have hz : L = [] := by simpa using hl
      subst L
      apply need_when (.var i) (by simp [Term.depth]) hm
      intro ρ
      rcases hc ρ with h|h|⟨j,hj,h⟩
      · exact .inl h
      · exact .inr (h.trans (Nat.zero_le _))
      · have : j = i := by simpa using hj
        subst j
        exact .inr h
  | succ h ih =>
    let J := L.take (2^h)
    let K := L.drop (2^h)
    have split : J ++ K = L := List.take_append_drop ..
    have jlen : J.length ≤ 2^h := by simp [J]
    have klen : K.length ≤ 2^h := by rw [pow_succ] at hl; simp [K]; omega
    let R : Env n → Prop := fun ρ => ∃ i ∈ J, F ρ ≤ ρ i
    apply Z.cut (Nat.zero_le d) (.atom R) (b := h+1) (c := h+1)
      (by omega) (by omega) (List.Subset.refl _) (List.Subset.refl _)
    · apply ih (.tail _ hm) K klen
      intro ρ
      rcases hc ρ with h|h|⟨i,hi,h⟩
      · exact .inl (h.more _)
      · exact .inr (.inl h)
      rw [← split] at hi
      rcases List.mem_append.mp hi with hj|hk
      · exact .inl ⟨R,.head _,i,hj,h⟩
      · exact .inr (.inr ⟨i,hk,h⟩)
    · apply ih (.tail _ hm) J jlen
      intro ρ
      by_cases hr : R ρ
      · exact .inr (.inr hr)
      · exact .inl ⟨fun σ => ¬ R σ,.head _,hr⟩

theorem peak_attained (ρ : Env n) : peak ρ ≤ 0 ∨ ∃ i, peak ρ ≤ ρ i := by
  induction n with
  | zero => exact .inl le_rfl
  | succ n ih =>
    right
    rw [peak]
    rcases ih (tail ρ) with h|⟨i,h⟩
    · exact ⟨0,max_le le_rfl (h.trans (Nat.zero_le _))⟩
    · rcases max_choice (ρ 0) (peak (tail ρ)) with e|e
      · exact ⟨0,e.le⟩
      · exact ⟨i.succ,e.le.trans h⟩

theorem peak_short (hn : n ≤ 2^h) : U d (h+1) [need (peak (n := n))] := by
  apply need_balanced (.head _) (List.ofFn id) (by simpa using hn)
  intro ρ
  right
  simpa [List.mem_ofFn] using peak_attained ρ

end
#print axioms need_balanced
#print axioms peak_short
end GCut.Syntax.Rise.Uniform
