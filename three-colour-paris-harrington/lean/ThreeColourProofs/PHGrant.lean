import ThreeColourProofs.PHGrantHeight
import ThreeColourProofs.CutLibrary

/-! No charge for the number of laws or the length of their matrices. -/
namespace GCut.Syntax
open DescentPH
noncomputable section

variable {h r m l t x : ℕ} {P : ℕ → Prop} {Q : ℕ → ℕ → Prop} {L : List (ℕ → ℕ → Prop)}

def rangeLimit (r m : ℕ) := diagonal r (8*m)
def replyLimit (r m x : ℕ) := endPoint r m (8*max m x)

def Replies (r m : ℕ) (Q : ℕ → ℕ → Prop) : Prop :=
  ∀ x ≤ rangeLimit r m, ∃ y ≤ replyLimit r m x, Q x y

theorem law_reject (hm : 4 ≤ m) (H : Replies (h+2) m Q) :
    Reject (reserve m (h+1)) (rangeLimit (h+2) m)
      (.ex (fun x => .all (fun y => .atom (¬ Q x y)))) m := by
  intro u hu hb x hx w hw _
  obtain ⟨y,hy,hQ⟩ := H x (hx.trans hb)
  refine ⟨y,hy.trans ?_,not_not.mpr hQ⟩
  rw [reserve_fast (by omega)]
  exact (endPoint_strict (by omega : 1 ≤ h+2) (by omega : 1 ≤ m)).monotone
    (by omega)

theorem Z.free_grants (p : Z r t l (grant P L)) (hr : 2 ≤ r)
    (hm : 4 ≤ m) (hl : l ≤ m) (ht : t ≤ m) (hL : ∀ Q ∈ L, Replies r m Q) :
    ∃ i ≤ rangeLimit r m, P i := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  have side : Sides (reserve m (h+1)) (rangeLimit (h+2) m) m
      (insert (stmt P) (debts L)) (insert (ask P) ∅) := by
    intro A hA
    rcases Set.mem_insert_iff.mp hA with rfl|⟨Q,hQ,rfl⟩
    · exact .inl (Set.mem_insert _ _)
    · exact .inr (law_reject hm (hL Q hQ))
  have hs : Simple ∅ := by intro A hA; cases hA
  have H := (p.grant_eval hm ht).strategic hl (hs.add (.ask P)) side
  exact H.question.resolve_right (by simp [Solved])

theorem Z.replies (p : Z r t l [law Q]) (hr : 2 ≤ r) (hm : 4 ≤ m)
    (hl : l < m) (ht : t ≤ m) : Replies r m Q := by
  intro x _
  obtain ⟨y,hy,hQ⟩ := p.law_bound hr hm hl.le ht x
  exact ⟨y,hy.trans (((endPoint_strict (by omega : 1 ≤ r) (by omega : 1 ≤ l+1)).monotone
    (show 4*(m+x) ≤ 8*max m x by omega)).trans
    (endPoint_level hr (by omega) hl _)),hQ⟩

theorem Z.simple_grants (p : Z r t l (grant P L)) (hr : 2 ≤ r)
    (hm : 4 ≤ m) (hl : l ≤ m) (ht : t ≤ m)
    (hL : ∀ Q ∈ L, ∃ a b, a < m ∧ b ≤ m ∧ Z r b a [law Q]) :
    ∃ i ≤ rangeLimit r m, P i := by
  apply p.free_grants hr hm hl ht
  intro Q hQ
  obtain ⟨a,b,ha,hb,h⟩ := hL Q hQ
  exact h.replies hr hm ha hb

theorem Z.import_gap (p : Z r t l (grant P L)) (hr : 2 ≤ r)
    (hm : 4 ≤ m) (hl : l ≤ m) (ht : t ≤ m)
    (hard : ∀ i ≤ rangeLimit r m, ¬ P i) :
    ∃ Q ∈ L, (∃ x ≤ rangeLimit r m, ∀ y ≤ replyLimit r m x, ¬ Q x y) ∧
      ∀ a < m, ∀ b ≤ m, ¬ Z r b a [law Q] := by
  have hL : ¬ ∀ Q ∈ L, Replies r m Q := by
    intro h
    obtain ⟨i,hi,hP⟩ := p.free_grants hr hm hl ht h
    exact hard _ hi hP
  push Not at hL
  obtain ⟨Q,hQ,H⟩ := hL
  refine ⟨Q,hQ,?_,fun a ha b hb hz => H (hz.replies hr hm ha hb)⟩
  unfold Replies at H
  push Not at H
  exact H

end
end GCut.Syntax
#print axioms GCut.Syntax.Z.free_grants
#print axioms GCut.Syntax.Z.simple_grants
#print axioms GCut.Syntax.Z.import_gap
