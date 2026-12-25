import ThreeColourProofs.PHGrant
import ThreeColourProofs.CutLibraryId

/-! A response grade for universally quantified laws. -/
namespace GCut.Syntax
open DescentPH
noncomputable section

abbrev Rule := ℕ → ℕ → Prop
def Grade (r m : ℕ) (Q : Rule) : Prop :=
  ∀ x, ∃ y ≤ endPoint r m (8*(m+x)), Q x y

def Slow (r : ℕ) (Q : Rule) : Prop := ∃ m ≥ 4, Grade r m Q

def relative (Q : Rule) (L : List Rule) := law Q :: L.map (fun R => (law R).dual)

variable {j r m l t x s : ℕ} {P Q : Rule} {L : List Rule}

theorem Grade.mono (H : Grade r m Q) (hr : 2 ≤ r) (hm : 1 ≤ m) (h : m ≤ s) :
    Grade r s Q := by
  intro i
  obtain ⟨y,hy,hQ⟩ := H i
  exact ⟨y,hy.trans (((endPoint_strict (by omega : 1 ≤ r) hm).monotone
    (show 8*(m+i) ≤ 8*(s+i) by omega)).trans (endPoint_level hr hm h _)),hQ⟩

theorem Grade.refute (hm : 4 ≤ m) (H : Grade (j+2) m Q) (s : ℕ)
    (hu : m ≤ t) :
    Reject (reserve m (j+1)) s (.ex (fun x => .all (fun y => .atom (¬ Q x y)))) t := by
  intro u h _ i hi w hw _
  obtain ⟨y,hy,hQ⟩ := H i
  refine ⟨y,hy.trans ?_,not_not.mpr hQ⟩
  rw [reserve_fast (by omega)]
  exact (endPoint_strict (by omega : 1 ≤ j+2) (by omega : 1 ≤ m)).monotone (by omega)

theorem Z.eval_relative (p : Z r t l (relative P L)) (hm : 4 ≤ m) (ht : t ≤ m) :
    FinD r m l (insert (.all (fun i => ask (P i))) (debts L)) := by
  have hu := p.eval (fun _ => 0) hm ht (fun i => Fin.elim0 i)
  rw [relative,view_cons,GCut.Syntax.eval_law] at hu
  have E : view (L.map (fun R => (law R).dual)) (fun _ => 0) = debts L := by
    ext A
    simp [view,debts,Form.dual,eq_comm]
  rw [E] at hu
  exact hu

theorem Z.raise_grade (p : Z r t l (relative P L)) (hr : 2 ≤ r)
    (hm : 4 ≤ m) (hl : l ≤ m) (ht : t ≤ m) (hL : ∀ Q ∈ L, Grade r m Q) :
    Grade r (m+1) P := by
  obtain ⟨j,rfl⟩ : ∃ j, r = j+2 := ⟨r-2,by omega⟩
  intro x
  let a := ofNatK l (show l < m+2 by omega)
  have h₀ : D (j+1) m (peak a (0+1)) (insert (.all (fun i => ask (P i))) (debts L)) :=
    (p.eval_relative hm ht).first hl (show l < m+2 by omega)
  have h₁ := (h₀.inv x).collapse
  rw [Nat.zero_add] at h₁
  have hs : Simple ∅ := by intro A hA; cases hA
  have side : Sides (reserve m (j+1)) (endPoint (j+2) (m+1) (8*(m+1+x))) (m+x)
      (insert (ask (P x)) (debts L)) (insert (ask (P x)) ∅) := by
    intro A hA
    rcases Set.mem_insert_iff.mp hA with rfl|⟨Q,hQ,rfl⟩
    · exact .inl (Set.mem_insert _ _)
    · exact .inr ((hL Q hQ).refute hm _ (by omega))
  have hb := (top_credit_level hm hl j x).trans
    ((endPoint_strict (by omega : 1 ≤ j+2) (by omega : 1 ≤ m+1)).monotone
      (show 8*(m+x) ≤ 8*(m+1+x) by omega))
  have hg := (norm_reserve (by omega : 1 ≤ m) (j+1)).trans (Nat.le_add_right m x)
  have h := (h₁.strategic (hs.add (.ask (P x))) hg hb side).mono hb
  exact h.question.resolve_right (by simp [Solved])

end
end GCut.Syntax
#print axioms GCut.Syntax.Z.raise_grade
