import ThreeColourProofs.CutRiseSmall

/-!
If Y is at most the available number x, an atomic induction on i from 0 to x proves Y>i, unless
Y was supplied in the meantime to the existential side formula.
-/
namespace GCut.Syntax.Rise
variable {d n : ℕ} {F : Amount n}

def found (F : Amount n) : Formula n := .ex (.atom (fun ρ => F (tail ρ) = ρ 0))

@[simp] theorem found_weaken (F : Amount n) :
    (found F).weaken = found (fun ρ => F (tail ρ)) := by
  rw [weaken_reindex]
  simp [found,Formula.reindex,Function.comp_def]

private theorem begin_search (F : Amount n) :
    Pr d [.atom (fun ρ => ¬ F ρ ≤ 0),found F] := by
  let R : Env (n+1) → Prop := fun ρ => F (tail ρ) = ρ 0
  apply Pr.ex (B := .atom R) .zero (.tail _ (.head _))
    (Δ := [(.atom R : Formula (n+1)).inst .zero,.atom (fun ρ => ¬ F ρ ≤ 0)])
  · simp [List.cons_subset]
  rw [inst_reindex,Formula.reindex]
  apply Pr.ax
  intro ρ
  by_cases h : F ρ ≤ 0
  · exact ⟨_,.head _,by simp [R,Term.eval]; omega⟩
  · exact ⟨_,.tail _ (.head _),h⟩

private theorem next_search (F : Amount n) :
    Pr d [.atom (fun ρ => ¬ ¬ F (tail ρ) ≤ ρ 0),
      .atom (fun ρ => ¬ F (tail ρ) ≤ ρ 0 + 1),found (fun ρ => F (tail ρ))] := by
  let R : Env (n+2) → Prop := fun ρ => F (tail (tail ρ)) = ρ 0
  let A : Env (n+1) → Prop := fun ρ => ¬ ¬ F (tail ρ) ≤ ρ 0
  let B : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0+1
  apply Pr.ex (B := .atom R) (.succ (.var 0)) (.tail _ (.tail _ (.head _)))
    (Δ := [(.atom R : Formula (n+2)).inst (.succ (.var 0)),.atom A,.atom B])
  · simp [List.cons_subset,A,B]
  rw [inst_reindex,Formula.reindex]
  apply Pr.ax
  intro ρ
  rcases lt_trichotomy (F (tail ρ)) (ρ 0+1) with h|h|h
  · exact ⟨A,.tail _ (.head _),not_not.mpr (by omega)⟩
  · exact ⟨_,.head _,by simpa [R,Term.eval] using h⟩
  · exact ⟨B,.tail _ (.tail _ (.head _)),h.not_ge⟩

theorem need_found (F : Amount n) : Pr d [(need F).dual,found F] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0
  apply Pr.all (B := .atom R) (.head _) (Ξ := [.atom R,(found F).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [found_weaken]
  let X : Amount (n+1) := fun ρ => F (tail ρ)
  let A : Env (n+2) → Prop := fun ρ => ¬ X (tail ρ) ≤ ρ 0
  apply Pr.ind (.var 0) (Nat.zero_le d) (.atom A) _ _ _ (begin_search X) (next_search X)
  · rw [inst_reindex]
    simp [Formula.reindex,A,Function.comp_def,Term.eval,X,R]
  · rw [inst_reindex]
    simp only [Formula.reindex,A,Function.comp_def,Term.eval,tail_push,push_zero]
    apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  · rw [inc_reindex]
    simp [Formula.reindex,Formula.dual,A,Function.comp_def,List.cons_subset,found_weaken,X]

theorem Small.found (h : Small F) (hd : 2 ≤ d) : Pr d [Rise.found F] := by
  apply Pr.cut (by omega : 1 ≤ d) (need_pos F) _ (List.Subset.refl _) (h.suffices hd) (need_found F)
  simp [List.cons_subset]

#print axioms need_found
#print axioms Small.found
end GCut.Syntax.Rise
