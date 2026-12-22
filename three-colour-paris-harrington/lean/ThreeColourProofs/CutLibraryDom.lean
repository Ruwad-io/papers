import ThreeColourProofs.CutLibraryDomStep
import ThreeColourProofs.CutStreamSpecialize

/-!
If every answer to P bounds an answer to Q, then the availability of P suffices to prove Q. The
direction from an admitted law uses rank one only. A proof of P is inserted by a cut of rank
two.
-/
namespace GCut.Syntax
open BoundedSearch

variable {r l t : ℕ} {P Q : ℕ → ℕ → Prop} {L : List (ℕ → ℕ → Prop)}

theorem Z.dominate_given (hr : 1 ≤ r) (hp : P ∈ L)
    (h : ∀ x b, P x b → ∃ y ≤ b, Q x y) :
    Z r 1 8 (law Q :: L.map (fun R => (law R).dual)) := by
  let want : Formula 1 := .ex (.atom (fun ρ => Q (ρ 1) (ρ 0)))
  let neg : Formula 2 := .all (.atom (fun ρ => ¬ P (ρ 1) (ρ 0)))
  let neg' : Formula 1 := .all (.atom (fun ρ => ¬ P (ρ 1) (ρ 0)))
  apply Z.all (A := want) (b := 7) (Δ := [want,.ex neg]) (.head _) (by decide)
  · apply List.cons_subset_cons
    intro B hB
    rw [List.mem_singleton.mp hB]
    exact .tail _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨P,hp,rfl⟩,rfl⟩)
  apply Z.ex (A := neg) (u := .var 0) (b := 6) (Δ := [neg',want])
    (.tail _ (.head _)) (by decide) (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  apply Z.all (A := unpaid P) (b := 5) (.head _) (by decide) _ (infer hr h)
  apply List.cons_subset_cons
  intro B hB
  rw [List.mem_singleton.mp hB]
  exact .tail _ (.head _)

theorem Z.dominate (hr : 2 ≤ r)
    (p : Z r t l (law P :: L.map (fun R => (law R).dual)))
    (h : ∀ x b, P x b → ∃ y ≤ b, Q x y) :
    Z r (max t 1) (max l 8+1) (law Q :: L.map (fun R => (law R).dual)) := by
  apply Z.cut hr (dual_law_rank P) (b := 8) (c := l) (by omega) (by omega)
    _ _ ((Z.dominate_given (by omega : 1 ≤ r) (List.mem_singleton_self P) h).term_mono
      (le_max_right t 1)) (p.term_mono (le_max_left t 1))
  · simp [List.cons_subset]
  · rw [Formula.dual_dual]
    exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Z.dominate_single (hr : 2 ≤ r) (p : Z r t l [law P])
    (h : ∀ x b, P x b → ∃ y ≤ b, Q x y) :
    Z r (max t 1) (max l 8+1) [law Q] :=
  Z.dominate (L := []) hr p h

#print axioms Z.dominate_given
#print axioms Z.dominate
#print axioms Z.dominate_single

end GCut.Syntax
