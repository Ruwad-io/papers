import ThreeColourProofs.CutInvert
import ThreeColourProofs.PHNatural

/-!
Reduction of an existential cut of rank d+1 on two derivations that already have rank d. The
output budget is the sum of the two budgets. The output ordinal is the natural sum of the two
heights.
-/
namespace GCut
open DescentPH
variable {h k d m n s : ℕ} {a b c : family (h+1) k}
variable {Γ Δ : Seq} {A : Form} {f : ℕ → Form} {P : Prop}

theorem D.add_side (dp : D d m a (insert A Γ)) (B : Form) :
    D d m a (insert A (insert B Γ)) :=
  dp.weak le_rfl (Set.insert_subset_insert (Set.subset_insert _ _))

theorem D.reduce_ex (hf : ∀ i, Pos d (f i).dual) (dl : D d m a Γ)
    (hs : Γ ⊆ insert (.ex f) Δ)
    (dr : D d n b (insert (.all (fun i => (f i).dual)) Δ)) :
    D d (m+n) (natural a b) Δ := by
  have hn := dr.norm_le
  induction dl generalizing Δ with
  | ax hm ha hp h =>
    have h' := (Set.mem_insert_iff.mp (hs h)).resolve_left (by simp)
    exact .ax (by omega) ((natural_norm _ _).trans (Nat.add_le_add ha hn)) hp h'
  | rep hm ha ht _ ih =>
    exact .rep (by omega) ((natural_norm _ _).trans (Nat.add_le_add ha hn))
      (natural_left ht _) ((ih hs dr).weak (by omega) (Set.Subset.refl _))
  | @ex m x a a' Γ g hm ha he hx ht _ ih =>
    have ho := (natural_norm _ _).trans (Nat.add_le_add ha hn)
    have hlt := natural_left ht b
    have hh : D d (2*(m+n)) (natural a' b) (insert (g x) Δ) :=
      (ih (insert_side hs _) (dr.add_side _)).weak (by omega) (Set.Subset.refl _)
    rcases Set.mem_insert_iff.mp (hs he) with e | e
    · have hgf := Form.ex.inj e
      subst g
      have hb : b < natural a b := (natural_ge_right a' b).trans_lt hlt
      refine .cut (by omega) ho le_rfl (hf x) hb hlt ?_ ?_
      · exact (dr.inv x).weak (by omega) (Set.Subset.refl _)
      · rw [Form.dual_dual]
        exact hh
    · exact .ex (by omega) ho e (hx.trans (by omega)) hlt hh
  | all hm ha he a' ht _ ih =>
    have h' := (Set.mem_insert_iff.mp (hs he)).resolve_left (by simp)
    refine .all (by omega) ((natural_norm _ _).trans (Nat.add_le_add ha hn))
      h' (fun i => natural (a' i) b) (fun i => natural_left (ht i) _) ?_
    intro i
    exact (ih i (insert_side hs _) (dr.add_side _)).weak (by omega) (Set.Subset.refl _)
  | cut hm ha hsd hp hl hr _ _ ihl ihr =>
    refine .cut (by omega) ((natural_norm _ _).trans (Nat.add_le_add ha hn)) hsd hp
      (natural_left hl _) (natural_left hr _) ?_ ?_
    · exact (ihl (insert_side hs _) (dr.add_side _)).weak (by omega) (Set.Subset.refl _)
    · exact (ihr (insert_side hs _) (dr.add_side _)).weak (by omega) (Set.Subset.refl _)

theorem D.reduce (hA : Pos (d+1) A) (dl : D d m a (insert A Γ))
    (dr : D d n b (insert A.dual Γ)) : D d (m+n) (natural a b) Γ := by
  cases hA with
  | ex hf => exact reduce_ex hf dl (Set.Subset.refl _) dr

#print axioms D.reduce_ex
#print axioms D.reduce

end GCut
