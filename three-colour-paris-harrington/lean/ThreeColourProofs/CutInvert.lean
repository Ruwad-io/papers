import ThreeColourProofs.CutBase

/-!
The budget m+i suffices to replace a universal formula by its instance i, even if the formula
remains in the premise of its own rule. The case of a false atom gives erasure and weakening.
-/
namespace GCut
open DescentPH
variable {h k d m n s : ℕ} {a b c : family (h+1) k}
variable {Γ Δ : Seq} {A : Form} {f : ℕ → Form} {P : Prop}

variable {i : ℕ}

theorem insert_side (hΓ : Γ ⊆ insert A Δ) (B : Form) :
    insert B Γ ⊆ insert A (insert B Δ) := by
  rw [Set.insert_comm A B]
  exact Set.insert_subset_insert hΓ

inductive Removable (i : ℕ) (Δ : Seq) : Form → Prop
  | atom {P : Prop} (hp : ¬P) : Removable i Δ (.atom P)
  | all {f : ℕ → Form} (hi : f i ∈ Δ) : Removable i Δ (.all f)

theorem Removable.add (h : Removable i Δ A) (B : Form) :
    Removable i (insert B Δ) A := by
  cases h with
  | atom hp => exact .atom hp
  | all hi => exact .all (Set.mem_insert_of_mem _ hi)

theorem D.prune (dp : D d m a Γ) (hΓ : Γ ⊆ insert A Δ)
    (hA : Removable i Δ A) (hb : m+i ≤ n) : D d n a Δ := by
  induction dp generalizing n Δ with
  | ax hm ha hp h =>
    rcases Set.mem_insert_iff.mp (hΓ h) with e | h'
    · subst A
      cases hA with
      | atom hn => exact False.elim (hn hp)
    · exact .ax (by omega) (by omega) hp h'
  | rep hm ha ht _ ih =>
    exact .rep (by omega) (by omega) ht (ih hΓ hA (by omega))
  | ex hm ha he hx ht _ ih =>
    rcases Set.mem_insert_iff.mp (hΓ he) with e | h'
    · subst A
      cases hA
    · exact .ex (by omega) (by omega) h' (hx.trans (by omega)) ht
        (ih (insert_side hΓ _) (hA.add _) (by omega))
  | all hm ha he b ht _ ih =>
    rcases Set.mem_insert_iff.mp (hΓ he) with e | h'
    · subst A
      cases hA with
      | all hi =>
        have hs := Set.insert_subset (Set.mem_insert_of_mem _ hi) hΓ
        exact .rep (by omega) (by omega) (ht i) (ih i hs (.all hi) (by omega))
    · exact .all (by omega) (by omega) h' b ht
        (fun j => ih j (insert_side hΓ _) (hA.add _) (by omega))
  | cut hm ha hs hp hl hr _ _ ihl ihr =>
    exact .cut (by omega) (by omega) hs hp hl hr
      (ihl (insert_side hΓ _) (hA.add _) (by omega))
      (ihr (insert_side hΓ _) (hA.add _) (by omega))

theorem D.weak (dp : D d m a Γ) (hm : m ≤ n) (hs : Γ ⊆ Δ) : D d n a Δ :=
  dp.prune (i := 0) (hs.trans (Set.subset_insert (.atom False) Δ))
    (.atom (fun h => h)) (by omega)

theorem D.inv (dp : D d m a (insert (.all f) Γ)) (i : ℕ) :
    D d (m+i) a (insert (f i) Γ) :=
  dp.prune (Set.insert_subset_insert (Set.subset_insert _ _)) (.all (Set.mem_insert _ _)) le_rfl

theorem D.erase_atom (dp : D d m a (insert (.atom P) Γ)) (hp : ¬P) :
    D d m a Γ := dp.prune (i := 0) (Set.Subset.refl _) (.atom hp) le_rfl

#print axioms D.prune
#print axioms D.weak
#print axioms D.inv
#print axioms D.erase_atom

end GCut
