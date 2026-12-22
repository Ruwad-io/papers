import ThreeColourProofs.RelBoundBudget

/-!
Rejection is limited by no external horizon. An abandoned universal formula gives a
counterexample bounded by g.run at the current budget. Calls may use the answers to previous
calls.
-/
namespace GCut.Rel
open DescentPH
noncomputable section

variable {h k m t : ℕ} {a : family (h+1) k} {g : Seed} {Γ Δ : Seq} {A : Form}

def Reject (g : Seed) : Form → ℕ → Prop
  | .atom P, _ => ¬ P
  | .ex f, m => ∀ w ≥ m, ∀ i ≤ w, Reject g (f i) (2*w)
  | .all f, m => ∀ w ≥ m, ∃ i ≤ g.run w, Reject g (f i) (2*w+i)

theorem Reject.later (H : Reject g A m) (ht : m ≤ t) : Reject g A t := by
  cases A with
  | atom _ => exact H
  | ex _ => exact fun w hw => H w (ht.trans hw)
  | all _ => exact fun w hw => H w (ht.trans hw)

def Sides (g : Seed) (m : ℕ) (Γ Δ : Seq) : Prop :=
  ∀ A ∈ Γ, A ∈ Δ ∨ Reject g A m

theorem Sides.later (H : Sides g m Γ Δ) (ht : m ≤ t) : Sides g t Γ Δ := by
  intro B hB
  exact (H B hB).imp_right (fun hr => hr.later ht)

theorem Sides.keep (H : Sides g m Γ Δ) (ht : m ≤ t) (A : Form) :
    Sides g t (insert A Γ) (insert A Δ) := by
  intro B hB
  rcases Set.mem_insert_iff.mp hB with rfl|hb
  · exact .inl (Set.mem_insert _ _)
  · exact (H.later ht _ hb).imp_left (Set.mem_insert_of_mem _)

theorem Sides.skip (H : Sides g m Γ Δ) (ht : m ≤ t) (hr : Reject g A t) :
    Sides g t (insert A Γ) Δ := by
  intro B hB
  rcases Set.mem_insert_iff.mp hB with rfl|hb
  · exact .inr hr
  · exact H.later ht B hb

theorem strategic (p : D 1 m a Γ) (hs : Simple Δ) (side : Sides g m Γ Δ) :
    Solved Δ (credit g a m) := by
  induction a using WellFoundedLT.induction generalizing m Γ Δ with
  | ind a ih =>
    have hm := p.lower
    have hu := credit_ge g a m
    cases p with
    | ax _ _ h hΓ =>
      exact .inl ⟨_,(side _ hΓ).resolve_right (fun n => n h),h⟩
    | rep _ _ hb dp =>
      exact (ih _ hb dp hs (side.later (by omega))).mono (credit_child g hm hb dp.norm_le)
    | @all m _ _ f _ _ he b hb dp =>
      have hl := (side _ he).resolve_left (fun H => by cases hs _ H)
      obtain ⟨i,hi,hr⟩ := hl m le_rfl
      have hv := credit_all hm (hb i) (dp i).norm_le hi
      exact (ih _ (hb i) (dp i) hs (side.skip (by omega) hr)).mono hv
    | @ex m x _ b _ f _ _ he hx hb dp =>
      have hv := credit_child g hm hb dp.norm_le
      rcases side _ he with hkeep|hdrop
      · cases hs _ hkeep with
        | ask q =>
          have H := ih _ hb dp (hs.add (.atom (q x))) (side.keep (by omega) _)
          rcases H.literal with h|h
          · exact .inr ⟨q,hkeep,x,hx.trans hu,h⟩
          · exact h.mono hv
      · exact (ih _ hb dp hs (side.skip (by omega) (hdrop m le_rfl x hx))).mono hv
    | @cut m r _ b c _ A _ _ hr hp hb hc dl dr =>
      have hl := credit_child g hm hb dl.norm_le
      have hR := credit_child g hm hc dr.norm_le
      have h₀ : r = 0 ∨ r = 1 := by omega
      rcases h₀ with rfl|rfl
      · cases hp with
        | atom P =>
          by_cases h : P
          · exact (ih _ hc (dr.erase_atom (not_not.mpr h)) hs (side.later (by omega))).mono hR
          · exact (ih _ hb (dl.erase_atom h) hs (side.later (by omega))).mono hl
      · obtain ⟨q,rfl⟩ := pos_one hp
        have h := ih _ hb dl (hs.add (.ask q)) (side.keep (by omega) _)
        rcases h.question with ⟨i,hit,hi⟩|H
        · have hv := credit_cut hm hb hc dl.norm_le dr.norm_le hit
          have hd : D 1 (2*m+i) c (insert (.atom (¬ q i)) Γ) :=
            D.inv (f := fun j => .atom (¬ q j)) dr i
          exact (ih _ hc (hd.erase_atom (not_not.mpr hi)) hs (side.later (by omega))).mono hv
        · exact H.mono hl

end
end GCut.Rel
#print axioms GCut.Rel.strategic
