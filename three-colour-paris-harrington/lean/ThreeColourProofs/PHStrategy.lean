import ThreeColourProofs.PHGrantBudget

/-! Side formulas are dismissed by a strategy on a finite range of positions. -/
namespace GCut
open DescentPH
noncomputable section

variable {h k m t v s : ℕ} {a b c g : family (h+1) k} {Γ Δ : Seq} {A : Form}

def Reject (g : family (h+1) k) (s : ℕ) : Form → ℕ → Prop
  | .atom P, _ => ¬P
  | .ex f, m => ∀ w ≥ m, w ≤ s → ∀ i ≤ w, Reject g s (f i) (2*w)
  | .all f, m => ∀ w ≥ m, w ≤ s → ∃ i ≤ fast g (8*w), Reject g s (f i) (2*w+i)

theorem Reject.later (H : Reject g s A m) (ht : m ≤ t) : Reject g s A t := by
  cases A with
  | atom _ => exact H
  | ex _ => exact fun w hw => H w (ht.trans hw)
  | all _ => exact fun w hw => H w (ht.trans hw)

/-- Every formula in Γ is either retained in Δ or has a refuting strategy. -/
def Sides (g : family (h+1) k) (s m : ℕ) (Γ Δ : Seq) : Prop :=
  ∀ A ∈ Γ, A ∈ Δ ∨ Reject g s A m

theorem Sides.later (H : Sides g s m Γ Δ) (ht : m ≤ t) : Sides g s t Γ Δ := by
  intro B hB
  exact (H B hB).imp_right (fun hr => hr.later ht)

theorem Sides.keep (H : Sides g s m Γ Δ) (ht : m ≤ t) (A : Form) :
    Sides g s t (insert A Γ) (insert A Δ) := by
  intro B hB
  rcases Set.mem_insert_iff.mp hB with rfl|hb
  · exact .inl (Set.mem_insert _ _)
  · exact (H.later ht _ hb).imp_left (Set.mem_insert_of_mem _)

theorem Sides.skip (H : Sides g s m Γ Δ) (ht : m ≤ t) (hr : Reject g s A t) :
    Sides g s t (insert A Γ) Δ := by
  intro B hB
  rcases Set.mem_insert_iff.mp hB with rfl|hb
  · exact .inr hr
  · exact H.later ht B hb

theorem D.strategic (p : D 1 m a Γ) (hs : Simple Δ) (hg : norm g ≤ m)
    (bound : credit g a m ≤ s) (side : Sides g s m Γ Δ) :
    Solved Δ (credit g a m) := by
  induction a using WellFoundedLT.induction generalizing m Γ Δ with
  | ind a ih =>
    have hm := p.lower
    have hu := credit_ge g a m
    have hms := hu.trans bound
    cases p with
    | ax _ _ h hΓ =>
      exact .inl ⟨_,(side _ hΓ).resolve_right (fun n => n h),h⟩
    | rep _ _ hb dp =>
      have hv := credit_child hm hg hb dp.norm_le
      exact (ih _ hb dp hs (by omega) (hv.trans bound) (side.later (by omega))).mono hv
    | @all m _ _ f _ _ he b hb dp =>
      have hl := (side _ he).resolve_left (fun H => by cases hs _ H)
      obtain ⟨i,hi,hr⟩ := hl m le_rfl hms
      have hv := credit_all hm hg (hb i) (dp i).norm_le hi
      exact (ih _ (hb i) (dp i) hs (by omega) (hv.trans bound)
        (side.skip (by omega) hr)).mono hv
    | @ex m x _ b _ f _ _ he hx hb dp =>
      have hv := credit_child hm hg hb dp.norm_le
      rcases side _ he with hkeep|hdrop
      · cases hs _ hkeep with
        | ask q =>
          have H := ih _ hb dp (hs.add (.atom (q x))) (by omega) (hv.trans bound)
            (side.keep (by omega) _)
          rcases H.literal with h|h
          · exact .inr ⟨q,hkeep,x,hx.trans hu,h⟩
          · exact h.mono hv
      · exact (ih _ hb dp hs (by omega) (hv.trans bound)
          (side.skip (by omega) (hdrop m le_rfl hms x hx))).mono hv
    | @cut m r _ b c _ A _ _ hr hp hb hc dl dr =>
      have hl := credit_child hm hg hb dl.norm_le
      have hR := credit_child hm hg hc dr.norm_le
      have h₀ : r = 0 ∨ r = 1 := by omega
      rcases h₀ with rfl|rfl
      · cases hp with
        | atom P =>
          by_cases h : P
          · exact (ih _ hc (dr.erase_atom (not_not.mpr h)) hs (by omega)
              (hR.trans bound) (side.later (by omega))).mono hR
          · exact (ih _ hb (dl.erase_atom h) hs (by omega)
              (hl.trans bound) (side.later (by omega))).mono hl
      · obtain ⟨q,rfl⟩ := pos_one hp
        have h := ih _ hb dl (hs.add (.ask q)) (by omega)
          (hl.trans bound) (side.keep (by omega) _)
        rcases h.question with ⟨i,hit,hi⟩|H
        · have hv := credit_cut hm hg hb hc dl.norm_le dr.norm_le hit
          have hd : D 1 (2*m+i) c (insert (.atom (¬ q i)) Γ) :=
            D.inv (f := fun j => .atom (¬ q j)) dr i
          exact (ih _ hc (hd.erase_atom (not_not.mpr hi)) hs (by omega)
            (hv.trans bound) (side.later (by omega))).mono hv
        · exact H.mono hl

end
end GCut
#print axioms GCut.D.strategic
