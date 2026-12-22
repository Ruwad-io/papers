import ThreeColourProofs.UniformRiseHalfPair

/-!
At height one, an induction whose premises are all axioms is already solved at the atomic level.
So the recursion by pairs can start at exponent zero.
-/
namespace GCut.Half
open DescentPH
noncomputable section

variable {d m n l k j x : ℕ} {Γ Δ : Seq} {A : Form} {f : ℕ → Form}

def TrueAtom (Γ : Seq) : Prop := ∃ P, P ∧ Form.atom P ∈ Γ

theorem at_zero (p : FinD d m l Γ) (hl : l < 1) : TrueAtom Γ := by
  cases p with
  | ax _ h he => exact ⟨_,h,he⟩
  | all _ _ _ ht _ => have := ht 0; omega
  | _ => omega

theorem TrueAtom.merge (h : TrueAtom (insert A Γ))
    (h' : TrueAtom (insert A.dual Δ)) (hs : Γ ⊆ Δ) : TrueAtom Δ := by
  obtain ⟨P,hP,h₁⟩ := h
  rcases Set.mem_insert_iff.mp h₁ with rfl|hΓ
  · obtain ⟨Q,hQ,h₂⟩ := h'
    rcases Set.mem_insert_iff.mp h₂ with he|hΔ
    · change Form.atom Q = Form.atom (¬P) at he
      exact False.elim ((Form.atom.inj he ▸ hQ : ¬P) hP)
    · exact ⟨Q,hQ,hΔ⟩
  · exact ⟨P,hP,hs hΓ⟩

theorem TrueAtom.iterate (base : TrueAtom (insert (f 0) Γ))
    (step : ∀ i < x, TrueAtom (insert (f i).dual (insert (f (i+1)) Γ))) :
    TrueAtom (insert (f x) Γ) := by
  induction x with
  | zero => exact base
  | succ x ih =>
    exact (ih (fun i hi => step i (by omega))).merge (step x (by omega)) (Set.subset_insert ..)

theorem TrueAtom.prove {e : family 0 k} (h : TrueAtom Γ)
    (hm : 4 ≤ m) (he : norm e ≤ m) (hn : n ≤ m) : D d m (copies e n) Γ := by
  obtain ⟨P,hP,hΓ⟩ := h
  exact .ax hm (copies_norm he (by omega) hn) hP hΓ

theorem first_odd (d : ℕ) (hk : 0 < k) : Odd d 2 0 hk := by
  intro m l Γ p hl _
  let e := ofNatK 0 hk
  have he : norm e = 0 := rfl
  have hm := p.lower
  have hs : norm (copies e 2) ≤ m := copies_norm (by omega) (by omega) (by omega)
  cases p with
  | ax _ h hΓ => exact .ax hm hs h hΓ
  | rep _ ht q => exact (at_zero q (by omega)).prove hm (Nat.zero_le _) (by omega)
  | ex _ h hx ht q =>
    exact .ex hm hs h hx (copies_lt e 1)
      ((at_zero q (by omega)).prove (by omega) (by omega) (by omega))
  | all _ h b ht q =>
    refine .all hm hs h (fun _ => copies e 1) (fun _ => copies_lt e 1) ?_
    intro i
    exact (at_zero (q i) (by have := ht i; omega)).prove (by omega) (by omega) (by omega)
  | cut _ _ _ hb hc p q =>
    exact ((at_zero p (by omega)).merge (at_zero q (by omega)) (Set.Subset.refl _)).prove
      hm (Nat.zero_le _) (by omega)
  | @ind _ s x _ _ _ f _ _ _ _ hx hb c hc p q =>
    have h := TrueAtom.iterate (f := f) (x := x) (at_zero p (by omega))
      (fun i hi => at_zero (q i hi) (by have := hc i hi; omega))
    rw [Set.insert_eq_of_mem hx] at h
    exact h.prove hm (Nat.zero_le _) (by omega)

theorem full_odd (d j : ℕ) (hj : j < k) : Odd d 2 j hj := by
  induction j with
  | zero => exact first_odd d hj
  | succ j ih =>
    intro m l Γ p hl hm
    exact odd (even (ih (by omega))) p hl hm

end
#print axioms first_odd
#print axioms full_odd
end GCut.Half
