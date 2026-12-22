import ThreeColourProofs.PHBudget

/-! Witnesses for the rank-one calculus, including false side alternatives. -/
namespace GCut
open DescentPH
noncomputable section

variable {h k m t v : ℕ} {a b c : family (h+1) k} {Γ : Seq}

def ask (q : ℕ → Prop) : Form := Form.ex (fun i => .atom (q i))

inductive Plain : Form → Prop where
  | atom (P : Prop) : Plain (.atom P)
  | ask (q : ℕ → Prop) : Plain (ask q)

def Simple (Γ : Seq) : Prop := ∀ A ∈ Γ, Plain A

def Solved (Γ : Seq) (v : ℕ) : Prop :=
  (∃ P, Form.atom P ∈ Γ ∧ P) ∨ (∃ q, ask q ∈ Γ ∧ ∃ x ≤ v, q x)

theorem Solved.mono (S : Solved Γ t) (h : t ≤ v) : Solved Γ v := by
  rcases S with H|⟨q,hq,i,hi,ht⟩
  · exact .inl H
  · exact .inr ⟨q,hq,i,hi.trans h,ht⟩

theorem Simple.add (S : Simple Γ) {A : Form} (ha : Plain A) : Simple (insert A Γ) := by
  intro B hB
  rcases Set.mem_insert_iff.mp hB with rfl|hb
  · exact ha
  · exact S _ hb

theorem Solved.literal {P : Prop} (H : Solved (insert (.atom P) Γ) t) :
    P ∨ Solved Γ t := by
  rcases H with ⟨Q,hQ,h⟩|⟨q,hq,h⟩
  · rcases Set.mem_insert_iff.mp hQ with e|e
    · cases e
      exact .inl h
    · exact .inr (.inl ⟨Q,e,h⟩)
  · exact .inr (.inr ⟨q,(Set.mem_insert_iff.mp hq).resolve_left (by simp [ask]),h⟩)

theorem Solved.question {q : ℕ → Prop} (H : Solved (insert (ask q) Γ) t) :
    (∃ i ≤ t, q i) ∨ Solved Γ t := by
  rcases H with ⟨P,hP,h⟩|⟨p,hp,h⟩
  · exact .inr (.inl ⟨P,(Set.mem_insert_iff.mp hP).resolve_left (by simp [ask]),h⟩)
  · rcases Set.mem_insert_iff.mp hp with e|e
    · obtain ⟨i,hi,ht⟩ := h
      have hh := congrFun (Form.ex.inj e) i
      have he : p i = q i := Form.atom.inj hh
      exact .inl ⟨i,hi,he ▸ ht⟩
    · exact .inr (.inr ⟨p,e,h⟩)

theorem pos_one {A : Form} (hp : Pos 1 A) : ∃ q, A = ask q := by
  cases hp with
  | @ex _ f hf =>
    have H (i : ℕ) : ∃ P, f i = .atom P := by
      have h := hf i
      cases he : (f i).dual with
      | atom P =>
        exact ⟨¬P,by rw [← Form.dual_dual (f i),he]; rfl⟩
      | ex _ => rw [he] at h; cases h
      | all _ => rw [he] at h; cases h
    choose q hq using H
    exact ⟨q,congrArg Form.ex (funext hq)⟩

theorem D.solve (p : D 1 m a Γ) (s : Simple Γ) : Solved Γ (budget a m) := by
  induction a using WellFoundedLT.induction generalizing m Γ with
  | ind a ih =>
    cases p with
    | ax _ _ h hΓ => exact .inl ⟨_,hΓ,h⟩
    | rep hm _ hb dp => exact (ih _ hb dp s).mono (descend hm hb dp.norm_le)
    | all _ _ he => cases s _ he
    | @ex m x _ b _ f hm ha he hx hb dp =>
      cases s _ he with
      | ask q =>
        have H := ih _ hb dp (s.add (.atom (q x)))
        rcases H.literal with h|h
        · have hv : m ≤ budget a m :=
            (show m ≤ 4*m by omega).trans (fast_grow _ _).le
          exact .inr ⟨q,he,x,hx.trans hv,h⟩
        · exact h.mono (descend hm hb dp.norm_le)
    | @cut m r _ b c _ A hm ha hs hp hb hc dl dr =>
      have hl := descend hm hb dl.norm_le
      have hr := descend hm hc dr.norm_le
      have h₀ : r = 0 ∨ r = 1 := by omega
      rcases h₀ with rfl|rfl
      · cases hp with
        | atom P =>
          by_cases h : P
          · exact (ih _ hc (dr.erase_atom (not_not.mpr h)) s).mono hr
          · exact (ih _ hb (dl.erase_atom h) s).mono hl
      · obtain ⟨q,rfl⟩ := pos_one hp
        rcases (ih _ hb dl (s.add (.ask q))).question with ⟨i,hit,hi⟩|H
        · have hv := combine hm hb hc dl.norm_le dr.norm_le hit
          have hd : D 1 (2*m+i) c (insert (.atom (¬ q i)) Γ) :=
            D.inv (f := fun j => .atom (¬ q j)) dr i
          exact (ih _ hc (hd.erase_atom (not_not.mpr hi)) s).mono hv
        · exact H.mono hl

end
end GCut
#print axioms GCut.D.solve
