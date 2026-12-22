import ThreeColourProofs.PHGrade

/-! A synchronous process of discovery with arbitrary fan-in and arbitrary width.
Each admitted law has its own finite derivation from some earlier laws. -/
namespace GCut.Syntax
open DescentPH
noncomputable section

variable {r m b j l t : ℕ} {P Q : Rule} {L : List Rule} {A : Set Rule}

/-- The new state includes the old one and all conclusions obtainable
    within the local bounds. The state and the set of possible moves can be infinite. -/
def next (r b : ℕ) (A : Set Rule) : Set Rule :=
  {P | P ∈ A ∨ ∃ (L : List Rule) (l t : ℕ), l ≤ b ∧ t ≤ b ∧
    (∀ Q ∈ L, Q ∈ A) ∧ Z r t l (relative P L)}

def stages (r b : ℕ) (A : Set Rule) : ℕ → Set Rule
  | 0 => A
  | j+1 => next r b (stages r b A j)

theorem next_mono {B : Set Rule} (H : A ⊆ B) : next r b A ⊆ next r b B := by
  rintro P (h|⟨L,l,t,hl,ht,hL,p⟩)
  · exact .inl (H h)
  · exact .inr ⟨L,l,t,hl,ht,fun Q hQ => H (hL Q hQ),p⟩

theorem step_bound (hr : 2 ≤ r) (hm : 4 ≤ m) (hb : b ≤ m)
    (H : ∀ Q ∈ A, Grade r m Q) (h : P ∈ next r b A) : Grade r (m+1) P := by
  rcases h with ha|⟨L,l,t,hl,ht,hL,p⟩
  · exact (H P ha).mono hr (by omega) (by omega)
  · exact p.raise_grade hr hm (hl.trans hb) (ht.trans hb) (fun Q hQ => H Q (hL Q hQ))

theorem parallel_bound (hr : 2 ≤ r) (hm : 4 ≤ m) (hb : b ≤ m)
    (H : ∀ Q ∈ A, Grade r m Q) (h : P ∈ stages r b A j) :
    Grade r (m+j) P := by
  induction j generalizing P with
  | zero => exact H _ h
  | succ j ih =>
    rw [stages] at h
    exact step_bound (m := m+j) hr (by omega) (by omega) (fun _ ha => ih ha) h

/-- At each round the actual agent may keep any subset of feasible lemmas. -/
theorem policy_bound (hr : 2 ≤ r) (hm : 4 ≤ m) (hb : b ≤ m)
    (B : ℕ → Set Rule) (init : ∀ Q ∈ B 0, Grade r m Q)
    (step : ∀ i, B (i+1) ⊆ next r b (B i)) (h : P ∈ B j) : Grade r (m+j) P := by
  have H (i : ℕ) : B i ⊆ stages r b (B 0) i := by
    induction i with
    | zero => exact Set.Subset.refl _
    | succ i ih => exact (step i).trans (next_mono ih)
  exact parallel_bound hr hm hb init (H j h)

/-- The closure under finite uses of proofs with unrestricted individual budgets. -/
inductive Learned (r : ℕ) (A : Set Rule) : Rule → Prop
  | old {P : Rule} (h : P ∈ A) : Learned r A P
  | add {P : Rule} {L : List Rule} {t l : ℕ}
      (known : ∀ Q ∈ L, Learned r A Q) (p : Z r t l (relative P L)) :
      Learned r A P

theorem slow_list (hr : 2 ≤ r) (h : ∀ Q ∈ L, Slow r Q) (u : ℕ) :
    ∃ k ≥ 4, u ≤ k ∧ ∀ Q ∈ L, Grade r k Q := by
  induction L with
  | nil => exact ⟨u+4,by omega,by omega,by simp⟩
  | cons Q L ih =>
    obtain ⟨v,hv,hu,hL⟩ := ih (fun P hP => h P (List.mem_cons_of_mem _ hP))
    obtain ⟨w,hw,hQ⟩ := h Q (List.mem_cons_self ..)
    refine ⟨v+w,by omega,by omega,?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with rfl|hp
    · exact hQ.mono hr (by omega) (by omega)
    · exact (hL P hp).mono hr (by omega) (by omega)

theorem relative_closed (hr : 2 ≤ r) (h : ∀ Q ∈ L, Slow r Q)
    (p : Z r t l (relative P L)) : Slow r P := by
  obtain ⟨k,hk,hb,hL⟩ := slow_list hr h (t+l)
  exact ⟨k+1,by omega,p.raise_grade hr hk (by omega) (by omega) hL⟩

theorem closed_iff (hr : 2 ≤ r) :
    (∀ P, Learned r A P → Slow r P) ↔ (∀ P ∈ A, Slow r P) := by
  constructor
  · exact fun h P hp => h P (.old hp)
  · intro h P hp
    induction hp with
    | old ha => exact h _ ha
    | add _ p ih => exact relative_closed hr ih p

theorem no_gain_iff (hr : 2 ≤ r) :
    (∀ P L l t, (∀ Q ∈ L, Q ∈ A) → Z r t l (relative P L) → Slow r P) ↔
      (∀ P ∈ A, Slow r P) := by
  constructor
  · intro H P hp
    exact H P [P] 4 0 (by simpa) (Z.identity_law _ (List.mem_singleton_self P))
  · exact fun h _ _ _ _ hL p => relative_closed hr (fun Q hQ => h _ (hL Q hQ)) p

end
end GCut.Syntax
#print axioms GCut.Syntax.policy_bound
#print axioms GCut.Syntax.closed_iff
#print axioms GCut.Syntax.no_gain_iff
