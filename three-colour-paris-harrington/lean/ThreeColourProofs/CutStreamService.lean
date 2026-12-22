import ThreeColourProofs.CutStreamChain
import ThreeColourProofs.CutStreamSpecialize

/-!
The witness may be given by a computation whose code bounds the last entry of the list. Any list
of true universal premises is allowed, with no charge for the number of premises.
-/
namespace GPalette.Stream
open GCut.Syntax DescentPH
noncomputable section

variable {r j p t l : ℕ} {P : ℕ → Prop} {L : List (ℕ → Prop)}

def Service (r j p : ℕ) : Prop :=
  ∃ (l t : ℕ) (P : ℕ → Prop) (L : List (ℕ → Prop)),
    l ≤ p ∧ t ≤ p ∧ (∀ i, P i → ∃ N ≤ i, question r j N) ∧
    (∀ Q ∈ L, ∀ i, ¬ Q i) ∧ Z r t l (goals P L)

theorem direct (h : Z r t l (goals (question r j) L)) (hL : ∀ Q ∈ L, ∀ i, ¬ Q i) :
    Service r j (max l t) :=
  ⟨l,t,question r j,L,le_max_left ..,le_max_right ..,fun i hi => ⟨i,le_rfl,hi⟩,hL,h⟩

theorem finite_service (r j : ℕ) : Service r j (z r (j+1)) :=
  ⟨1,z r (j+1),question r j,[],by have := z_start r (j+1); omega,le_rfl,
    fun i hi => ⟨i,le_rfl,hi⟩,by simp,Z.give_witness r (answer r j)⟩

theorem Service.project (h : Service r j p) : ZProof 3 (r+2) (z r j) p := by
  obtain ⟨l,t,P,L,hl,ht,hP,hL,hZ⟩ := h
  refine ⟨l,t,P,L,hl,ht,?_,hL,?_⟩
  · intro i hi
    obtain ⟨N,hN,hq⟩ := hP i hi
    rw [question_iff.mp hq] at hN
    exact ⟨_,hN,(z_step r j).1⟩
  · rwa [Nat.add_sub_cancel]

theorem Service.cost (h : Service r j p) (hr : 8 ≤ r) : v (r+2) (z r j) < p :=
  Z_explicit (by omega) (z_start r j) le_rfl h.project

theorem Service.high (h : Service r j p) (hr : 8 ≤ r) : H r (z r j) < p := by
  have hh := h.cost hr
  rw [v,Nat.add_sub_cancel] at hh
  exact lt_of_le_of_lt (iterates_mono (H_ge r) (z r j) (show 1 ≤ r+2-6 by omega)) hh

theorem primitive_cost {F : ℕ → ℕ} (hF : Nat.Primrec F) :
    ∃ k, ∀ r ≥ 8, ∀ j, k ≤ z r j → ∀ p, Service r j p → ∀ x ≤ z r j, F x < p := by
  obtain ⟨k,hk⟩ := early_input hF
  exact ⟨k,fun r hr j hj p h x hx => (hk r (by omega) _ hj x (by omega)).trans (h.high hr)⟩

theorem no_primitive_schedule (hr : 8 ≤ r) {F : ℕ → ℕ} (hF : Nat.Primrec F) :
    ¬ ∀ j, ∃ p ≤ F (z r j), Service r j p := by
  obtain ⟨k,hk⟩ := primitive_cost hF
  intro h
  obtain ⟨p,hp,hs⟩ := h k
  exact hp.not_gt (hk r hr k (by have := z_growth hr k; omega) p hs _ le_rfl)

theorem uniform_cost {J : ℕ → ℕ} (hJ : Envelope J) :
    ∃ r₀, ∀ r ≥ r₀, ∀ j p, Service r j p → ∀ x ≤ v (r+2) (z r j), J x < p := by
  obtain ⟨k,hk⟩ := Z_price (c := 3) le_rfl hJ
  exact ⟨k,fun r hr j p h => hk (r+2) (by omega) (z r j) (z_start r j) p h.project⟩

theorem no_law (hr : 8 ≤ r) (hL : ∀ Q ∈ L, ∀ i, ¬ Q i) :
    ¬ Z r t l (law (question r) :: L.map sentence) := by
  intro h
  let j := t+l+4
  have hc := (direct (h.specialize (by omega) j) hL).cost hr
  have hz := (z_growth hr j).trans (v_ge (r+2) (z r j))
  unfold j at hc hz
  omega

theorem use (r j d : ℕ) :
    Z d j 3 (grant (question r j) [question r]) :=
  Z.use_law d j (List.mem_singleton_self _)

end
#print axioms finite_service
#print axioms Service.cost
#print axioms primitive_cost
#print axioms no_primitive_schedule
#print axioms uniform_cost
#print axioms no_law
#print axioms use
end GPalette.Stream
