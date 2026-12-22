import ThreeColourProofs.CutStreamService
import ThreeColourProofs.PHGrantThreshold

/-!
The service stays costly with an archive of arbitrary finite length. Each law is either
satisfied uniformly by small answers or already proved within the stated budgets. A law that
groups all previous results belongs to the first case.
-/
namespace GPalette.Stream
open GCut.Syntax DescentPH
noncomputable section

variable {r j p t l : ℕ} {P : ℕ → Prop} {L : List (ℕ → ℕ → Prop)}

def priceAt (r j : ℕ) := v (r+2) (z r j)

def Old (r j : ℕ) (Q : ℕ → ℕ → Prop) : Prop :=
  (∀ x, ∃ y ≤ priceAt r j, Q x y) ∨
    ∃ a < priceAt r j, ∃ b ≤ priceAt r j, Z r b a [law Q]

def history (r j i N : ℕ) : Prop := i < j → question r i N

theorem history_small (r j i : ℕ) : ∃ y ≤ z r j, history r j i y := by
  by_cases h : i < j
  · exact ⟨_,z_mono r h,fun _ => answer r i⟩
  · exact ⟨0,Nat.zero_le _,fun hi => False.elim (h hi)⟩

theorem history_old (r j : ℕ) : Old r j (history r j) := by
  left
  intro i
  obtain ⟨y,hy,h⟩ := history_small r j i
  exact ⟨y,hy.trans (v_ge ..),h⟩

theorem project_output (hP : ∀ i, P i → ∃ N ≤ i, question r j N)
    (i : ℕ) (hi : P i) : ∃ N ≤ i, PH 3 (z r j) (r+2) N := by
  obtain ⟨N,hN,hq⟩ := hP i hi
  rw [question_iff.mp hq] at hN
  exact ⟨_,hN,(z_step r j).1⟩

theorem missing (hr : 8 ≤ r) (hZ : Z r t l (grant P L))
    (hP : ∀ i, P i → ∃ N ≤ i, question r j N)
    (hl : l ≤ priceAt r j) (ht : t ≤ priceAt r j) :
    ∃ Q ∈ L, (∃ x ≤ rangeLimit r (priceAt r j),
      ∀ y ≤ replyLimit r (priceAt r j) x, ¬ Q x y) ∧
        ∀ a < priceAt r j, ∀ b ≤ priceAt r j, ¬ Z r b a [law Q] := by
  have hh := grant_gap (n := r+2) (by omega) (z_start r j) le_rfl
    (by simpa using hZ : Z (r+2-2) t l (grant P L)) hl ht (project_output hP)
  rwa [Nat.add_sub_cancel] at hh

theorem archive_cost (hr : 8 ≤ r) (hZ : Z r t l (grant P L))
    (hP : ∀ i, P i → ∃ N ≤ i, question r j N)
    (hL : ∀ Q ∈ L, Old r j Q) : priceAt r j < max l t := by
  exact archive_obstruction (n := r+2) (by omega) (z_start r j) le_rfl
    (by simpa using hZ : Z (r+2-2) t l (grant P L)) (project_output hP) (by simpa [Old,priceAt] using hL)

theorem history_cost (hr : 8 ≤ r)
    (h : Z r t l (grant (question r j) [history r j])) : priceAt r j < max l t :=
  archive_cost hr h (fun i hi => ⟨i,le_rfl,hi⟩) (by simpa using history_old r j)

theorem price_high (hr : 8 ≤ r) (j : ℕ) : H r (z r j) ≤ priceAt r j := by
  rw [priceAt,v,Nat.add_sub_cancel]
  exact iterates_mono (H_ge r) (z r j) (show 1 ≤ r+2-6 by omega)

theorem archive_uniform {J : ℕ → ℕ} (hJ : Envelope J) :
    ∃ r₀, ∀ r ≥ r₀, ∀ j t l P L, Z r t l (grant P L) →
      (∀ i, P i → ∃ N ≤ i, question r j N) → (∀ Q ∈ L, Old r j Q) → J (z r j) < max l t := by
  obtain ⟨k,hk⟩ := uniform_majorant hJ
  refine ⟨k+8,?_⟩
  intro r hr j t l P L hZ hP hL
  have hr' : 8 ≤ r := by omega
  have hx := hk r (by omega) (z r j) (by have := z_start r j; omega)
  exact (hx.trans_le (price_high hr' j)).trans (archive_cost hr' hZ hP hL)

theorem archive_fixed {F : ℕ → ℕ} (hF : Nat.Primrec F) :
    ∃ j₀, ∀ r ≥ 8, ∀ j ≥ j₀, ∀ t l P L, Z r t l (grant P L) →
      (∀ i, P i → ∃ N ≤ i, question r j N) → (∀ Q ∈ L, Old r j Q) → F (z r j) < max l t := by
  obtain ⟨k,hk⟩ := H_pr hF
  refine ⟨k,?_⟩
  intro r hr j hj t l P L hZ hP hL
  have hx := hk r (by omega) (z r j) (by have := z_growth hr j; omega)
  exact (hx.trans_le (price_high hr j)).trans (archive_cost hr hZ hP hL)

end
#print axioms history_old
#print axioms missing
#print axioms archive_cost
#print axioms history_cost
#print axioms archive_uniform
#print axioms archive_fixed
end GPalette.Stream
