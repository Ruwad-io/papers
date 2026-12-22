import ThreeColourProofs.CutStreamExistence
import ThreeColourProofs.PHNormalized

/-!
The predicate of a question mentions no infinite iteration. A witness N must be the last entry
of a list of length j+2 whose entries are all bounded by N. The list is required to give the
first witness of each step.
-/
namespace GPalette.Stream
open Finset DescentPH
noncomputable section
open scoped Classical

variable {r j N m : ℕ}

def step (r m : ℕ) := Nat.find (available 3 m (r+2))

def Least (r m N : ℕ) : Prop :=
  PH 3 m (r+2) N ∧ ∀ x < N, ¬ PH 3 m (r+2) x

theorem least_step (r m : ℕ) : Least r m (step r m) :=
  ⟨Nat.find_spec (available 3 m (r+2)),fun _ hx => Nat.find_min _ hx⟩

theorem Least.unique (h : Least r m N) : N = step r m := by
  have hs := least_step r m
  exact le_antisymm (le_of_not_gt (fun hl => h.2 _ hl hs.1))
    (le_of_not_gt (fun hl => hs.2 _ hl h.1))

def z (r : ℕ) : ℕ → ℕ
  | 0 => r+3
  | j+1 => step r (z r j)

theorem z_step (r j : ℕ) : Least r (z r j) (z r (j+1)) :=
  least_step r (z r j)

theorem z_mono (r : ℕ) : Monotone (z r) := by
  apply monotone_nat_of_le_succ
  intro j
  obtain ⟨S,hS,hc,_⟩ := (z_step r j).1 (fun _ => 0)
  exact hc.trans ((card_le_card hS).trans_eq (card_range _))

theorem z_start (r j : ℕ) : r+3 ≤ z r j := z_mono r (Nat.zero_le _)

theorem z_gap (hr : 8 ≤ r) (j : ℕ) : H r (H r (z r j)) < z r (j+1) := by
  have hi := three_iterates (n := r+2) (m := z r j) (by omega)
    (z_start r j) le_rfl (z_step r j).1
  rw [Nat.add_sub_cancel] at hi
  have hm := iterates_mono (H_ge r) (z r j) (show 2 ≤ r+2-4 by omega)
  exact hm.trans_lt hi

theorem z_growth (hr : 8 ≤ r) (j : ℕ) : r+3+j ≤ z r j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h := (H_ge r _).trans_lt ((H_ge r _).trans_lt (z_gap hr j))
    omega

def question (r j N : ℕ) : Prop :=
  ∃ s : Fin (j+2) → Fin (N+1), (s 0).val = r+3 ∧ (s (Fin.last (j+1))).val = N ∧
    ∀ i (hi : i ≤ j), Least r (s ⟨i,by omega⟩).val (s ⟨i+1,by omega⟩).val

theorem answer (r j : ℕ) : question r j (z r (j+1)) := by
  let s : Fin (j+2) → Fin (z r (j+1)+1) := fun i =>
    ⟨z r i.val,Nat.lt_succ_of_le (z_mono r (show i.val ≤ j+1 by omega))⟩
  exact ⟨s,rfl,rfl,fun i _ => z_step r i⟩

theorem question_iff : question r j N ↔ N = z r (j+1) := by
  constructor
  · rintro ⟨s,h₀,hN,hs⟩
    have h (i : ℕ) (hi : i ≤ j+1) : (s ⟨i,by omega⟩).val = z r i := by
      induction i with
      | zero => exact h₀
      | succ i ih =>
        rw [z,(hs i (by omega)).unique,ih (by omega)]
    exact hN.symm.trans (h (j+1) le_rfl)
  · rintro rfl
    exact answer r j

end
#print axioms least_step
#print axioms z_gap
#print axioms z_growth
#print axioms answer
#print axioms question_iff
end GPalette.Stream
