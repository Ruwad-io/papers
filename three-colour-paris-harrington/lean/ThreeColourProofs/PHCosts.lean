import ThreeColourProofs.DescentPHMono
import ThreeColourProofs.PHThreshold
import Mathlib.Computability.Ackermann

/-! Primitive recursive changes of syntax are absorbed uniformly in every
    height at least two. This file reasons about numerical bounds. -/
namespace GPalette
open DescentPH

theorem ack_below (i x : ℕ) (hx : 1 ≤ x) : ack i x ≤ ff i x := by
  induction i generalizing x with
  | zero => rw [ack_zero, ff_zero]
  | succ i ih =>
    have step : ∀ j, ack (i+1) j ≤ (ff i)^[j+1] x := by
      intro j
      induction j with
      | zero => rw [ack_succ_zero]; exact (ih 1 le_rfl).trans (ff_mono i hx)
      | succ j hj =>
        rw [ack_succ_succ, Function.iterate_succ_apply']
        exact (ih _ (ack_pos _ _)).trans (ff_mono i hj)
    exact step x

theorem ff_pr {p : ℕ → ℕ} (hp : Nat.Primrec p) :
    ∃ k, ∀ x ≥ k, p x < ff (x+1) x := by
  obtain ⟨i,hi⟩ := exists_lt_ack_of_nat_primrec hp
  refine ⟨i+1, ?_⟩
  intro x hx
  exact ((hi x).trans_le (ack_below i x (by omega))).trans_le (ff_level (by omega) _)

theorem H_omega {r : ℕ} (hr : 2 ≤ r) (x : ℕ) : ff (x+1) x ≤ H r x := by
  obtain ⟨i,rfl⟩ : ∃ i, r = i+2 := ⟨r-2, by omega⟩
  unfold H
  rw [← tower_endPoint (i+1) (x+1) x (by omega)]
  exact tower_omega i (x+1) x (by omega)

theorem H_pr {p : ℕ → ℕ} (hp : Nat.Primrec p) :
    ∃ k, ∀ r ≥ 2, ∀ x ≥ k, p x < H r x := by
  obtain ⟨k,hk⟩ := ff_pr hp
  exact ⟨k,fun r hr x hx => (hk x hx).trans_le (H_omega hr x)⟩

end GPalette
#print axioms GPalette.ack_below
#print axioms GPalette.H_pr
