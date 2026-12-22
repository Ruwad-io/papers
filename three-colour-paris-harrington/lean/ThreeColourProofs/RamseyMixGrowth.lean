import ThreeColourProofs.RamseyMixTransfer
import ThreeColourProofs.PHExplicit

/-!
The weight is an explicit lower bound for the beginning of the block. Every binary obstruction
for these weights gives as many iterations of the level n−2 as there are blocks after the first
two. The recursion assumes nothing on the growth of the outer Ramsey numbers.
-/
namespace GPalette.Mix
open Finset DescentPH
noncomputable section
variable {n m t N c i j : ℕ} {g : Paint 2}

def weight (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2*m-2
  | i+2 => 2*(H (n-2))^[i] m

theorem iterate_step (hr : 2 ≤ n-2) (m i : ℕ) :
    m+i ≤ (H (n-2))^[i] m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have : (H (n-2))^[i] m < H (n-2) ((H (n-2))^[i] m) :=
      H_grow (by omega : 1 ≤ n-2) ((H (n-2))^[i] m)
    omega

theorem weight_mono (n m : ℕ) : Monotone (weight n m) := by
  apply monotone_nat_of_le_succ
  intro i
  match i with
  | 0 => exact Nat.zero_le _
  | 1 => simp [weight]
  | i+2 =>
    change 2*(H (n-2))^[i] m ≤ 2*(H (n-2))^[i+1] m
    rw [Function.iterate_succ_apply']
    exact Nat.mul_le_mul_left _ (H_ge ..)

theorem weight_index (hn : 10 ≤ n) (hm : n+1 ≤ m) (i : ℕ) :
    i ≤ weight n m i := by
  match i with
  | 0 => exact Nat.zero_le _
  | 1 => rw [weight]; omega
  | i+2 =>
    have := iterate_step (n := n) (by omega) m i
    rw [weight]; omega

theorem weighted_bad (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hg : Outer (weight n m) (t+2) m n g) :
    ¬PH 3 m n (B n ((H (n-2))^[t] m)) := by
  let P := fun i => B n ((H (n-2))^[i] m)
  apply transfer (by omega) hm (by omega : 0 < t+2) (fun i => zone (2*m-2) P i.val)
    _ _ _ hg
  · intro x hx
    obtain ⟨i,hi,hx'⟩ := zone_cover (P := P) (t := t) (2*m-2) hx
    exact ⟨⟨i,hi⟩,hx'⟩
  · rintro ⟨i,hi⟩
    match i with
    | 0 => exact ⟨parity,parity_bad (by omega) hm⟩
    | 1 => exact Fourteen.initial_source hn hm (early_endpoint (by omega) hm)
    | i+2 =>
      have hy := H_iterate_ge (n-2) i m
      change ∃ f, Bad m n (Ico (P i) (P (i+1))) f
      unfold P
      rw [Function.iterate_succ_apply']
      exact later_source (by omega) (hm.trans hy) (later_endpoint (by omega) (hm.trans hy))
  · rintro ⟨i,_⟩ x hx
    change weight n m i ≤ x
    match i with
    | 0 => exact Nat.zero_le _
    | 1 => exact (mem_Ico.mp hx).1
    | i+2 =>
      have he : P i ≤ x := (mem_Ico.mp hx).1
      unfold P B at he
      rw [weight]; omega

theorem weighted_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hg : Outer (weight n m) (t+2) m n g) (hc : 3 ≤ c) (h : PH c m n N) :
    (H (n-2))^[t] m < N := by
  apply lt_trans (B_gt (n := n) ((show 0 < m by omega).trans_le (H_iterate_ge ..)))
  exact lt_of_not_ge (fun hN => weighted_bad hn hm hg (ph_restrict (by omega) hN hc h))

theorem binary_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m) (hb : ¬PH 2 m n (t+2))
    (hc : 3 ≤ c) (h : PH c m n N) : (H (n-2))^[t] m < N := by
  obtain ⟨g,hg⟩ := outer_of_failure hb
  apply weighted_iterates hn hm (g := g) _ hc h
  rintro T ht hmT ⟨i,hi,hc⟩
  exact hg T ht hmT ⟨i,hi,(weight_index hn hm i).trans hc⟩

end
end GPalette.Mix
#print axioms GPalette.Mix.weighted_iterates
#print axioms GPalette.Mix.binary_iterates
