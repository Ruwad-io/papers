import ThreeColourProofs.RamseyMixRec
import ThreeColourProofs.PHNormalized

/-!
The first successor of the level ω_r is x ↦ H_r^[x+1](x). The recursion on classes pays for n−1
iterations of this function and two steps of H_r for the extraction. The statements concern the
calculus Z with interpreted matrices, or a relation whose bound is explicit.
-/
namespace GPalette.Mix
open DescentPH
noncomputable section
variable {n m c p N x y k : ℕ}

def nextLevel (n x : ℕ) := (H (n-2))^[x+1] x

def priceFloor (n m : ℕ) := (nextLevel n)^[n-1] m

theorem next_ge (n m k : ℕ) : m ≤ (nextLevel n)^[k] m := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (H_iterate_ge ..)

theorem jump_covers (hn : 10 ≤ n) (m : ℕ) (h : 2*x+3 ≤ y) :
    H (n-2) (H (n-2) (nextLevel n x)) ≤ (H (n-2))^[y] m := by
  have hr : 2 ≤ n-2 := by omega
  have hmono := (H_strict hr).monotone
  calc
    _ ≤ H (n-2) (H (n-2) ((H (n-2))^[x+1] ((H (n-2))^[x] m))) :=
      hmono (hmono (hmono.iterate _ ((Nat.le_add_left _ _).trans (iterate_step hr m x))))
    _ = (H (n-2))^[x+1+x+1+1] m := by
      rw [← Function.iterate_add_apply,Function.iterate_succ_apply' _ (x+1+x+1),
        Function.iterate_succ_apply' _ (x+1+x)]
    _ ≤ _ := iterates_mono (H_ge _) _ (by omega)

theorem jump_margin (hn : 10 ≤ n) (hm : n+1 ≤ m) (k : ℕ) :
    2*((nextLevel n)^[k+1] m)+3 ≤ (fun x => (H (n-2))^[x] m)^[k+1] (m+2) := by
  have hr : 2 ≤ n-2 := by omega
  have big : ∀ i, 2*((nextLevel n)^[i] m)+3 ≤ H (n-2) ((nextLevel n)^[i] m) := by
    intro i
    have := next_ge n m i
    exact le_trans (by omega) (four_times hr (by omega))
  induction k with
  | zero =>
    change 2*nextLevel n m+3 ≤ (H (n-2))^[m+2] m
    rw [Function.iterate_succ_apply']
    exact big 1
  | succ k ih =>
    have hh := jump_covers hn m ih
    rw [Function.iterate_succ_apply' (fun x => (H (n-2))^[x] m)]
    apply (big (k+1+1)).trans
    rw [Function.iterate_succ_apply' (nextLevel n)]
    exact (H_ge ..).trans hh

theorem jump_gap (hn : 10 ≤ n) (hm : n+1 ≤ m) :
    H (n-2) (H (n-2) (priceFloor n m)) ≤ (H (n-2))^[jumps n m] m := by
  have hi := jump_margin hn hm (n-3)
  rw [show n-3+1 = n-2 by omega] at hi
  rw [priceFloor,show n-1 = n-2+1 by omega,Function.iterate_succ_apply']
  exact jump_covers hn m hi

theorem next_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N) : H (n-2) (H (n-2) (priceFloor n m)) < N :=
  (jump_gap hn hm).trans_lt (nested_iterates hn hm hc h)

theorem Z_next (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (h : ZProof c n m p) : priceFloor n m < p := by
  by_contra! hsmall
  have hv : m ≤ priceFloor n m := next_ge ..
  obtain ⟨N,hN,hcst⟩ := Z_cap h (by omega) (by omega : 4 ≤ priceFloor n m) hsmall
  exact (next_iterates hn hm hc hN).not_ge (hcst.trans
    ((H_strict (by omega : 2 ≤ n-2)).monotone (four_times (by omega) (by omega))))

theorem next_price {P : ℕ → ℕ → ℕ → Prop} {J : ℕ → ℕ}
    (hc : 3 ≤ c) (hP : Extracts c P) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, P n m p → ∀ u ≤ priceFloor n m, J u < p := by
  obtain ⟨q,hq,hw⟩ := hP
  obtain ⟨k,hk⟩ := absorb hJ hq
  refine ⟨k+10,?_⟩
  intro n hn m hm p h u hu
  have hv : m ≤ priceFloor n m := next_ge ..
  obtain ⟨w,hy,hJw,hqw⟩ := hk (n-2) (by omega) (priceFloor n m) (by omega) u hu
  by_contra! hsmall
  obtain ⟨N,hN,hcost⟩ := hw n m p w (by omega) hm (hv.trans hy) (hsmall.trans hJw) h
  have hhigh := next_iterates (by omega) hm hc hN
  exact (H_strict (by omega : 2 ≤ n-2) hqw).not_ge (hhigh.le.trans hcost)

theorem Z_next_price {J : ℕ → ℕ} (hc : 3 ≤ c) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, ZProof c n m p →
      ∀ u ≤ priceFloor n m, J u < p :=
  next_price hc (Z_extracts c) hJ

end
end GPalette.Mix
#print axioms GPalette.Mix.next_iterates
#print axioms GPalette.Mix.Z_next
#print axioms GPalette.Mix.next_price
#print axioms GPalette.Mix.Z_next_price
