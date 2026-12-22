import ThreeColourProofs.RamseyMixLift

/-!
The first index is given up alone. Then the weight at the entry of each class allows the whole
next group in it and pays for the j points removed. At arity two, parity treats the last two
groups at once. The number of groups is n.
-/
namespace GPalette.Mix
open Finset
noncomputable section
variable {n m t N c i j a b d L : ℕ} {S : Nodes} {w : ℕ → ℕ} {g : Paint 2}

theorem avoid_lift (hd : 3 ≤ d) (hw : Monotone w)
    (hroom : b-a ≤ 1 ∨ (b-a+j < w a ∧ 2*d+j ≤ w a))
    (h : Avoid w (j+1) (d-1) b L g) :
    Avoid w j d a L (liftBit b g) := by
  rintro S hs hc ⟨i,hi,hi'⟩ ⟨c,hh⟩
  have ha := hw (mem_Ico.mp (hs hi)).1
  have hcnt := sizes b S
  have hle := low_le (b := b) hs
  have hhg : 0 < (high b S).card := by omega
  have hlow : (low b S).card = 0 := by
    by_contra! hne
    by_cases hmany : d ≤ (high b S).card
    · exact no_many_late (by omega) hh (by omega) hmany
    exact no_many_early hd hh (by omega) hhg
  have htail : ∀ x ∈ S, b ≤ x := by
    intro x hx
    by_contra! hlt
    have := card_pos.mpr (show (low b S).Nonempty from ⟨x,mem_filter.mpr ⟨hx,hlt⟩⟩)
    omega
  have hn : S.Nonempty := ⟨i,hi⟩
  have he := card_erase_of_mem (S.max'_mem hn)
  have he' : S.erase (S.max' hn) ⊆ Ico b L := by
    intro x hx
    have hxS := (mem_erase.mp hx).2
    exact mem_Ico.mpr ⟨htail _ hxS,(mem_Ico.mp (hs hxS)).2⟩
  apply h _ he' (by omega) _ (tail_mono (by omega) hh hn htail)
  by_cases hix : i = S.max' hn
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.erase (S.max' hn)).card by omega)
    have hxi : x ≤ i := hix.symm ▸ S.le_max' x (mem_erase.mp hx).2
    exact ⟨x,hx,(hw hxi).trans (by omega)⟩
  exact ⟨i,mem_erase.mpr ⟨hix,hi⟩,by omega⟩

/-- Local conditions that suffice for each group. -/
theorem nested_avoid {q : ℕ → ℕ} (hw : Monotone w)
    (h₀ : q 1 - q 0 ≤ 1)
    (h₁ : ∀ i, 1 ≤ i → i < n → q (i+1)-q i+i < w (q i))
    (h₂ : ∀ i, 1 ≤ i → i < n → 2*(n-i)+i ≤ w (q i))
    (hn : 3 ≤ n) (hd : 2 ≤ d) (he : d+j = n) :
    ∃ g, Avoid w j d (q j) (q n) g := by
  induction d, hd using Nat.le_induction generalizing j with
  | base =>
    have hlow := h₁ j (by omega) (by omega)
    have hhigh := h₁ (j+1) (by omega) (by omega)
    rw [show j+1+1 = n by omega] at hhigh
    exact ⟨_,split_avoid (b := q (j+1)) (by omega) hw hlow (by omega)⟩
  | succ d hd ih =>
    obtain ⟨g,hg⟩ := ih (j := j+1) (by omega)
    refine ⟨_,avoid_lift (b := q (j+1)) (by omega) hw ?_ hg⟩
    by_cases hj : j = 0
    · subst j
      exact .inl h₀
    exact .inr ⟨h₁ j (by omega) (by omega),by have := h₂ j (by omega) (by omega); omega⟩

def boundary (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => m+4
  | i+3 => (H (n-2))^[boundary n m (i+2) - 2] m + 2

def jumps (n m : ℕ) : ℕ := (fun x => (H (n-2))^[x] m)^[n-2] (m+2)

theorem boundary_end (hn : 2 ≤ n) : boundary n m n = jumps n m + 2 := by
  have h : ∀ j, boundary n m (j+2) = (fun x => (H (n-2))^[x] m)^[j] (m+2) + 2 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [boundary,ih,Nat.add_sub_cancel,Function.iterate_succ_apply']
  have he := h (n-2)
  rw [Nat.sub_add_cancel hn] at he
  exact he

theorem boundary_ge (hn : 10 ≤ n) (hm : n+1 ≤ m) (i : ℕ) : i ≤ boundary n m i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    cases i with
    | zero => exact le_rfl
    | succ i =>
      cases i with
      | zero => rw [boundary]; omega
      | succ i =>
        change i+2 ≤ boundary n m (i+2) at ih
        have := iterate_step (n := n) (by omega) m (boundary n m (i+2)-2)
        rw [boundary]
        omega

theorem boundary_room (hn : 10 ≤ n) (hm : n+1 ≤ m) (hi : 1 ≤ i) (hi' : i < n) :
    boundary n m (i+1) - boundary n m i + i < weight n m (boundary n m i) := by
  have he := boundary_ge hn hm i
  have hw := weight_mono n m (show 1 ≤ boundary n m i by omega)
  rw [weight] at hw
  match i with
  | 0 => omega
  | 1 =>
    change m+4-1+1 < 2*m-2
    omega
  | i+2 =>
    obtain ⟨k,hk⟩ : ∃ k, boundary n m (i+2) = k+2 :=
      ⟨boundary n m (i+2)-2,by omega⟩
    rw [boundary,hk,Nat.add_sub_cancel,weight]
    have := H_iterate_ge (n-2) k m
    omega

theorem nested_outer (hn : 10 ≤ n) (hm : n+1 ≤ m) :
    ∃ g, Outer (weight n m) (jumps n m + 2) m n g := by
  obtain ⟨g,hg⟩ := nested_avoid (q := boundary n m) (j := 0)
    (weight_mono n m) (by rw [boundary,boundary]) (fun _ => boundary_room hn hm)
    (by
      intro i hi _
      have := weight_mono n m (hi.trans (boundary_ge hn hm i))
      rw [weight] at this
      omega) (by omega : 3 ≤ n) (by omega : 2 ≤ n) rfl
  rw [boundary_end (by omega),boundary] at hg
  refine ⟨g,?_⟩
  intro S hs hc he
  apply hg S _ (hm.trans hc) he
  exact fun _ hx => mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp (hs hx)⟩

theorem nested_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N) : (H (n-2))^[jumps n m] m < N := by
  obtain ⟨_,hg⟩ := nested_outer hn hm
  exact weighted_iterates hn hm hg hc h

end
end GPalette.Mix
#print axioms GPalette.Mix.avoid_lift
#print axioms GPalette.Mix.nested_avoid
#print axioms GPalette.Mix.nested_outer
#print axioms GPalette.Mix.nested_iterates
