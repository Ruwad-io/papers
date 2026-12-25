import ThreeColourProofs.PaletteSources

/-!
Gluing the n−2 intervals bounds the Paris–Harrington witness. The two comparisons of fast-
growing functions and the constant threshold at the beginning are kept explicit. The proof also
holds for each prefix of the sequence of iterates.
-/
namespace GPalette
open Finset DescentPH
variable {n m t a x N M c q : ℕ} {P : ℕ → ℕ}

def zone (a : ℕ) (P : ℕ → ℕ) : ℕ → Nodes
  | 0 => Ico 0 a
  | 1 => Ico a (P 0)
  | j+2 => Ico (P j) (P (j+1))

theorem zone_cover (a : ℕ) (hx : x < P t) :
    ∃ i < t+2, x ∈ zone a P i := by
  induction t with
  | zero =>
    by_cases h : x < a
    · exact ⟨0,by omega,mem_Ico.mpr ⟨Nat.zero_le _,h⟩⟩
    · exact ⟨1,by omega,mem_Ico.mpr ⟨by omega,hx⟩⟩
  | succ t ih =>
    by_cases h : x < P t
    · obtain ⟨i,hi,hu⟩ := ih h
      exact ⟨i,by omega,hu⟩
    · exact ⟨t+2,by omega,mem_Ico.mpr ⟨by omega,hx⟩⟩

theorem glue_chain (hn : 6 ≤ n) (hm : n+1 ≤ m) (ht : t+4 ≤ n)
    (h₁ : ∃ f, Bad m n (Ico (2*m-2) (P 0)) f)
    (h₂ : ∀ i < t, ∃ f, Bad m n (Ico (P i) (P (i+1))) f) :
    ¬PH 3 m n (P t) := by
  apply glue_cover hn hm (k := t+2) (by omega) (by omega)
    (fun i => zone (2*m-2) P i.val)
  · intro x hx
    obtain ⟨i,hi,hx'⟩ := zone_cover (2*m-2) hx
    exact ⟨⟨i,hi⟩,hx'⟩
  · rintro ⟨i,hi⟩
    match i with
    | 0 => exact ⟨parity,parity_bad (by omega) hm⟩
    | 1 => exact h₁
    | j+2 => exact h₂ j (by omega)

theorem iterated_to (hn : 6 ≤ n) (hm : n+1 ≤ m) (ht : t+4 ≤ n)
    (hr : ramsey 3 4 4 + (n-4) ≤ 2*m-2) (h0 : B n m ≤ endPoint 2 1 (m/2))
    (hstep : ∀ y, m ≤ y → B n (H (n-2) y) ≤ endPoint (n-2) (y+2) y) :
    ¬PH 3 m n (B n ((H (n-2))^[t] m)) := by
  apply glue_chain (P := fun i => B n ((H (n-2))^[i] m)) hn hm ht
  · exact initial_source hn hm hr h0
  intro i _
  have hy := H_iterate_ge (n-2) i m
  rw [Function.iterate_succ_apply']
  exact later_source hn (hm.trans hy) (hstep _ hy)

theorem iterated (hn : 6 ≤ n) (hm : n+1 ≤ m)
    (hr : ramsey 3 4 4 + (n-4) ≤ 2*m-2) (h0 : B n m ≤ endPoint 2 1 (m/2))
    (hstep : ∀ y, m ≤ y → B n (H (n-2) y) ≤ endPoint (n-2) (y+2) y) :
    ¬PH 3 m n (B n ((H (n-2))^[n-2-2] m)) :=
  iterated_to hn hm (by omega) hr h0 hstep

theorem ph_restrict (hm : n ≤ m) (hN : N ≤ M) (hq : c ≤ q) (h : PH q m n N) :
    PH c m n M := by
  intro f
  obtain ⟨S,hs,hc,hl,i,hi⟩ := h (fun A => Fin.castLE hq (f A))
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq (hm.trans hc)
  refine ⟨S,hs.trans (range_mono hN),hc,hl,f U,?_⟩
  intro V hv hV
  exact Fin.castLE_injective hq ((hi V hv hV).trans (hi U hu hU).symm)

theorem witness_bound (hn : 6 ≤ n) (hm : n+1 ≤ m)
    (hr : ramsey 3 4 4 + (n-4) ≤ 2*m-2) (h0 : B n m ≤ endPoint 2 1 (m/2))
    (hstep : ∀ y, m ≤ y → B n (H (n-2) y) ≤ endPoint (n-2) (y+2) y)
    (hc : 3 ≤ c) (h : PH c m n N) :
    (H (n-2))^[n-2-2] m < B n ((H (n-2))^[n-2-2] m) ∧
    B n ((H (n-2))^[n-2-2] m) < N := by
  constructor
  · exact B_gt ((show 0 < m by omega).trans_le (H_iterate_ge _ _ _))
  · exact lt_of_not_ge (fun hN =>
      iterated hn hm hr h0 hstep (ph_restrict (by omega) hN hc h))

#print axioms glue_chain
#print axioms iterated_to
#print axioms iterated
#print axioms ph_restrict
#print axioms witness_bound

end GPalette
