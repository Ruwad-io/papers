import ThreeColourProofs.RamseyMixBase

/-!
Faces by deletion in the first double. The bit of the internal or transversal colour may depend
on the face. No coherence of the bits is needed for the separation.
-/
namespace GPalette.Mix
open Classical
noncomputable section
variable {L T V U : List ℕ} {a l c : ℕ} {b : Fin 2}

def AllDrops (l c : ℕ) (L : List ℕ) : Prop :=
  ∀ V, Drop L V → ∃ b, shade l b V = c

def Prev (l c : ℕ) (L : List ℕ) : Prop :=
  0 < l → ∃ b, shade (l-1) b L = c

theorem twice_first (hs : 5 ≤ T.sum) (hh : shade 1 b T = c)
    (ht : ∀ V, Drop T V → twice 0 V = c) : False := by
  by_cases hf : Flat T
  · obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
    have hL : Light V := .inl (hV.bound hf)
    have hc := ht V hV
    rw [twice,ite_eq_left rfl,ite_eq_left hL] at hc
    rw [shade_flat hf] at hh
    omega
  obtain ⟨V,hV,hv⟩ := drop_hard hf hs
  have hc := ht V hV
  rw [twice,ite_eq_left rfl,ite_eq_right hv] at hc
  obtain ⟨W,hW,hw⟩ : ∃ W, Drop T W ∧ Light W := by
    rcases shade_zero (b := b) (l := 1) (by omega) hf (hh.trans hc.symm) with h | ⟨W,hW,hw⟩
    · exact last_drop h hs
    · exact ⟨W,hW,.inl hw⟩
  have h := ht W hW
  rw [twice,ite_eq_left rfl,ite_eq_left hw] at h
  omega

theorem pair_tail (hs : T.sum = 2) (hf : ¬ Flat T) (hl : 0 < l) :
    shade l b T = 2 := by
  induction T generalizing l with
  | nil => simp at hs
  | cons a T ih =>
    rw [List.sum_cons] at hs
    match a with
    | 0 => exact ih (by omega) (fun h => hf (flat_cons (by omega) h)) hl
    | 1 => exact False.elim (hf (flat_cons le_rfl (flat_small (by omega))))
    | 2 =>
      change twice l T = 2
      rw [twice,ite_eq_right (by omega),ite_eq_left (by omega)]
    | a+3 => omega

theorem twice_internal (hs : 7 ≤ l+2+T.sum) (hl : 0 < l)
    (hh : shade (l+1) b T = c) (hp : twice (l-1) T = c)
    (ht : ∀ V, Drop T V → twice l V = c) : False := by
  by_cases h0 : T.sum = 0
  · rw [shade_flat (flat_small (by omega))] at hh
    rw [twice,ite_eq_right (by omega),ite_eq_left h0] at hp
    omega
  obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
  have hc := ht V hV
  have hv := hV.sum
  by_cases h1 : T.sum = 1
  · rw [twice,ite_eq_right (by omega),ite_eq_right h0,ite_eq_left h1] at hp
    rw [twice,ite_eq_right (by omega),ite_eq_left (by omega)] at hc
    omega
  by_cases h2 : T.sum = 2
  · rw [twice,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)] at hc
    by_cases hf : Flat T
    · rw [twice,ite_eq_right (by omega),ite_eq_right h0,ite_eq_right h1,
        ite_eq_left ⟨h2,hf⟩] at hp
      omega
    rw [pair_tail h2 hf (by omega)] at hh
    omega
  rw [twice,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at hc
  by_cases hle : l = 1
  · rw [ite_eq_right (by omega)] at hc
    rw [twice,ite_eq_left (by omega)] at hp
    have hL : Light T := by
      by_contra hn
      rw [ite_eq_right hn] at hp
      omega
    rcases hL with he | he
    · rw [shade_flat he] at hh
      omega
    rw [shade_last he (by omega)] at hh
    omega
  rw [twice,ite_eq_right (by omega),ite_eq_right h0,ite_eq_right h1,
    ite_eq_right (by omega)] at hp
  split at hc <;> omega

theorem double_impossible (hs : 7 ≤ l+2+T.sum)
    (h : AllDrops l c (2 :: T)) (hp : Prev l c (2 :: T)) : False := by
  obtain ⟨b,hb⟩ := h _ (.head 1 T)
  change shade (l+1) b T = c at hb
  have ht : ∀ V, Drop T V → twice l V = c := by
    intro V hV
    obtain ⟨_,hh⟩ := h _ (.tail 2 hV)
    exact hh
  by_cases hl : l = 0
  · subst l
    exact twice_first (by omega) hb ht
  obtain ⟨_,hh⟩ := hp (by omega)
  exact twice_internal hs (by omega) hb hh ht

end
end GPalette.Mix
