import ThreeColourProofs.RamseyMixDouble

/-!
The first repeated block contains at least three elements. It suffices to compare a deletion in
this block, in the tail and, if there is one, in an earlier singleton. There is no bound on the
number of blocks.
-/
namespace GPalette.Mix
open Classical
noncomputable section
variable {L T V U : List ℕ} {a l c : ℕ} {b b' b'' : Fin 2}

theorem several_first (hs : 7 ≤ a+3+T.sum) (ht : 0 < T.sum)
    (hh : shade 0 b ((a+2) :: T) = c) (hd : Drop T V)
    (hv : several 0 a V b' = c) : False := by
  have he := hd.sum
  cases a with
  | zero =>
    change twice 0 T = c at hh
    rw [twice,ite_eq_left rfl] at hh
    rw [several,ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega)] at hv
    split at hh <;> omega
  | succ a =>
    change several 0 a T b = c at hh
    rw [several,ite_eq_left rfl,ite_eq_right (by omega)] at hh
    rw [several,ite_eq_left rfl] at hv
    split_ifs at hh hv <;> omega

theorem several_last (hs : 7 ≤ l+(a+3)+T.sum) (hl : 0 < l) (ht : T.sum = 0)
    (hh : shade l b ((a+2) :: T) = c) (hp : several (l-1) a T b' = c) : False := by
  cases a with
  | zero =>
    change twice l T = c at hh
    rw [twice,ite_eq_right (by omega),ite_eq_left ht] at hh
    rw [several,ite_eq_right (by omega),ite_eq_left ⟨rfl,ht⟩] at hp
    omega
  | succ a =>
    change several l a T b = c at hh
    rw [several,ite_eq_right (by omega)] at hh
    rw [several] at hp
    split_ifs at hh hp <;> first | omega | simp_all

theorem several_internal (hl : 0 < l) (ht : 0 < T.sum)
    (hh : shade l b ((a+2) :: T) = c) (hp : several (l-1) a T b' = c)
    (hd : Drop T V) (hv : several l a V b'' = c) : False := by
  have he := hd.sum
  by_cases hs : T.sum ≤ 2
  · rw [several,ite_eq_right (by omega)] at hv
    cases a with
    | zero =>
      change twice l T = c at hh
      rw [twice,ite_eq_right (by omega),ite_eq_right (by omega)] at hh
      split_ifs at hh hv <;> omega
    | succ a =>
      change several l a T b = c at hh
      rw [several,ite_eq_right (by omega),ite_eq_right (by omega)] at hh
      split_ifs at hh hv <;> omega
  have hc : 1 + l%2 = c := by
    cases a with
    | zero =>
      change twice l T = c at hh
      rw [twice,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega)] at hh
      exact hh
    | succ a =>
      change several l a T b = c at hh
      rw [several,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at hh
      exact hh
  rw [several] at hp
  split_ifs at hp <;> omega

theorem several_impossible (hs : 7 ≤ l+(a+3)+T.sum) (hm : a+3 < l+(a+3)+T.sum)
    (h : AllDrops l c ((a+3) :: T)) (hp : Prev l c ((a+3) :: T)) : False := by
  obtain ⟨b,hb⟩ := h _ (.head (a+2) T)
  by_cases hl : l = 0
  · subst l
    obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
    obtain ⟨b',hb'⟩ := h _ (.tail (a+3) hV)
    exact several_first (by omega) (by omega) hb hV (b' := b') hb'
  obtain ⟨b',hb'⟩ := hp (by omega)
  change several (l-1) a T b' = c at hb'
  by_cases ht : T.sum = 0
  · exact several_last hs (by omega) ht hb hb'
  obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
  obtain ⟨b'',hb''⟩ := h _ (.tail (a+3) hV)
  exact several_internal (by omega) (by omega) hb hb' hV (b'' := b'') hb''

theorem force_flat (hs : 7 ≤ l+L.sum) (hm : ∀ a ∈ L, a < l+L.sum)
    (h : AllDrops l c L) (hp : Prev l c L) : Flat L := by
  induction L generalizing l with
  | nil => simp [Flat]
  | cons a T ih =>
    rw [List.sum_cons] at hs
    simp only [List.sum_cons,List.forall_mem_cons] at hm
    match a with
    | 0 =>
      exact flat_cons (by omega) (ih (l := l) (by omega)
        (fun a ha => by have := hm.2 a ha; omega)
        (fun V hd => h (0 :: V) (.tail 0 hd)) (fun hl => hp hl))
    | 1 =>
      apply flat_cons le_rfl
      apply ih (l := l+1) (by omega) (fun a ha => by have := hm.2 a ha; omega)
        (fun V hd => h (1 :: V) (.tail 1 hd))
      intro _
      rw [Nat.add_sub_cancel]
      exact h (0 :: T) (.head 0 T)
    | 2 => exact False.elim (double_impossible (by omega) h hp)
    | a+3 => exact False.elim (several_impossible (by omega) (by omega) h hp)

theorem pure_or_flat {n : ℕ} (hn : 6 ≤ n) (hs : L.sum = n+1)
    (h : AllDrops 0 c L) : n+1 ∈ L ∨ Flat L := by
  by_cases hm : n+1 ∈ L
  · exact .inl hm
  refine .inr (force_flat (by omega) ?_ h (by simp [Prev]))
  intro a ha
  have he := mem_le_sum ha
  have hne : a ≠ n+1 := fun e => hm (e ▸ ha)
  omega

end
end GPalette.Mix
#print axioms GPalette.Mix.pure_or_flat
