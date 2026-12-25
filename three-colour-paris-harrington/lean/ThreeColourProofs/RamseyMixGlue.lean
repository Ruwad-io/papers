import ThreeColourProofs.RamseyMixTriple
import ThreeColourProofs.PaletteGlue

/-!
The outer colouring is used only on transversals. The separation criterion assumes nothing on it
or on the local colours.
-/
namespace GPalette.Mix
open Finset Classical
noncomputable section
variable {k n : ℕ} {S A : Nodes} {p : ℕ → Fin k} {f : Fin k → Paint 2}
  {c : Fin 3} {g : Paint 2} {L : List ℕ}

def tag (p : ℕ → Fin k) (x : ℕ) := (p x).val

theorem flat_iff : Flat (counts p S) ↔ Set.InjOn (tag p) S := by
  constructor
  · intro h x hx y hy he
    have hh := h (amount p S (p x)) (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)
    exact card_le_one.mp hh x (mem_filter.mpr ⟨hx,rfl⟩) y
      (mem_filter.mpr ⟨hy,(Fin.ext he).symm⟩)
  · intro h a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hxi⟩ := mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := mem_filter.mp hy
    exact h hx hy (congrArg Fin.val (hxi.trans hyi.symm))

theorem shade_pure (hn : 3 ≤ n) (hm : n ∈ L) (hs : L.sum = n) (b : Fin 2) :
    shade 0 b L = b.val := by
  induction L with
  | nil => simp at hm
  | cons a T ih =>
    rw [List.sum_cons] at hs
    rcases List.mem_cons.mp hm with ha | ha
    · subst a
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hn
      rw [hu,Nat.add_comm 3 u,shade,several,ite_eq_left rfl,ite_eq_left (by omega)]
    have := mem_le_sum ha
    rw [show a = 0 by omega,shade]
    exact ih ha (by omega)

def bit (p : ℕ → Fin k) (f : Fin k → Paint 2) (g : Paint 2) (A : Nodes) : Fin 2 :=
  if Flat (counts p A) then g (A.image (tag p)) else localBit p f A

def paint (p : ℕ → Fin k) (f : Fin k → Paint 2) (g : Paint 2) (A : Nodes) : Fin 3 :=
  ⟨shade 0 (bit p f g A) (counts p A),shade_lt ..⟩

theorem paint_pure {i : Fin k} (h : ∀ x ∈ A, p x = i) (ha : 3 ≤ A.card) :
    (paint p f g A).val = (f i A).val := by
  have hh := counts_full.mpr ⟨i,h⟩
  have hf : ¬ Flat (counts p A) := fun j => by have := j _ hh; omega
  have hn : A.Nonempty := card_pos.mp (by omega)
  change shade 0 (bit p f g A) (counts p A) = (f i A).val
  rw [shade_pure ha hh (counts_sum p A),bit,ite_eq_right hf,localBit,dite_eq_left hn,
    h _ (A.min'_mem hn)]

theorem paint_flat (hi : Set.InjOn (tag p) A) :
    (paint p f g A).val = (g (A.image (tag p))).val := by
  change shade 0 (bit p f g A) (counts p A) = (g (A.image (tag p))).val
  rw [shade_flat (flat_iff.mpr hi),bit,ite_eq_left (flat_iff.mpr hi)]

theorem classify_face (hn : 6 ≤ n) (hs : S.card = n+1)
    (h : Mono n (paint p f g) S c) :
    (∃ i, ∀ x ∈ S, p x = i) ∨ Set.InjOn (tag p) S := by
  rw [← flat_iff,← counts_full,hs]
  apply pure_or_flat (c := c.val) hn ((counts_sum p S).trans hs)
  intro V hV
  obtain ⟨x,hx,rfl⟩ := counts_drop hV
  have hc : (S.erase x).card = n := by rw [card_erase_of_mem hx,hs]; omega
  exact ⟨_,congrArg Fin.val (h (S.erase x) (erase_subset _ _) hc)⟩

theorem classify (hn : 6 ≤ n) (hs : n+1 ≤ S.card)
    (h : Mono n (paint p f g) S c) :
    (∃ i, ∀ x ∈ S, p x = i) ∨ Set.InjOn (tag p) S := by
  by_cases hi : Set.InjOn (tag p) S
  · exact .inr hi
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨x,hx,y,hy,he,hne⟩ := hi
  refine .inl ⟨p x,?_⟩
  intro z hz
  have ht : ({z,x,y} : Nodes) ⊆ S := insert_subset hz (insert_subset hx
    (singleton_subset_iff.mpr hy))
  have hc : ({z,x,y} : Nodes).card ≤ n+1 := by
    have hh := card_insert_le z ({x,y} : Nodes)
    rw [card_pair hne] at hh
    omega
  obtain ⟨U,hu,hU,hcU⟩ := exists_subsuperset_card_eq ht hc hs
  have hh : Mono n (paint p f g) U c := fun A ha => h A (ha.trans hU)
  rcases classify_face hn hcU hh with ⟨i,hi⟩ | hi
  · exact (hi z (hu (by simp))).trans (hi x (hu (by simp))).symm
  exact False.elim (hne (hi (hu (by simp)) (hu (by simp)) he))

end
end GPalette.Mix
#print axioms GPalette.Mix.classify
