import ThreeColourProofs.PaletteCompress

/-!
The vertex 0 gives a reduction of binary Paris–Harrington to the previous arity with three
colours. The implication keeps the same bound N.
-/
namespace GPalette
open Finset
variable {d n N : ℕ} {S T X : Nodes} {f : Paint 2} {c : Fin 3}

def liftTwo (f : Paint 2) (X : Nodes) : Fin 3 :=
  if 0 ∈ X then 2 else ⟨(f (insert 0 X)).val,by omega⟩

theorem liftTwo_mono (hd : 0 < d) (hs : d+1 ≤ S.card)
    (h : Mono d (liftTwo f) S c) :
    0 ∉ S ∧ ∃ i : Fin 2, ∀ X ⊆ S, X.card = d → f (insert 0 X) = i := by
  have he : d ≤ (S.erase 0).card := by
    by_cases hz : 0 ∈ S
    · rw [card_erase_of_mem hz]
      omega
    · rw [erase_eq_of_notMem hz]
      omega
  obtain ⟨X,hx,hX⟩ := exists_subset_card_eq he
  have hn : 0 ∉ X := fun hz => notMem_erase 0 S (hx hz)
  have hc : c.val < 2 := by
    rw [← h X (hx.trans (erase_subset _ _)) hX,liftTwo,ite_eq_right hn]
    exact (f (insert 0 X)).isLt
  have hnS : 0 ∉ S := by
    intro hz
    obtain ⟨Y,hy,hY,hcY⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr hz) (show (singleton 0 : Nodes).card ≤ d by simpa) (by omega)
    have hzy : 0 ∈ Y := singleton_subset_iff.mp hy
    have := h Y hY hcY
    rw [liftTwo,ite_eq_left hzy] at this
    omega
  refine ⟨hnS,⟨c.val,hc⟩,?_⟩
  intro Y hy hY
  have := h Y hy hY
  rw [liftTwo,ite_eq_right (fun hz => hnS (hy hz))] at this
  exact Fin.ext (congrArg (fun z : Fin 3 => z.val) this)

theorem binary_up (hd : 0 < d) (h : PH 3 (d+2) d N) : PH 2 (d+2) (d+1) N := by
  intro f
  obtain ⟨S,hs,hc,hl,c,hh⟩ := h (liftTwo f)
  obtain ⟨hz,i,hi⟩ := liftTwo_mono hd (by omega) hh
  by_cases hw : ∃ T ⊆ S, T.card = d+1 ∧ f T = i
  · obtain ⟨T,ht,hT,hf⟩ := hw
    have hn : 0 < N := by
      have := card_le_card hs
      rw [card_range] at this
      omega
    have he : (insert 0 T).card = d+2 := by
      rw [card_insert_of_notMem (fun hz' => hz (ht hz')),hT]
    refine ⟨insert 0 T,insert_subset (mem_range.mpr hn) (ht.trans hs),he.ge,
      ⟨0,mem_insert_self _ _,Nat.zero_le _⟩,i,?_⟩
    intro A ha hcA
    by_cases h0 : 0 ∈ A
    · have hA : A.erase 0 ⊆ S := by
        intro x hx
        have hx := mem_erase.mp hx
        exact ht ((mem_insert.mp (ha hx.2)).resolve_left hx.1)
      have := hi (A.erase 0) hA (by rw [card_erase_of_mem h0,hcA]; omega)
      rwa [insert_erase h0] at this
    · have hA : A ⊆ T := by
        intro x hx
        exact (mem_insert.mp (ha hx)).resolve_left (fun h => h0 (h ▸ hx))
      rw [eq_of_subset_of_card_le hA (by omega)]
      exact hf
  · refine ⟨S,hs,hc,hl,⟨1-i.val,by omega⟩,?_⟩
    intro A ha hA
    have hn : f A ≠ i := fun h' => hw ⟨A,ha,hA,h'⟩
    apply Fin.ext
    change (f A).val = 1-i.val
    omega

theorem binary_reduction (hn : 2 ≤ n) (h : PH 3 (n+1) (n-1) N) : PH 2 (n+1) n N := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 d] at h ⊢
  exact binary_up (d := d+1) (by omega) h

#print axioms liftTwo_mono
#print axioms binary_reduction

end GPalette
