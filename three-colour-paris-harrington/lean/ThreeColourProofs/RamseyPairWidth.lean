import ThreeColourProofs.RamseyPairTrace

/-! The width in the Erdős–Rado tree is bounded in terms of prefix
length. This matters when an ordinal coefficient absorbs branching. -/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q d x : ℕ} {f : Paint q} {A B : Nodes}

theorem split_depth (hq : 1 ≤ q) (ho : Before A B) (hc : Coherent (d+1) f A B)
    (hx : x ∈ B) (hl : ∀ i ∈ B.erase x, x < i) :
    ∃ (I : Nodes) (V : ℕ → Nodes), I.card ≤ width q d A.card ∧ I.biUnion V = B.erase x ∧
      ∀ i ∈ I, V i ⊆ B.erase x ∧ Before (insert x A) (V i) ∧
        Coherent (d+1) f (insert x A) (V i) := by
  let T := ↥(A.powersetCard d) → Fin q
  let g : ℕ → T := fun i U => f (insert i (insert x U.val))
  let p (i : ℕ) := (Fintype.equivFin T (g i)).val
  let V (t : ℕ) := (B.erase x).filter (fun i => p i = t)
  refine ⟨range (Fintype.card T),V,?_,?_,?_⟩
  · rw [card_range]
    unfold T width
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_powersetCard]
    exact Nat.pow_le_pow_right hq (Nat.choose_le_pow _ _)
  · ext y
    constructor
    · intro hy
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hi).1
    · intro hy
      exact mem_biUnion.mpr ⟨p y,mem_range.mpr (Fin.isLt _),mem_filter.mpr ⟨hy,rfl⟩⟩
  · intro t _
    have hv : V t ⊆ B.erase x := filter_subset _ _
    have hb := hv.trans (erase_subset x B)
    refine ⟨hv,?_,?_⟩
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl|hi
      · exact hl _ (hv hj)
      · exact ho _ hi _ (hb hj)
    apply coherent_insert ho hc hx hb
    intro U hu hU z hz y hy
    by_cases h : x ∈ U
    · have h' : U.erase x ⊆ A := fun i hi =>
        (mem_insert.mp (hu (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
      have hcard : (U.erase x).card = d := by rw [card_erase_of_mem h,hU]; omega
      have he : g z = g y := (Fintype.equivFin T).injective (Fin.ext
        ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm))
      have e := congrFun he ⟨U.erase x,mem_powersetCard.mpr ⟨h',hcard⟩⟩
      simpa only [g,insert_erase h] using e
    · have h' : U ⊆ A := fun i hi =>
        (mem_insert.mp (hu hi)).resolve_left (fun e => h (e ▸ hi))
      exact hc _ h' hU z (mem_union_right _ (hb hz))
        (fun i hi => ho _ (h' hi) _ (hb hz)) y (hb hy)

end
#print axioms split_depth
end GPalette.Pair
