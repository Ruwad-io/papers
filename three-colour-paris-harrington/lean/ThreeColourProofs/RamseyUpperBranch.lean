import ThreeColourProofs.RamseyUpperTrace

/-!
Erdős–Rado branching. Only colours of sets containing the newly accepted
point can change. In particular a pair colouring has at most q children.
-/
namespace GPalette.Upper
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {q d x m : ℕ} {f : Paint q} {A B S : Nodes}

def Bad (d : ℕ) (f : Paint q) (S : Nodes) : Prop :=
  ∀ Y ⊆ S, Large Y → ¬ Homogeneous d f Y

def Stable (d : ℕ) (f : Paint q) (S : Nodes) : Prop :=
  ∀ U ⊆ S, U.card = d → ∀ x ∈ S, (∀ i ∈ U, i < x) →
    ∀ y ∈ S, (∀ i ∈ U, i < y) → f (insert x U) = f (insert y U)

theorem Stable.reduce (hs : Stable d f S) (hb : Bad (d+1) f S) :
    ∃ g : Paint q, Bad d g S := by
  by_cases hn : S.Nonempty
  · let z := S.max' hn
    refine ⟨fun U => f (insert z U),fun Y hY hL hh => ?_⟩
    obtain ⟨j,hj⟩ := hh
    refine hb Y hY hL ⟨j,fun V hV hv => ?_⟩
    have hne : V.Nonempty := card_pos.mp (by omega)
    let y := V.max' hne
    have hy : y ∈ V := V.max'_mem hne
    have hE := (erase_subset y V).trans hV
    have hc : (V.erase y).card = d := by rw [card_erase_of_mem hy,hv]; omega
    have hlt : ∀ i ∈ V.erase y, i < y :=
      fun _ hi => V.lt_max'_of_mem_erase_max' hne hi
    have e := hs _ (hE.trans hY) hc y (hY (hV hy)) hlt z (max'_mem S hn)
      (fun i hi => (hlt i hi).trans_le (le_max' _ _ (hY (hV hy))))
    rw [insert_erase hy] at e
    exact e.trans (hj _ hE hc)
  · exact ⟨f,fun _ hY hL => False.elim (hn (let ⟨i,hi,_⟩ := hL; ⟨i,hY hi⟩))⟩

theorem stable_last (ho : Before A B) (hc : Coherent d f A B) (hx : x ∈ B) :
    Stable d f (A ∪ {x}) := by
  intro U hu hU z hz hz' y hy hy'
  have sub : A ∪ {x} ⊆ A ∪ B := union_subset_union (Subset.refl _) (singleton_subset_iff.mpr hx)
  have no : x ∉ U := by
    intro h
    rcases mem_union.mp hz with h'|h'
    · exact lt_asymm (ho _ h' _ hx) (hz' _ h)
    · exact (mem_singleton.mp h').symm.not_lt (hz' _ h)
  have au : U ⊆ A := by
    intro i hi
    exact (mem_union.mp (hu hi)).resolve_right
      (fun h => no ((mem_singleton.mp h) ▸ hi))
  exact (hc U au hU z (sub hz) hz' x hx).trans (hc U au hU y (sub hy) hy' x hx).symm

def width (q d x : ℕ) := q^(x^d)

theorem width_mono (hq : 1 ≤ q) (d : ℕ) : Monotone (width q d) :=
  fun _ _ h => Nat.pow_le_pow_right hq (Nat.pow_le_pow_left h d)

theorem split (hq : 1 ≤ q) (ho : Before A B) (hc : Coherent (d+1) f A B)
    (hx : x ∈ B) (hl : ∀ i ∈ B.erase x, x < i) :
    ∃ (I : Nodes) (V : ℕ → Nodes), I.card ≤ width q d x ∧ I.biUnion V = B.erase x ∧
      ∀ i ∈ I, V i ⊆ B.erase x ∧ Before (insert x A) (V i) ∧
        Coherent (d+1) f (insert x A) (V i) := by
  let T := ↥(A.powersetCard d) → Fin q
  let g : ℕ → T := fun i U => f (insert i (insert x U.val))
  let p (i : ℕ) := (Fintype.equivFin T (g i)).val
  let V (t : ℕ) := (B.erase x).filter (fun i => p i = t)
  have hA : A.card ≤ x := by
    have ha : A ⊆ range x := fun i hi => mem_range.mpr (ho i hi x hx)
    exact (card_le_card ha).trans_eq (card_range _)
  refine ⟨range (Fintype.card T),V,?_,?_,?_⟩
  · rw [card_range]
    unfold T width
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_powersetCard]
    exact Nat.pow_le_pow_right hq ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hA _))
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
#print axioms Stable.reduce
#print axioms split
end GPalette.Upper
