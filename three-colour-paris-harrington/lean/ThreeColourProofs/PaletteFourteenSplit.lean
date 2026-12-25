import ThreeColourProofs.PaletteFourteenGaps

/-!
The first and the last point determine the maximal gap M. The two extreme classes have internal
gaps strictly below M. In the middle group, two points at gap M would form with the two extremes
a quadruple with equal gaps.
-/
namespace GPalette.Fourteen
open Finset
variable {α : Type*} [LinearOrder α] {S A : Nodes} {D : ℕ → ℕ → α}

variable {l r : ℕ}

theorem left_bound (hg : MaxGap D S) (hw : ¬Witness D S) (hl : l ∈ S) (hr : r ∈ S)
    (hmin : ∀ x ∈ S, l ≤ x) (hmax : ∀ x ∈ S, x ≤ r) :
    (S.filter (fun x => x = l ∨ D l x < D l r)).card ≤ 5 := by
  apply down_bound hg hw (filter_subset _ _)
  intro a ha b hb c hc ab bc
  obtain ⟨ha,_⟩ := mem_filter.mp ha
  obtain ⟨hb,_⟩ := mem_filter.mp hb
  obtain ⟨hc,hh⟩ := mem_filter.mp hc
  have lb := (hmin _ ha).trans_lt ab
  have lc := lb.trans bc
  have hc' := hh.resolve_left lc.ne'
  have cr := lt_of_le_of_ne (hmax _ hc) (fun h => by subst c; exact lt_irrefl _ hc')
  have hbc : D b c < D l r :=
    (le_max_right _ _).trans_lt ((hg l hl b hb c hc lb bc).symm.trans_lt hc')
  have hcr : D c r = D l r := by
    have e := hg l hl c hc r hr lc cr
    by_cases h : D l c ≤ D c r
    · exact (e.trans (max_eq_right h)).symm
    rw [max_eq_left (le_of_not_ge h)] at e
    exact False.elim (hc'.ne e.symm)
  by_contra! h
  exact hw ⟨a,ha,b,hb,c,hc,r,hr,ab,bc,cr,Or.inl ⟨h,hbc.trans_eq hcr.symm⟩⟩

theorem right_bound (hg : MaxGap D S) (hw : ¬Witness D S) (hl : l ∈ S) (hr : r ∈ S)
    (hmin : ∀ x ∈ S, l ≤ x) (hmax : ∀ x ∈ S, x ≤ r) :
    (S.filter (fun x => x = r ∨ D x r < D l r)).card ≤ 5 := by
  apply up_bound hg hw (filter_subset _ _)
  intro a ha b hb c hc ab bc
  obtain ⟨ha,hh⟩ := mem_filter.mp ha
  obtain ⟨hb,_⟩ := mem_filter.mp hb
  obtain ⟨hc,_⟩ := mem_filter.mp hc
  have br := bc.trans_le (hmax _ hc)
  have ar := ab.trans br
  have ha' := hh.resolve_left ar.ne
  have la := lt_of_le_of_ne (hmin _ ha) (fun h => by subst a; exact lt_irrefl _ ha')
  have hab : D a b < D l r :=
    (le_max_left _ _).trans_lt ((hg a ha b hb r hr ab br).symm.trans_lt ha')
  have hla : D l a = D l r := by
    have e := hg l hl a ha r hr la ar
    by_cases h : D a r ≤ D l a
    · exact (e.trans (max_eq_left h)).symm
    rw [max_eq_right (le_of_not_ge h)] at e
    exact False.elim (ha'.ne e.symm)
  by_contra! h
  exact hw ⟨l,hl,a,ha,b,hb,c,hc,la,ab,bc,Or.inr (Or.inr ⟨h,hab.trans_eq hla.symm⟩)⟩

def Center (D : ℕ → ℕ → α) (l r x : ℕ) :=
  l < x ∧ x < r ∧ D l x = D l r ∧ D x r = D l r

theorem center_gap {a b : ℕ} (hg : MaxGap D S) (hw : ¬Witness D S) (hl : l ∈ S) (hr : r ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hα : Center D l r a) (hβ : Center D l r b) (ab : a < b) :
    D a b < D l r := by
  have he := hg l hl a ha b hb hα.1 ab
  have hh : D a b ≤ D l r := (le_max_right _ _).trans_eq (he.symm.trans hβ.2.2.1)
  apply lt_of_le_of_ne hh
  intro e
  exact hw ⟨l,hl,a,ha,b,hb,r,hr,hα.1,ab,hβ.2.1,
    Or.inr (Or.inl ⟨hα.2.2.1.trans e.symm,e.trans hβ.2.2.2.symm⟩)⟩

theorem center_bound (hg : MaxGap D S) (hw : ¬Witness D S) (hl : l ∈ S) (hr : r ∈ S) :
    (S.filter (fun x => l < x ∧ x < r ∧ D l x = D l r ∧ D x r = D l r)).card ≤ 3 := by
  apply flat_bound hw (filter_subset _ _)
  · intro a ha b hb c hc ab bc
    obtain ⟨ha,_⟩ := mem_filter.mp ha
    obtain ⟨hb,hβ⟩ := mem_filter.mp hb
    obtain ⟨hc,hγ⟩ := mem_filter.mp hc
    have hbc := center_gap hg hw hl hr hb hc hβ hγ bc
    by_contra! h
    exact hw ⟨a,ha,b,hb,c,hc,r,hr,ab,bc,hγ.2.1,Or.inl ⟨h,hbc.trans_eq hγ.2.2.2.symm⟩⟩
  · intro a ha b hb c hc ab bc
    obtain ⟨ha,hα⟩ := mem_filter.mp ha
    obtain ⟨hb,hβ⟩ := mem_filter.mp hb
    obtain ⟨hc,_⟩ := mem_filter.mp hc
    have hab := center_gap hg hw hl hr ha hb hα hβ ab
    by_contra! h
    exact hw ⟨l,hl,a,ha,b,hb,c,hc,hα.1,ab,bc,
      Or.inr (Or.inr ⟨h,hab.trans_eq hα.2.2.1.symm⟩)⟩

theorem fourteen (hg : MaxGap D S) (hs : 14 ≤ S.card) : Witness D S := by
  by_contra hw
  have hne : S.Nonempty := card_pos.mp (by omega)
  let l := S.min' hne
  let r := S.max' hne
  have hl : l ∈ S := S.min'_mem hne
  have hr : r ∈ S := S.max'_mem hne
  have hmin : ∀ x ∈ S, l ≤ x := fun x hx => S.min'_le x hx
  have hmax : ∀ x ∈ S, x ≤ r := fun x hx => S.le_max' x hx
  let L := S.filter (fun x => x = l ∨ D l x < D l r)
  let R := S.filter (fun x => x = r ∨ D x r < D l r)
  let C := S.filter (fun x => l < x ∧ x < r ∧ D l x = D l r ∧ D x r = D l r)
  have hc : S ⊆ L ∪ R ∪ C := by
    intro x hx
    by_cases h1 : x = l ∨ D l x < D l r
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h1⟩))
    by_cases h2 : x = r ∨ D x r < D l r
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h2⟩))
    push Not at h1 h2
    have lx := lt_of_le_of_ne (hmin _ hx) (Ne.symm h1.1)
    have xr := lt_of_le_of_ne (hmax _ hx) h2.1
    have e := hg l hl x hx r hr lx xr
    exact mem_union_right _ (mem_filter.mpr ⟨hx,lx,xr,
      le_antisymm ((le_max_left _ _).trans_eq e.symm) h1.2,
      le_antisymm ((le_max_right _ _).trans_eq e.symm) h2.2⟩)
  have hL : L.card ≤ 5 := left_bound hg hw hl hr hmin hmax
  have hR : R.card ≤ 5 := right_bound hg hw hl hr hmin hmax
  have hC : C.card ≤ 3 := center_bound hg hw hl hr
  have := (card_le_card hc).trans (card_union_le _ _)
  have := card_union_le L R
  omega

#print axioms fourteen

end GPalette.Fourteen
