import HenonTree.Main
open Set Topology
namespace HenonTree.SepFamily
variable {Y : Type*} [TopologicalSpace Y] {S : SepFamily Y}

/-- The relation `∼` is closed. -/
theorem rel_isClosed : IsClosed {p : Y × Y | S.proj p.1 = S.proj p.2} := by
  have : {p : Y × Y | S.proj p.1 = S.proj p.2}ᶜ =
      ⋃ γ ∈ S.Γ, ⋃ i, S.side γ i ×ˢ S.side γ (!i) := by
    ext ⟨z, w⟩
    simp only [mem_compl_iff, mem_ofPred_eq, proj_eq, Separates, mem_iUnion, mem_prod]
    push Not
    simp
  rw [← isOpen_compl_iff, this]
  exact isOpen_biUnion fun γ h => isOpen_iUnion fun i => (S.side_open γ h i).prod (S.side_open γ h _)

/-- Each arc of `Γ` is a class. -/
theorem elem_is_class {γ} (h : γ ∈ S.Γ) {z} (hz : z ∈ γ) (w : Y) :
    w ∈ γ ↔ S.proj z = S.proj w := by
  constructor
  · intro hw
    rw [proj_eq]
    rintro γ' h' ⟨i, h1, h2⟩
    rcases elem_subset_or_disjoint h' h i with h3 | h3
    · exact (side_disj' h' i).le_bot ⟨h3 hw, h2⟩
    · exact h3.le_bot ⟨hz, h1⟩
  · intro e
    by_contra hw
    obtain ⟨γ', h', hs⟩ := exists_separates h hz hw
    exact (proj_eq.1 e) γ' h' hs.symm

/-- The lemma on triples, part (1), as stated in the paper: the three arcs are in different components. -/
theorem triple_components [T2Space Y] [CompactSpace Y] (T : Triple S) {z : Y} (hz : z ∈ core T)
    {a b : Fin 3} (hab : a ≠ b) {x y : Y} (hx : x ∈ T.t a) (hy : y ∈ T.t b) :
    S.proj x ≠ S.proj z ∧ connectedComponentIn {S.proj z}ᶜ (S.proj x) ≠
      connectedComponentIn {S.proj z}ᶜ (S.proj y) := by
  have hpb : ∀ c, ∀ w ∈ T.t c, S.proj w ≠ S.proj z := fun c w hw h =>
    (region_disj_core T c).le_bot ⟨subset_region T c hw, (core_class T hz _).2 h.symm⟩
  have hxb := hpb a x hx
  have hyb := hpb b y hy
  have hquot : IsQuotientMap S.proj := isQuotientMap_quotient_mk'
  refine ⟨hxb, fun hcc => ?_⟩
  set U := S.proj '' region T a with hU
  set V := S.proj '' ((core T)ᶜ \ region T a) with hV
  have preU : S.proj ⁻¹' U = region T a := by
    ext w; constructor
    · rintro ⟨v, hv, e⟩; exact region_saturated T hv e
    · intro hw; exact ⟨w, hw, rfl⟩
  have preV : S.proj ⁻¹' V = (core T)ᶜ \ region T a := by
    ext w; constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, e⟩
      refine ⟨fun hw => hv1 ?_, fun hw => hv2 (region_saturated T hw e.symm)⟩
      exact (core_class T hz v).2 (((core_class T hz w).1 hw).trans e.symm)
    · intro hw; exact ⟨w, hw, rfl⟩
  have oU : IsOpen U := by rw [← hquot.isOpen_preimage, preU]; exact region_open T a
  have oV : IsOpen V := by rw [← hquot.isOpen_preimage, preV]; exact region_compl_open T a
  have dUV : Disjoint U V := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hw
    have : v ∈ S.proj ⁻¹' V := hw
    rw [preV] at this
    exact this.2 hv
  have hsub : connectedComponentIn {S.proj z}ᶜ (S.proj (x)) ⊆ U := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union oU oV dUV ?_
      ⟨_, mem_connectedComponentIn hxb, ⟨x, subset_region T a hx, rfl⟩⟩
    refine (connectedComponentIn_subset _ _).trans ?_
    intro x' hx'
    obtain ⟨w, rfl⟩ := Quotient.exists_rep x'
    by_cases hw : w ∈ region T a
    · exact Or.inl ⟨w, hw, rfl⟩
    · refine Or.inr ⟨w, ⟨fun hc => hx' ?_, hw⟩, rfl⟩
      exact ((core_class T hz w).1 hc).symm
  have hb : S.proj (y) ∈ U := hsub (hcc ▸ mem_connectedComponentIn hyb)
  have : y ∈ S.proj ⁻¹' U := hb
  rw [preU] at this
  exact (region_disj T hab).le_bot ⟨this, hy⟩

end HenonTree.SepFamily
