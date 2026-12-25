import Mathlib

/-!
# Separating families and branch points

`Y` is the trapping disc, `Γ` the family of separating arcs.  Only the elementary properties of
the family that are listed in `SepFamily` are used.  We construct the quotient `X = Y/∼` and prove
that three elements of `Γ`, none of which separates the other two, define a branch point of `X`.
-/

open Set Topology

namespace HenonTree

/-- A family of pairwise disjoint closed connected sets, each with exactly two sides. -/
structure SepFamily (Y : Type*) [TopologicalSpace Y] where
  Γ : Set (Set Y)
  side : Set Y → Bool → Set Y
  closed : ∀ γ ∈ Γ, IsClosed γ
  conn : ∀ γ ∈ Γ, IsConnected γ
  disj : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → Disjoint γ γ'
  side_open : ∀ γ ∈ Γ, ∀ i, IsOpen (side γ i)
  side_conn : ∀ γ ∈ Γ, ∀ i, IsConnected (side γ i)
  side_union : ∀ γ ∈ Γ, side γ true ∪ side γ false = γᶜ
  side_disj : ∀ γ ∈ Γ, Disjoint (side γ true) (side γ false)
  /-- a side together with its arc is connected -/
  side_arc_conn : ∀ γ ∈ Γ, ∀ i, IsPreconnected (side γ i ∪ γ)
  /-- every arc is approximated by other arcs from each side -/
  approx : ∀ γ ∈ Γ, ∀ i, ∀ K ⊆ side γ i, IsCompact K →
    ∃ γ' ∈ Γ, ∃ k, γ ⊆ side γ' k ∧ K ⊆ side γ' (!k)

variable {Y : Type*} [TopologicalSpace Y] (S : SepFamily Y)

namespace SepFamily
variable {S}

lemma side_disj' {γ} (h : γ ∈ S.Γ) (i : Bool) : Disjoint (S.side γ i) (S.side γ (!i)) := by
  cases i
  · exact (S.side_disj γ h).symm
  · exact S.side_disj γ h

lemma side_compl {γ} (h : γ ∈ S.Γ) (i : Bool) : S.side γ i ∪ S.side γ (!i) = γᶜ := by
  cases i
  · rw [union_comm]; exact S.side_union γ h
  · exact S.side_union γ h

lemma not_mem_of_side {γ} (h : γ ∈ S.Γ) {i z} (hz : z ∈ S.side γ i) : z ∉ γ := by
  have : z ∈ γᶜ := by rw [← side_compl h i]; exact Or.inl hz
  exact this

lemma mem_side_or {γ} (h : γ ∈ S.Γ) (i : Bool) {z} (hz : z ∉ γ) :
    z ∈ S.side γ i ∨ z ∈ S.side γ (!i) := by
  have : z ∈ S.side γ i ∪ S.side γ (!i) := by rw [side_compl h i]; exact hz
  exact this

/-- A preconnected set disjoint from `γ` that meets a side is contained in it. -/
lemma subset_side {γ} (h : γ ∈ S.Γ) {i : Bool} {K : Set Y} (hK : IsPreconnected K)
    (hd : Disjoint K γ) (hm : (K ∩ S.side γ i).Nonempty) : K ⊆ S.side γ i := by
  refine hK.subset_left_of_subset_union (S.side_open γ h i) (S.side_open γ h (!i))
    (side_disj' h i) ?_ hm
  rw [side_compl h i]
  exact fun z hz hzγ => hd.le_bot ⟨hz, hzγ⟩

/-- A preconnected set disjoint from `γ` is contained in a side or disjoint from it. -/
lemma subset_or_disjoint {γ} (h : γ ∈ S.Γ) (i : Bool) {K : Set Y} (hK : IsPreconnected K)
    (hd : Disjoint K γ) : K ⊆ S.side γ i ∨ Disjoint K (S.side γ i) := by
  by_cases hm : (K ∩ S.side γ i).Nonempty
  · exact Or.inl (subset_side h hK hd hm)
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm))

/-- An element of `Γ` is contained in a given side of `γ` or disjoint from it. -/
lemma elem_subset_or_disjoint {γ β} (h : γ ∈ S.Γ) (hβ : β ∈ S.Γ) (i : Bool) :
    β ⊆ S.side γ i ∨ Disjoint β (S.side γ i) := by
  by_cases e : β = γ
  · subst e
    right
    rw [disjoint_left]
    exact fun z hz hz' => not_mem_of_side h hz' hz
  · exact subset_or_disjoint h i (S.conn β hβ).isPreconnected (S.disj β hβ γ h e)

/-- Two sides are nested, disjoint, or cover the space. -/
lemma side_trichotomy {γ γ'} (h : γ ∈ S.Γ) (h' : γ' ∈ S.Γ) (i j : Bool) :
    S.side γ i ⊆ S.side γ' j ∨ S.side γ' j ⊆ S.side γ i ∨
      Disjoint (S.side γ i) (S.side γ' j) ∨ S.side γ i ∪ S.side γ' j = univ := by
  by_cases e : γ = γ'
  · subst e
    by_cases hij : i = j
    · subst hij; exact Or.inl subset_rfl
    · have : j = !i := by cases i <;> cases j <;> simp_all
      subst this; exact Or.inr (Or.inr (Or.inl (side_disj' h i)))
  have hd := S.disj γ h γ' h' e
  rcases elem_subset_or_disjoint h h' i with h1 | h1
  · rcases elem_subset_or_disjoint h' h j with h2 | h2
    · right; right; right
      have hsub : S.side γ (!i) ∪ γ ⊆ S.side γ' j := by
        refine subset_side h' (S.side_arc_conn γ h (!i)) ?_ ?_
        · rw [disjoint_left]
          rintro z (hz | hz) hz'
          · exact (side_disj' h i).le_bot ⟨h1 hz', hz⟩
          · exact hd.le_bot ⟨hz, hz'⟩
        · obtain ⟨z, hz⟩ := (S.conn γ h).nonempty
          exact ⟨z, Or.inr hz, h2 hz⟩
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z ∈ γ
      · exact Or.inr (hsub (Or.inr hz))
      · rcases mem_side_or h i hz with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (hsub (Or.inl h3))
    · rcases subset_or_disjoint h i (S.side_conn γ' h' j).isPreconnected h2.symm with h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h3.symm))
  · rcases subset_or_disjoint h' j (S.side_conn γ h i).isPreconnected h1.symm with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inl h3))

/-! ### The equivalence relation -/

/-- `γ` separates `z` and `w`. -/
def Separates (S : SepFamily Y) (γ : Set Y) (z w : Y) : Prop :=
  ∃ i, z ∈ S.side γ i ∧ w ∈ S.side γ (!i)

lemma Separates.symm {γ z w} (h : S.Separates γ z w) : S.Separates γ w z := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨!i, h2, by simpa using h1⟩

/-- If `w ∈ γ` and `z ∉ γ`, some element of `Γ` separates `z` and `w`. -/
lemma exists_separates {γ z w} (h : γ ∈ S.Γ) (hw : w ∈ γ) (hz : z ∉ γ) :
    ∃ γ' ∈ S.Γ, S.Separates γ' z w := by
  obtain ⟨i, hi⟩ : ∃ i, z ∈ S.side γ i := by
    rcases mem_side_or h true hz with h1 | h1
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
  obtain ⟨γ', h', k, h1, h2⟩ := S.approx γ h i {z} (by simpa using hi) isCompact_singleton
  exact ⟨γ', h', !k, h2 rfl, by simpa using h1 hw⟩

/-- `z ∼ w` if no element of `Γ` separates `z` and `w`. -/
def rel (S : SepFamily Y) : Setoid Y where
  r z w := ∀ γ ∈ S.Γ, ¬ S.Separates γ z w
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro z γ h ⟨i, h1, h2⟩
      exact (side_disj' h i).le_bot ⟨h1, h2⟩
    · intro z w h γ hγ hs
      exact h γ hγ hs.symm
    · intro z w v h1 h2 γ hγ hs
      obtain ⟨i, hz, hv⟩ := hs
      by_cases hw : w ∈ γ
      · obtain ⟨γ', h', hs⟩ := exists_separates hγ hw (not_mem_of_side hγ hz)
        exact h1 γ' h' hs
      · rcases mem_side_or hγ i hw with h3 | h3
        · exact h2 γ hγ ⟨i, h3, hv⟩
        · exact h1 γ hγ ⟨i, hz, h3⟩

/-- The tree `X = Y/∼`. -/
abbrev Tree (S : SepFamily Y) := Quotient S.rel

/-- The projection. -/
def proj (S : SepFamily Y) (z : Y) : S.Tree := Quotient.mk S.rel z

lemma proj_eq {z w} : S.proj z = S.proj w ↔ ∀ γ ∈ S.Γ, ¬ S.Separates γ z w :=
  Quotient.eq (r := S.rel)

/-- Sides are saturated. -/
lemma side_saturated {γ i z w} (h : γ ∈ S.Γ) (hz : z ∈ S.side γ i) (e : S.proj z = S.proj w) :
    w ∈ S.side γ i := by
  rw [proj_eq] at e
  by_cases hw : w ∈ γ
  · obtain ⟨γ', h', hs⟩ := exists_separates h hw (not_mem_of_side h hz)
    exact absurd hs (e γ' h')
  · rcases mem_side_or h i hw with h3 | h3
    · exact h3
    · exact absurd ⟨i, hz, h3⟩ (e γ h)

/-- `b` is a branch point: its complement has at least three connected components. -/
def IsBranchPoint {X : Type*} [TopologicalSpace X] (b : X) : Prop :=
  ∃ x₁ x₂ x₃ : X, x₁ ≠ b ∧ x₂ ≠ b ∧ x₃ ≠ b ∧
    connectedComponentIn {b}ᶜ x₁ ≠ connectedComponentIn {b}ᶜ x₂ ∧
    connectedComponentIn {b}ᶜ x₁ ≠ connectedComponentIn {b}ᶜ x₃ ∧
    connectedComponentIn {b}ᶜ x₂ ≠ connectedComponentIn {b}ᶜ x₃

/-! ### Triples -/

/-- `γ` separates the sets `A` and `B`. -/
def SeparatesSets (S : SepFamily Y) (γ A B : Set Y) : Prop :=
  ∃ i, A ⊆ S.side γ i ∧ B ⊆ S.side γ (!i)

/-- Three different elements of `Γ`, none of which separates the other two. -/
structure Triple (S : SepFamily Y) where
  t : Fin 3 → Set Y
  mem : ∀ a, t a ∈ S.Γ
  inj : Function.Injective t
  nosep : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ¬ S.SeparatesSets (t a) (t b) (t c)

variable (T : Triple S)

/-- A side is a minority side if it contains at most one of the three sets. -/
def Minor (T : Triple S) (O : Set Y) : Prop :=
  (∃ γ ∈ S.Γ, ∃ i, O = S.side γ i) ∧ ∀ a b, T.t a ⊆ O → T.t b ⊆ O → a = b

/-- The branch class: points in no minority side. -/
def core (T : Triple S) : Set Y := {z | ∀ O, Minor T O → z ∉ O}

lemma Minor.open {O} (h : Minor T O) : IsOpen O := by
  obtain ⟨⟨γ, hγ, i, rfl⟩, -⟩ := h
  exact S.side_open γ hγ i

lemma minor_or {γ} (h : γ ∈ S.Γ) (i : Bool) :
    Minor T (S.side γ i) ∨ Minor T (S.side γ (!i)) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have k1 : ∃ a b, T.t a ⊆ S.side γ i ∧ T.t b ⊆ S.side γ i ∧ a ≠ b := by
    by_contra hh; push Not at hh
    exact h1 ⟨⟨γ, h, i, rfl⟩, fun a b ha hb => hh a b ha hb⟩
  have k2 : ∃ a b, T.t a ⊆ S.side γ (!i) ∧ T.t b ⊆ S.side γ (!i) ∧ a ≠ b := by
    by_contra hh; push Not at hh
    exact h2 ⟨⟨γ, h, _, rfl⟩, fun a b ha hb => hh a b ha hb⟩
  obtain ⟨a, b, ha, hb, hab⟩ := k1
  obtain ⟨c, d, hc, hd, hcd⟩ := k2
  have key : ∀ x y, T.t x ⊆ S.side γ i → T.t y ⊆ S.side γ (!i) → x ≠ y := by
    rintro x y hx hy rfl
    obtain ⟨z, hz⟩ := (S.conn _ (T.mem x)).nonempty
    exact (side_disj' h i).le_bot ⟨hx hz, hy hz⟩
  have := key a c ha hc; have := key a d ha hd
  have := key b c hb hc; have := key b d hb hd
  omega

/-- two minority sides never cover the space -/
lemma minor_not_cover {O O'} (h : Minor T O) (h' : Minor T O') : O ∪ O' ≠ univ := by
  intro hcov
  obtain ⟨⟨γ, hγ, i, rfl⟩, h1⟩ := h
  obtain ⟨⟨γ', hγ', j, rfl⟩, h2⟩ := h'
  have key : ∀ a, T.t a ⊆ S.side γ i ∨ T.t a ⊆ S.side γ' j := by
    intro a
    rcases elem_subset_or_disjoint hγ (T.mem a) i with h3 | h3
    · exact Or.inl h3
    · right
      intro z hz
      have : z ∈ S.side γ i ∪ S.side γ' j := hcov ▸ mem_univ z
      exact this.resolve_left fun h4 => h3.le_bot ⟨hz, h4⟩
  have a01 : (0 : Fin 3) ≠ 1 := by decide
  have a02 : (0 : Fin 3) ≠ 2 := by decide
  have a12 : (1 : Fin 3) ≠ 2 := by decide
  rcases key 0 with k0 | k0 <;> rcases key 1 with k1 | k1 <;> rcases key 2 with k2 | k2
  all_goals first
    | exact a01 (h1 _ _ k0 k1) | exact a01 (h2 _ _ k0 k1)
    | exact a02 (h1 _ _ k0 k2) | exact a02 (h2 _ _ k0 k2)
    | exact a12 (h1 _ _ k1 k2) | exact a12 (h2 _ _ k1 k2)

/-- minority sides are nested or disjoint -/
lemma minor_nested {O O'} (h : Minor T O) (h' : Minor T O') :
    O ⊆ O' ∨ O' ⊆ O ∨ Disjoint O O' := by
  have hc := minor_not_cover T h h'
  obtain ⟨⟨γ, hγ, i, rfl⟩, -⟩ := h
  obtain ⟨⟨γ', hγ', j, rfl⟩, -⟩ := h'
  rcases side_trichotomy hγ hγ' i j with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)
  · exact absurd h1 hc

lemma minor_ne_univ {O} (h : Minor T O) : O ≠ univ := by
  have := minor_not_cover T h h
  rwa [union_self] at this

/-- finitely many minority sides do not cover a connected space -/
lemma finite_not_cover [PreconnectedSpace Y] [Nonempty Y] (F : Finset (Set Y))
    (hF : ∀ O ∈ F, Minor T O) : ⋃₀ (F : Set (Set Y)) ≠ univ := by
  intro hcov
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hy : y ∈ ⋃₀ (F : Set (Set Y)) := hcov ▸ mem_univ y
  obtain ⟨O₀, hO₀, hyO₀⟩ := hy
  -- a maximal element containing `O₀`
  obtain ⟨M, hle, hM⟩ := F.exists_le_maximal (Finset.mem_coe.1 hO₀)
  have hMF : M ∈ F := hM.prop
  have hclopen : IsClopen M := by
    refine ⟨?_, (hF M hMF).open⟩
    have : Mᶜ = ⋃₀ {O | O ∈ F ∧ Disjoint O M} := by
      ext z
      constructor
      · intro hz
        have : z ∈ ⋃₀ (F : Set (Set Y)) := hcov ▸ mem_univ z
        obtain ⟨O, hO, hzO⟩ := this
        refine ⟨O, ⟨Finset.mem_coe.1 hO, ?_⟩, hzO⟩
        rcases minor_nested T (hF O (Finset.mem_coe.1 hO)) (hF M hMF) with h1 | h1 | h1
        · exact absurd (h1 hzO) hz
        · exact absurd (hM.le_of_ge (Finset.mem_coe.1 hO) h1 hzO) hz
        · exact h1
      · rintro ⟨O, ⟨-, hd⟩, hzO⟩ hzM
        exact hd.le_bot ⟨hzO, hzM⟩
    rw [← isOpen_compl_iff, this]
    exact isOpen_sUnion fun O hO => (hF O hO.1).open
  exact minor_ne_univ T (hF M hMF) (hclopen.eq_univ ⟨y, hle hyO₀⟩)

/-- the branch class is not empty -/
lemma core_nonempty [CompactSpace Y] [PreconnectedSpace Y] [Nonempty Y] : (core T).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hcov : (univ : Set Y) ⊆ ⋃₀ {O | Minor T O} := by
    intro z _
    by_contra hz
    have : z ∈ core T := fun O hO hzO => hz ⟨O, hO, hzO⟩
    rw [hne] at this; exact this
  rw [sUnion_eq_iUnion] at hcov
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun O : {O | Minor T O} => (O : Set Y)) (fun O => O.2.open) hcov
  classical
  refine finite_not_cover T (F.image Subtype.val) ?_ ?_
  · intro O hO
    obtain ⟨O', -, rfl⟩ := Finset.mem_image.1 hO
    exact O'.2
  · refine univ_subset_iff.1 fun z hz => ?_
    obtain ⟨O, hO, hzO⟩ := mem_iUnion₂.1 (hF hz)
    exact ⟨O, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hO), hzO⟩

/-- the branch class is one equivalence class -/
lemma core_class {z} (hz : z ∈ core T) (w : Y) : w ∈ core T ↔ S.proj z = S.proj w := by
  constructor
  · intro hw
    rw [proj_eq]
    rintro γ hγ ⟨i, h1, h2⟩
    rcases minor_or T hγ i with h | h
    · exact hz _ h h1
    · exact hw _ h h2
  · rintro e O hO hw
    obtain ⟨⟨γ, hγ, i, rfl⟩, -⟩ := id hO
    exact hz _ hO (side_saturated hγ hw e.symm)

/-- each of the three sets is contained in a minority side -/
lemma exists_minor [T2Space Y] [CompactSpace Y] (a : Fin 3) : ∃ O, Minor T O ∧ T.t a ⊆ O := by
  obtain ⟨b, c, hab, hac, hbc, hall⟩ :
      ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ d, d = a ∨ d = b ∨ d = c := by
    revert a; decide
  have hda := S.disj _ (T.mem b) _ (T.mem a) fun h => hab (T.inj h).symm
  have hdc := S.disj _ (T.mem c) _ (T.mem a) fun h => hac (T.inj h).symm
  obtain ⟨i, hi⟩ : ∃ i, T.t b ⊆ S.side (T.t a) i := by
    obtain ⟨z, hz⟩ := (S.conn _ (T.mem b)).nonempty
    rcases mem_side_or (T.mem a) true (fun h => hda.le_bot ⟨hz, h⟩) with h | h
    · exact ⟨_, subset_side (T.mem a) (S.conn _ (T.mem b)).isPreconnected hda ⟨z, hz, h⟩⟩
    · exact ⟨_, subset_side (T.mem a) (S.conn _ (T.mem b)).isPreconnected hda ⟨z, hz, h⟩⟩
  have hc : T.t c ⊆ S.side (T.t a) i := by
    rcases subset_or_disjoint (T.mem a) (!i) (S.conn _ (T.mem c)).isPreconnected hdc with h | h
    · exact absurd ⟨i, hi, h⟩ (T.nosep a b c hab hac hbc)
    · intro z hz
      exact (mem_side_or (T.mem a) i fun h' => hdc.le_bot ⟨hz, h'⟩).resolve_right
        fun h' => h.le_bot ⟨hz, h'⟩
  obtain ⟨γ', h', k, h1, h2⟩ := S.approx _ (T.mem a) i (T.t b ∪ T.t c) (union_subset hi hc)
    ((S.closed _ (T.mem b)).isCompact.union (S.closed _ (T.mem c)).isCompact)
  refine ⟨_, ⟨⟨γ', h', k, rfl⟩, ?_⟩, h1⟩
  have only : ∀ d, T.t d ⊆ S.side γ' k → d = a := by
    intro d hd
    obtain ⟨z, hz⟩ := (S.conn _ (T.mem d)).nonempty
    rcases hall d with h | h | h
    · exact h
    · subst h
      exact absurd ⟨hd hz, h2 (Or.inl hz)⟩ (fun h3 => (side_disj' h' k).le_bot h3)
    · subst h
      exact absurd ⟨hd hz, h2 (Or.inr hz)⟩ (fun h3 => (side_disj' h' k).le_bot h3)
  intro d e hd he
  rw [only d hd, only e he]

/-- the union of the minority sides that contain the set number `a` -/
def region (T : Triple S) (a : Fin 3) : Set Y := ⋃₀ {O | Minor T O ∧ T.t a ⊆ O}

lemma region_open (a) : IsOpen (region T a) := isOpen_sUnion fun _ hO => hO.1.open

lemma subset_region [T2Space Y] [CompactSpace Y] (a) : T.t a ⊆ region T a := by
  obtain ⟨O, hO, h⟩ := exists_minor T a
  exact fun z hz => ⟨O, ⟨hO, h⟩, h hz⟩

lemma region_disj_core (a) : Disjoint (region T a) (core T) := by
  rw [disjoint_left]
  rintro z ⟨O, hO, hz⟩ hc
  exact hc O hO.1 hz

lemma region_disj {a b} (hab : a ≠ b) : Disjoint (region T a) (T.t b) := by
  rw [disjoint_left]
  rintro z ⟨O, ⟨hO, ha⟩, hz⟩ hzb
  obtain ⟨⟨γ, hγ, i, rfl⟩, h1⟩ := id hO
  rcases elem_subset_or_disjoint hγ (T.mem b) i with h | h
  · exact hab (h1 a b ha h)
  · exact h.le_bot ⟨hzb, hz⟩

/-- the complement of a region in the complement of the branch class is open -/
lemma region_compl_open (a) : IsOpen ((core T)ᶜ \ region T a) := by
  have : (core T)ᶜ \ region T a = ⋃₀ {O | Minor T O ∧ Disjoint O (region T a)} := by
    ext z
    constructor
    · rintro ⟨hz, hzr⟩
      have : ∃ O, Minor T O ∧ z ∈ O := by
        by_contra hh; push Not at hh; exact hz hh
      obtain ⟨O, hO, hzO⟩ := this
      refine ⟨O, ⟨hO, ?_⟩, hzO⟩
      rw [disjoint_left]
      rintro w hw ⟨O', ⟨hO', ha⟩, hw'⟩
      rcases minor_nested T hO hO' with h | h | h
      · exact hzr ⟨O', ⟨hO', ha⟩, h hzO⟩
      · exact hzr ⟨O, ⟨hO, ha.trans h⟩, hzO⟩
      · exact h.le_bot ⟨hw, hw'⟩
    · rintro ⟨O, ⟨hO, hd⟩, hz⟩
      exact ⟨fun hc => hc O hO hz, fun hr => hd.le_bot ⟨hz, hr⟩⟩
  rw [this]
  exact isOpen_sUnion fun O hO => hO.1.open

lemma region_saturated {a z w} (hz : z ∈ region T a) (e : S.proj z = S.proj w) :
    w ∈ region T a := by
  obtain ⟨O, ⟨hO, ha⟩, hz⟩ := hz
  obtain ⟨⟨γ, hγ, i, rfl⟩, -⟩ := id hO
  exact ⟨_, ⟨hO, ha⟩, side_saturated hγ hz e⟩

/-- **Existence of the branch point.** -/
theorem exists_branchPoint [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] :
    ∃ z ∈ core T, IsBranchPoint (S.proj z) := by
  have : Nonempty Y := ⟨(S.conn _ (T.mem 0)).nonempty.some⟩
  obtain ⟨z, hz⟩ := core_nonempty T
  refine ⟨z, hz, ?_⟩
  choose p hp using fun a => (S.conn _ (T.mem a)).nonempty
  have hpb : ∀ a, S.proj (p a) ≠ S.proj z := fun a h =>
    (region_disj_core T a).le_bot ⟨subset_region T a (hp a), (core_class T hz _).2 h.symm⟩
  have hquot : IsQuotientMap S.proj := isQuotientMap_quotient_mk'
  have key : ∀ a b, a ≠ b → connectedComponentIn {S.proj z}ᶜ (S.proj (p a)) ≠
      connectedComponentIn {S.proj z}ᶜ (S.proj (p b)) := by
    intro a b hab hcc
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
    have hsub : connectedComponentIn {S.proj z}ᶜ (S.proj (p a)) ⊆ U := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union oU oV dUV ?_
        ⟨_, mem_connectedComponentIn (hpb a), ⟨p a, subset_region T a (hp a), rfl⟩⟩
      refine (connectedComponentIn_subset _ _).trans ?_
      intro x hx
      obtain ⟨w, rfl⟩ := Quotient.exists_rep x
      by_cases hw : w ∈ region T a
      · exact Or.inl ⟨w, hw, rfl⟩
      · refine Or.inr ⟨w, ⟨fun hc => hx ?_, hw⟩, rfl⟩
        exact ((core_class T hz w).1 hc).symm
    have hb : S.proj (p b) ∈ U := hsub (hcc ▸ mem_connectedComponentIn (hpb b))
    have : p b ∈ S.proj ⁻¹' U := hb
    rw [preU] at this
    exact (region_disj T hab).le_bot ⟨this, hp b⟩
  exact ⟨_, _, _, hpb 0, hpb 1, hpb 2, key 0 1 (by decide), key 0 2 (by decide),
    key 1 2 (by decide)⟩

/-- **Different branch points.** If an element of `Γ` separates two triples, the branch classes
are different. -/
theorem core_ne [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] {T T' : Triple S} {δ}
    (hδ : δ ∈ S.Γ) {i : Bool} (h : ∀ a, T.t a ⊆ S.side δ i) (h' : ∀ a, T'.t a ⊆ S.side δ (!i))
    {z z'} (hz : z ∈ core T) (hz' : z' ∈ core T') : S.proj z ≠ S.proj z' := by
  intro e
  have nonE : ∀ (U : Triple S) (a : Fin 3) (j : Bool), U.t a ⊆ S.side δ j →
      ¬ U.t a ⊆ S.side δ (!j) := by
    intro U a j h1 h2
    obtain ⟨x, hx⟩ := (S.conn _ (U.mem a)).nonempty
    exact (side_disj' hδ j).le_bot ⟨h1 hx, h2 hx⟩
  have m1 : Minor T (S.side δ (!i)) :=
    ⟨⟨δ, hδ, _, rfl⟩, fun a _ ha _ => absurd ha (nonE T a i (h a))⟩
  have m2 : Minor T' (S.side δ i) :=
    ⟨⟨δ, hδ, _, rfl⟩, fun a _ ha _ => absurd ha (by simpa using nonE T' a (!i) (h' a))⟩
  -- the common class is `δ`
  have hzδ : z ∈ δ := by
    by_contra hcon
    rcases mem_side_or hδ i hcon with h1 | h1
    · exact hz' _ m2 (side_saturated hδ h1 e)
    · exact hz _ m1 h1
  have hδcore : δ ⊆ core T := by
    intro w hw
    rw [core_class T hz w, proj_eq]
    rintro γ hγ ⟨j, h1, h2⟩
    rcases elem_subset_or_disjoint hγ hδ j with h3 | h3
    · exact (side_disj' hγ j).le_bot ⟨h3 hw, h2⟩
    · exact h3.le_bot ⟨hzδ, h1⟩
  -- the connected side `i` of `δ` contains the triple and does not meet the core
  have hside : Disjoint (S.side δ i) (core T) := by
    rw [disjoint_left]
    intro w hw hwc
    exact not_mem_of_side hδ (side_saturated hδ hw
      (((core_class T hz w).1 hwc).symm)) hzδ
  have hsub : S.side δ i ⊆ region T 0 := by
    refine (S.side_conn δ hδ i).isPreconnected.subset_left_of_subset_union (region_open T 0)
      (region_compl_open T 0) (disjoint_left.2 fun x hx hx' => hx'.2 hx) ?_ ?_
    · intro w hw
      by_cases hr : w ∈ region T 0
      · exact Or.inl hr
      · exact Or.inr ⟨fun hc => hside.le_bot ⟨hw, hc⟩, hr⟩
    · obtain ⟨x, hx⟩ := (S.conn _ (T.mem 0)).nonempty
      exact ⟨x, h 0 hx, subset_region T 0 hx⟩
  obtain ⟨x, hx⟩ := (S.conn _ (T.mem 1)).nonempty
  exact (region_disj T (a := 0) (b := 1) (by decide)).le_bot ⟨hsub (h 1 hx), hx⟩

end SepFamily
end HenonTree
