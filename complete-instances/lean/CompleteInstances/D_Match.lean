import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace CompleteInstances

section Lines

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A line: a 3-subset `{x,y,z}` with `x + y + z = 0`. -/
def IsLine (ℓ : Finset G) : Prop :=
  ∃ x y z : G, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ℓ = {x, y, z} ∧ x + y + z = 0

/-- An induced matching: pairwise disjoint lines, and every line contained in their union is one of
them. -/
def IsIndMatch (M : Finset (Finset G)) : Prop :=
  (∀ ℓ ∈ M, IsLine ℓ) ∧ (∀ ℓ ∈ M, ∀ ℓ' ∈ M, ℓ ≠ ℓ' → Disjoint ℓ ℓ') ∧
  ∀ ℓ, IsLine ℓ → (∀ x ∈ ℓ, ∃ ℓ' ∈ M, x ∈ ℓ') → ℓ ∈ M

/-- A tri-coloured sum-free family, given as a finite set of triples `(a,b,c)`:
`a_i + b_j + c_l = 0 ↔ i = j = l`. (An indexed family with this property has pairwise distinct
triples, see `IsTCFam.injective`, so this is the same notion.) -/
def IsTC (S : Finset (G × G × G)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ S, (s.1 + t.2.1 + u.2.2 = 0 ↔ (s = t ∧ t = u))

/-- Indexed version of a tri-coloured sum-free family. -/
def IsTCFam {ι : Type*} (a b c : ι → G) : Prop :=
  ∀ i j l, a i + b j + c l = 0 ↔ (i = j ∧ j = l)

theorem IsTCFam.injective {ι : Type*} {a b c : ι → G} (h : IsTCFam a b c) :
    Function.Injective (fun i => (a i, b i, c i)) := by
  intro i j hij
  simp only [Prod.mk.injEq] at hij
  have := (h j i i).1 (by rw [← hij.1]; exact ((h i i i).2 ⟨rfl, rfl⟩))
  exact this.1.symm

/-- The indexed and the finset formulations agree. -/
theorem isTC_image_iff {ι : Type*} [Fintype ι] {a b c : ι → G} :
    IsTCFam a b c ↔ (Function.Injective (fun i => (a i, b i, c i)) ∧
      IsTC ((univ : Finset ι).image fun i => (a i, b i, c i))) := by
  constructor
  · intro h
    refine ⟨h.injective, ?_⟩
    intro s hs t ht u hu
    simp only [mem_image, mem_univ, true_and] at hs ht hu
    obtain ⟨i, rfl⟩ := hs; obtain ⟨j, rfl⟩ := ht; obtain ⟨l, rfl⟩ := hu
    rw [h i j l]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨h.injective h1, h.injective h2⟩
  · rintro ⟨hinj, h⟩ i j l
    have := h _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j)) _
      (mem_image_of_mem _ (mem_univ l))
    simp only at this
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hinj h1, hinj h2⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- A cap: a set containing no line. -/
def IsCap (X : Finset G) : Prop := ∀ ℓ ⊆ X, ¬ IsLine ℓ

/-- `f ℓ : Fin 3 → G` lists the points of each line `ℓ ∈ M` (an ordering of the line). -/
def IsOrd (M : Finset (Finset G)) (f : Finset G → Fin 3 → G) : Prop :=
  ∀ ℓ ∈ M, Function.Injective (f ℓ) ∧ ∀ x, x ∈ ℓ ↔ ∃ k, f ℓ k = x

lemma IsOrd.mem {M : Finset (Finset G)} {f} (hf : IsOrd M f) {ℓ} (hℓ : ℓ ∈ M) (k : Fin 3) :
    f ℓ k ∈ ℓ := ((hf ℓ hℓ).2 _).2 ⟨k, rfl⟩

lemma IsOrd.eq_set {M : Finset (Finset G)} {f} (hf : IsOrd M f) {ℓ} (hℓ : ℓ ∈ M) :
    ℓ = {f ℓ 0, f ℓ 1, f ℓ 2} := by
  ext x
  rw [(hf ℓ hℓ).2 x]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩; fin_cases k <;> simp
  · rintro (h | h | h) <;> exact ⟨_, h.symm⟩

lemma IsLine.sum_eq {ℓ : Finset G} (h : IsLine ℓ) {a b c : G} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hℓ : ℓ = {a, b, c}) : a + b + c = 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl, hs⟩ := h
  have e1 : ({a, b, c} : Finset G).sum id = a + b + c := by
    rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]; simp [add_assoc]
  have e2 : ({x, y, z} : Finset G).sum id = x + y + z := by
    rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]; simp [add_assoc]
  rw [← e1, ← hℓ, e2, hs]

lemma IsOrd.sum {M : Finset (Finset G)} {f} (hM : ∀ ℓ ∈ M, IsLine ℓ) (hf : IsOrd M f) {ℓ}
    (hℓ : ℓ ∈ M) : f ℓ 0 + f ℓ 1 + f ℓ 2 = 0 :=
  (hM ℓ hℓ).sum_eq (fun h => by simpa using (hf ℓ hℓ).1 h) (fun h => by simpa using (hf ℓ hℓ).1 h)
    (fun h => by simpa using (hf ℓ hℓ).1 h) (hf.eq_set hℓ)

/-- Every family of lines has an ordering. -/
lemma exists_ord (M : Finset (Finset G)) (hM : ∀ ℓ ∈ M, IsLine ℓ) : ∃ f, IsOrd M f := by
  classical
  have key : ∀ ℓ ∈ M, ∃ g : Fin 3 → G, Function.Injective g ∧ ∀ x, x ∈ ℓ ↔ ∃ k, g k = x := by
    intro ℓ hℓ
    obtain ⟨x, y, z, h1, h2, h3, rfl, -⟩ := hM ℓ hℓ
    refine ⟨![x, y, z], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro w
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      · rintro ⟨k, rfl⟩; fin_cases k <;> simp
  choose g hg using key
  exact ⟨fun ℓ => if h : ℓ ∈ M then g ℓ h else fun _ => 0, fun ℓ hℓ => by
    simp only [hℓ, dite_true]; exact hg ℓ hℓ⟩

/-- `lem:im`(i): an induced matching, each line listed in an arbitrary order, is a tri-coloured
sum-free family (and the listing map is injective). -/
theorem im_i {M : Finset (Finset G)} (hM : IsIndMatch M) {f : Finset G → Fin 3 → G}
    (hf : IsOrd M f) :
    IsTC (M.image fun ℓ => (f ℓ 0, f ℓ 1, f ℓ 2)) ∧
      (M.image fun ℓ => (f ℓ 0, f ℓ 1, f ℓ 2)).card = M.card := by
  have hinj : Set.InjOn (fun ℓ => (f ℓ 0, f ℓ 1, f ℓ 2)) M := by
    intro ℓ hℓ ℓ' hℓ' h
    simp only [Prod.mk.injEq] at h
    rw [hf.eq_set hℓ, hf.eq_set hℓ', h.1, h.2.1, h.2.2]
  refine ⟨?_, card_image_of_injOn hinj⟩
  -- a point lying in two lines of `M` determines the line
  have uniq : ∀ ℓ ∈ M, ∀ ℓ' ∈ M, ∀ x, x ∈ ℓ → x ∈ ℓ' → ℓ = ℓ' := by
    intro ℓ hℓ ℓ' hℓ' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (hM.2.1 ℓ hℓ ℓ' hℓ' hne) hx hx'
  have dist : ∀ ℓ ∈ M, ∀ ℓ' ∈ M, ∀ i j : Fin 3, i ≠ j → f ℓ i ≠ f ℓ' j := by
    intro ℓ hℓ ℓ' hℓ' i j hij h
    have := uniq ℓ hℓ ℓ' hℓ' _ (hf.mem hℓ i) (h ▸ hf.mem hℓ' j)
    subst this
    exact hij ((hf ℓ hℓ).1 h)
  intro s hs t ht u hu
  simp only [mem_image] at hs ht hu
  obtain ⟨ℓ1, h1, rfl⟩ := hs; obtain ⟨ℓ2, h2, rfl⟩ := ht; obtain ⟨ℓ3, h3, rfl⟩ := hu
  simp only
  constructor
  · intro hsum
    have d12 := dist ℓ1 h1 ℓ2 h2 0 1 (by decide)
    have d13 := dist ℓ1 h1 ℓ3 h3 0 2 (by decide)
    have d23 := dist ℓ2 h2 ℓ3 h3 1 2 (by decide)
    have hline : IsLine ({f ℓ1 0, f ℓ2 1, f ℓ3 2} : Finset G) :=
      ⟨_, _, _, d12, d13, d23, rfl, hsum⟩
    have hmem := hM.2.2 _ hline (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨_, h1, hf.mem h1 0⟩, ⟨_, h2, hf.mem h2 1⟩, ⟨_, h3, hf.mem h3 2⟩])
    have e1 := uniq _ hmem _ h1 (f ℓ1 0) (by simp) (hf.mem h1 0)
    have e2 := uniq _ hmem _ h2 (f ℓ2 1) (by simp) (hf.mem h2 1)
    have e3 := uniq _ hmem _ h3 (f ℓ3 2) (by simp) (hf.mem h3 2)
    obtain rfl : ℓ1 = ℓ2 := e1.symm.trans e2
    obtain rfl : ℓ1 = ℓ3 := e1.symm.trans e3
    exact ⟨rfl, rfl⟩
  · rintro ⟨h12, h23⟩
    rw [Prod.mk.injEq, Prod.mk.injEq] at h12 h23
    rw [h12.1, ← h23.2.2]
    exact hf.sum hM.1 h2


lemma IsTC.eq_of_fst {S : Finset (G × G × G)} (h : IsTC S) {s t} (hs : s ∈ S) (ht : t ∈ S)
    (e : s.1 = t.1) : s = t :=
  ((h s hs t ht t ht).1 (by rw [e]; exact (h t ht t ht t ht).2 ⟨rfl, rfl⟩)).1

lemma IsTC.eq_of_snd {S : Finset (G × G × G)} (h : IsTC S) {s t} (hs : s ∈ S) (ht : t ∈ S)
    (e : s.2.1 = t.2.1) : s = t :=
  ((h t ht s hs t ht).1 (by rw [e]; exact (h t ht t ht t ht).2 ⟨rfl, rfl⟩)).1.symm

lemma IsTC.eq_of_thd {S : Finset (G × G × G)} (h : IsTC S) {s t} (hs : s ∈ S) (ht : t ∈ S)
    (e : s.2.2 = t.2.2) : s = t :=
  ((h t ht t ht s hs).1 (by rw [e]; exact (h t ht t ht t ht).2 ⟨rfl, rfl⟩)).2.symm

lemma IsTC.sum {S : Finset (G × G × G)} (h : IsTC S) {s} (hs : s ∈ S) : s.1 + s.2.1 + s.2.2 = 0 :=
  (h s hs s hs s hs).2 ⟨rfl, rfl⟩

/-- Injective additive maps carry lines to lines. -/
lemma IsLine.map {G' : Type*} [AddCommGroup G'] [DecidableEq G'] (φ : G →+ G')
    (hφ : Function.Injective φ) {ℓ : Finset G} (h : IsLine ℓ) : IsLine (ℓ.image φ) := by
  obtain ⟨x, y, z, h1, h2, h3, rfl, hs⟩ := h
  refine ⟨φ x, φ y, φ z, hφ.ne h1, hφ.ne h2, hφ.ne h3, by simp [image_insert], ?_⟩
  rw [← map_add, ← map_add, hs, map_zero]

lemma isLine_of_map {G' : Type*} [AddCommGroup G'] [DecidableEq G'] (φ : G →+ G')
    (hφ : Function.Injective φ) {ℓ' : Finset G'} (h : IsLine ℓ') {X : Finset G}
    (hX : ∀ x ∈ ℓ', ∃ g ∈ X, φ g = x) : ∃ ℓ ⊆ X, IsLine ℓ ∧ ℓ.image φ = ℓ' := by
  obtain ⟨x, y, z, h1, h2, h3, rfl, hs⟩ := h
  obtain ⟨a, ha, rfl⟩ := hX x (by simp)
  obtain ⟨b, hb, rfl⟩ := hX y (by simp)
  obtain ⟨c, hc, rfl⟩ := hX z (by simp)
  refine ⟨{a, b, c}, ?_, ⟨a, b, c, fun e => h1 (e ▸ rfl), fun e => h2 (e ▸ rfl),
    fun e => h3 (e ▸ rfl), rfl, hφ (by rw [map_add, map_add, hs, map_zero])⟩, by simp [image_insert]⟩
  intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption

end Lines

/-! ## The three extremal functions -/

section Extremal

variable (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
/-- Largest size of an induced matching (`m_p(d)` for `G = 𝔽_p^d`). -/
noncomputable def mG : ℕ := ((univ : Finset (Finset (Finset G))).filter IsIndMatch).sup card

open Classical in
/-- Largest size of a tri-coloured sum-free family (`tc_p(d)` for `G = 𝔽_p^d`). -/
noncomputable def tcG : ℕ := ((univ : Finset (Finset (G × G × G))).filter IsTC).sup card

open Classical in
/-- Largest size of a cap (`r_3(d)` for `G = 𝔽_3^d`). -/
noncomputable def rG : ℕ := ((univ : Finset (Finset G)).filter IsCap).sup card

variable {G}

lemma le_mG {M : Finset (Finset G)} (h : IsIndMatch M) : M.card ≤ mG G := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma le_tcG {S : Finset (G × G × G)} (h : IsTC S) : S.card ≤ tcG G := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma le_rG {X : Finset G} (h : IsCap X) : X.card ≤ rG G := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma isIndMatch_empty : IsIndMatch (∅ : Finset (Finset G)) := by
  refine ⟨by simp, by simp, fun ℓ hℓ h => ?_⟩
  obtain ⟨x, _, _, -, -, -, rfl, -⟩ := hℓ
  obtain ⟨_, h, -⟩ := h x (by simp)
  simp at h

lemma exists_mG : ∃ M : Finset (Finset G), IsIndMatch M ∧ M.card = mG G := by
  classical
  obtain ⟨M, hM, he⟩ := exists_mem_eq_sup ((univ : Finset (Finset (Finset G))).filter IsIndMatch)
    ⟨∅, mem_filter.2 ⟨mem_univ _, isIndMatch_empty⟩⟩ card
  exact ⟨M, (mem_filter.1 hM).2, by unfold mG; convert he.symm⟩

lemma exists_tcG : ∃ S : Finset (G × G × G), IsTC S ∧ S.card = tcG G := by
  classical
  obtain ⟨S, hS, he⟩ := exists_mem_eq_sup ((univ : Finset (Finset (G × G × G))).filter IsTC)
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsTC]⟩⟩ card
  exact ⟨S, (mem_filter.1 hS).2, by unfold tcG; convert he.symm⟩

lemma exists_rG : ∃ X : Finset G, IsCap X ∧ X.card = rG G := by
  classical
  obtain ⟨X, hX, he⟩ := exists_mem_eq_sup ((univ : Finset (Finset G)).filter IsCap)
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun ℓ hℓ hl => by
      obtain ⟨x, _, _, -, -, -, rfl, -⟩ := hl; simpa using hℓ (by simp : x ∈ ({x, _, _} : Finset G))⟩⟩ card
  exact ⟨X, (mem_filter.1 hX).2, by unfold rG; convert he.symm⟩

/-- `lem:im`(i), consequence: `m_p(d) ≤ tc_p(d)`. -/
theorem mG_le_tcG : mG G ≤ tcG G := by
  obtain ⟨M, hM, hc⟩ := exists_mG (G := G)
  obtain ⟨f, hf⟩ := exists_ord M hM.1
  obtain ⟨h1, h2⟩ := im_i hM hf
  rw [← hc, ← h2]; exact le_tcG h1


end Extremal

section Transport

variable {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup G'] [Fintype G'] [DecidableEq G'] (φ : G →+ G') (hφ : Function.Injective φ)
include hφ

lemma IsIndMatch.map {M : Finset (Finset G)} (hM : IsIndMatch M) :
    IsIndMatch (M.image fun ℓ => ℓ.image φ) := by
  have himg : Function.Injective fun ℓ : Finset G => ℓ.image φ := Finset.image_injective hφ
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ' h; obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 h; exact (hM.1 ℓ hℓ).map φ hφ
  · intro a ha b hb hab
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 ha; obtain ⟨ℓ', hℓ', rfl⟩ := mem_image.1 hb
    have hne : ℓ ≠ ℓ' := fun e => hab (e ▸ rfl)
    exact (disjoint_image hφ).2 (hM.2.1 ℓ hℓ ℓ' hℓ' hne)
  · intro ℓ' hl hcov
    have : ∀ x ∈ ℓ', ∃ g ∈ M.biUnion id, φ g = x := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := hcov x hx
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 ha
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hxa
      exact ⟨g, mem_biUnion.2 ⟨ℓ, hℓ, hg⟩, rfl⟩
    obtain ⟨ℓ, hsub, hl', rfl⟩ := isLine_of_map φ hφ hl this
    refine mem_image_of_mem _ (hM.2.2 ℓ hl' fun x hx => ?_)
    obtain ⟨a, ha, hx⟩ := mem_biUnion.1 (hsub hx)
    exact ⟨a, ha, hx⟩

lemma mG_le_of_injective : mG G ≤ mG G' := by
  obtain ⟨M, hM, hc⟩ := exists_mG (G := G)
  have himg : Function.Injective fun ℓ : Finset G => ℓ.image φ := Finset.image_injective hφ
  rw [← hc, ← card_image_of_injective M himg]
  exact le_mG (hM.map φ hφ)

lemma tcG_le_of_injective : tcG G ≤ tcG G' := by
  obtain ⟨S, hS, hc⟩ := exists_tcG (G := G)
  let F : G × G × G → G' × G' × G' := fun t => (φ t.1, φ t.2.1, φ t.2.2)
  have hF : Function.Injective F := by
    intro a b h; simp only [F, Prod.mk.injEq] at h
    exact Prod.ext (hφ h.1) (Prod.ext (hφ h.2.1) (hφ h.2.2))
  rw [← hc, ← card_image_of_injective S hF]
  apply le_tcG
  intro s hs t ht u hu
  obtain ⟨s, hs', rfl⟩ := mem_image.1 hs; obtain ⟨t, ht', rfl⟩ := mem_image.1 ht
  obtain ⟨u, hu', rfl⟩ := mem_image.1 hu
  show φ s.1 + φ t.2.1 + φ u.2.2 = 0 ↔ F s = F t ∧ F t = F u
  rw [hF.eq_iff, hF.eq_iff, ← hS s hs' t ht' u hu', ← map_add, ← map_add]
  exact ⟨fun h => hφ (h.trans (map_zero φ).symm), fun h => h ▸ map_zero φ⟩

lemma rG_le_of_injective : rG G ≤ rG G' := by
  obtain ⟨X, hX, hc⟩ := exists_rG (G := G)
  rw [← hc, ← card_image_of_injective X hφ]
  apply le_rG
  intro ℓ' hsub hl
  obtain ⟨ℓ, hℓ, hl', -⟩ := isLine_of_map φ hφ hl (fun x hx => mem_image.1 (hsub hx))
  exact hX ℓ hℓ hl'

end Transport

lemma mG_congr {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G'] (e : G ≃+ G') : mG G = mG G' :=
  le_antisymm (mG_le_of_injective e.toAddMonoidHom e.injective)
    (mG_le_of_injective e.symm.toAddMonoidHom e.symm.injective)

lemma tcG_congr {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G'] (e : G ≃+ G') : tcG G = tcG G' :=
  le_antisymm (tcG_le_of_injective e.toAddMonoidHom e.injective)
    (tcG_le_of_injective e.symm.toAddMonoidHom e.symm.injective)

lemma rG_congr {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G'] (e : G ≃+ G') : rG G = rG G' :=
  le_antisymm (rG_le_of_injective e.toAddMonoidHom e.injective)
    (rG_le_of_injective e.symm.toAddMonoidHom e.symm.injective)

/-! ## `lem:im`(ii): from tri-coloured families to induced matchings (`p ≠ 3`) -/

section ImII

variable {K H : Type*} [CommRing K] [AddCommGroup H] [DecidableEq K] [DecidableEq H]

/-- The three points `A = (1,0,a)`, `B = (0,1,b)`, `C = (-1,-1,c)`. -/
def ptA (t : H × H × H) : K × K × H := (1, 0, t.1)
def ptB (t : H × H × H) : K × K × H := (0, 1, t.2.1)
def ptC (t : H × H × H) : K × K × H := (-1, -1, t.2.2)

/-- The line `{A_t, B_t, C_t}`. -/
def lineII (t : H × H × H) : Finset (K × K × H) := {ptA t, ptB t, ptC t}

variable (h1 : (1 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h1 h3

omit h3 in
lemma ptAB_ne (s t : H × H × H) : (ptA s : K × K × H) ≠ ptB t := fun e => h1 (congrArg Prod.fst e)
omit h3 in
lemma ptAC_ne (s t : H × H × H) : (ptA s : K × K × H) ≠ ptC t := fun e => h1 (by
  have := congrArg (fun x => x.2.1) e; simp [ptA, ptC] at this; exact this)
omit h3 in
lemma ptBC_ne (s t : H × H × H) : (ptB s : K × K × H) ≠ ptC t := fun e => h1 (by
  have := congrArg (fun x => x.1) e; simp [ptB, ptC] at this; exact this)

lemma mem_sigma_cases {S : Finset (H × H × H)} {x : K × K × H}
    (hx : ∃ ℓ ∈ S.image (lineII (K := K)), x ∈ ℓ) :
    ∃ s ∈ S, x = ptA s ∨ x = ptB s ∨ x = ptC s := by
  obtain ⟨ℓ, hℓ, hx⟩ := hx
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hℓ
  simp only [lineII, mem_insert, mem_singleton] at hx
  exact ⟨s, hs, hx⟩

/-- `lem:im`(ii): for `p ≠ 3` (here: any commutative ring with `1 ≠ 0`, `3 ≠ 0`, e.g. `𝔽_p`, `p ≠ 3`),
the lines `{A_i, B_i, C_i}` built from a tri-coloured sum-free family form an induced matching. -/
theorem im_ii {S : Finset (H × H × H)} (hS : IsTC S) :
    IsIndMatch (S.image (lineII (K := K))) ∧ (S.image (lineII (K := K))).card = S.card := by
  have hinj : Set.InjOn (lineII (K := K)) (S : Set (H × H × H)) := by
    intro s hs t ht e
    have : ptA s ∈ lineII (K := K) t := by rw [← e]; simp [lineII]
    simp only [lineII, mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact hS.eq_of_fst hs ht (congrArg (fun x => x.2.2) h)
    · exact absurd h (ptAB_ne h1 s t)
    · exact absurd h (ptAC_ne h1 s t)
  refine ⟨⟨?_, ?_, ?_⟩, card_image_of_injOn hinj⟩
  · intro ℓ hℓ
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hℓ
    refine ⟨_, _, _, ptAB_ne h1 s s, ptAC_ne h1 s s, ptBC_ne h1 s s, rfl, ?_⟩
    have := hS.sum hs
    simp only [ptA, ptB, ptC, Prod.mk_add_mk, Prod.mk_eq_zero]
    exact ⟨by ring, by ring, this⟩
  · intro a ha b hb hab
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha; obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
    have hst : s ≠ t := fun e => hab (e ▸ rfl)
    rw [Finset.disjoint_left]
    intro x hxs hxt
    simp only [lineII, mem_insert, mem_singleton] at hxs hxt
    rcases hxs with rfl | rfl | rfl <;> rcases hxt with h | h | h
    · exact hst (hS.eq_of_fst hs ht (congrArg (fun x => x.2.2) h))
    · exact ptAB_ne h1 s t h
    · exact ptAC_ne h1 s t h
    · exact ptAB_ne h1 t s h.symm
    · exact hst (hS.eq_of_snd hs ht (congrArg (fun x => x.2.2) h))
    · exact ptBC_ne h1 s t h
    · exact ptAC_ne h1 t s h.symm
    · exact ptBC_ne h1 t s h.symm
    · exact hst (hS.eq_of_thd hs ht (congrArg (fun x => x.2.2) h))
  · intro ℓ hl hcov
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl, hsum⟩ := hl
    obtain ⟨s, hs, hx⟩ := mem_sigma_cases h1 h3 (hcov x (by simp))
    obtain ⟨t, ht, hy⟩ := mem_sigma_cases h1 h3 (hcov y (by simp))
    obtain ⟨u, hu, hz⟩ := mem_sigma_cases h1 h3 (hcov z (by simp))
    have good : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 + b.2.1 + c.2.2 = 0 → a = b ∧ b = c :=
      fun a ha b hb c hc => (hS a ha b hb c hc).1
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      ( have e1 := congrArg (fun x => x.1) hsum
        have e2 := congrArg (fun x => x.2.1) hsum
        have e3 := congrArg (fun x => x.2.2) hsum
        simp only [ptA, ptB, ptC, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
        first
          | exact absurd (by linear_combination e1) h1
          | exact absurd (by linear_combination -e1) h1
          | exact absurd (by linear_combination e2) h1
          | exact absurd (by linear_combination -e2) h1
          | exact absurd (by linear_combination e1) h3
          | exact absurd (by linear_combination -e1) h3
          | exact absurd (by linear_combination e2) h3
          | exact absurd (by linear_combination -e2) h3
          | skip)
    · obtain ⟨rfl, rfl⟩ := good s hs t ht u hu e3
      exact mem_image.2 ⟨s, hs, by ext w; simp [lineII]⟩
    · obtain ⟨rfl, rfl⟩ := good s hs u hu t ht (by rw [← e3]; abel)
      exact mem_image.2 ⟨s, hs, by ext w; simp [lineII]; try tauto⟩
    · obtain ⟨rfl, rfl⟩ := good t ht s hs u hu (by rw [← e3]; abel)
      exact mem_image.2 ⟨t, ht, by ext w; simp [lineII]; try tauto⟩
    · obtain ⟨rfl, rfl⟩ := good u hu s hs t ht (by rw [← e3]; abel)
      exact mem_image.2 ⟨u, hu, by ext w; simp [lineII]; try tauto⟩
    · obtain ⟨rfl, rfl⟩ := good t ht u hu s hs (by rw [← e3]; abel)
      exact mem_image.2 ⟨t, ht, by ext w; simp [lineII]; try tauto⟩
    · obtain ⟨rfl, rfl⟩ := good u hu t ht s hs (by rw [← e3]; abel)
      exact mem_image.2 ⟨u, hu, by ext w; simp [lineII]; try tauto⟩

/-- `lem:im`(ii), last assertion: the union `Σ` of these lines does not contain `0` and contains no
two points `x, y` with `y = -2x`. -/
theorem im_ii_extra {S : Finset (H × H × H)} {x y : K × K × H}
    (hx : ∃ ℓ ∈ S.image (lineII (K := K)), x ∈ ℓ) (hy : ∃ ℓ ∈ S.image (lineII (K := K)), y ∈ ℓ) :
    x ≠ 0 ∧ y ≠ -2 • x := by
  obtain ⟨s, -, hx⟩ := mem_sigma_cases h1 h3 hx
  obtain ⟨t, -, hy⟩ := mem_sigma_cases h1 h3 hy
  constructor
  · rcases hx with rfl | rfl | rfl <;> intro e <;>
    · have e1 := congrArg (fun x => x.1) e
      have e2 := congrArg (fun x => x.2.1) e
      simp only [ptA, ptB, ptC, Prod.fst_zero, Prod.snd_zero] at e1 e2
      first
        | exact h1 e1 | exact h1 e2 | exact h1 (by linear_combination -e1)
  · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> intro e <;>
    · have e1 := congrArg (fun x => x.1) e
      have e2 := congrArg (fun x => x.2.1) e
      simp only [ptA, ptB, ptC, Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul] at e1 e2
      first
        | exact h1 (by linear_combination e1) | exact h1 (by linear_combination -e1)
        | exact h1 (by linear_combination e2) | exact h1 (by linear_combination -e2)
        | exact h3 (by linear_combination e1) | exact h3 (by linear_combination -e1)
        | exact h3 (by linear_combination e2) | exact h3 (by linear_combination -e2)
        | exact h1 (by linear_combination e1 - e2) | exact h1 (by linear_combination e2 - e1)

end ImII

/-! ## `lem:im`(iii) -/

section ImIII

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `lem:im`(iii), first part (any abelian group): removing one point from each line of an induced
matching leaves a cap with `2|M|` points. -/
theorem im_iii_cap {M : Finset (Finset G)} (hM : IsIndMatch M) {f : Finset G → Fin 3 → G}
    (hf : IsOrd M f) : IsCap (M.biUnion fun ℓ => ℓ.erase (f ℓ 0)) ∧
      (M.biUnion fun ℓ => ℓ.erase (f ℓ 0)).card = 2 * M.card := by
  have uniq : ∀ ℓ ∈ M, ∀ ℓ' ∈ M, ∀ x, x ∈ ℓ → x ∈ ℓ' → ℓ = ℓ' := by
    intro ℓ hℓ ℓ' hℓ' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (hM.2.1 ℓ hℓ ℓ' hℓ' hne) hx hx'
  constructor
  · intro ℓ hsub hl
    have hmem : ℓ ∈ M := hM.2.2 ℓ hl fun x hx => by
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 (hsub hx)
      exact ⟨a, ha, mem_of_mem_erase hxa⟩
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 (hsub (hf.mem hmem 0))
    have := uniq _ hmem _ ha _ (hf.mem hmem 0) (mem_of_mem_erase hxa)
    subst this
    simp at hxa
  · rw [card_biUnion]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun ℓ hℓ => ?_
      obtain ⟨x, y, z, h1, h2, h3, rfl, -⟩ := hM.1 ℓ hℓ
      rw [card_erase_of_mem (hf.mem hℓ 0), card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩]
    · intro a ha b hb hab
      exact disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _)
        (hM.2.1 a ha b hb hab))

/-- `lem:im`(iii), first inequality: `2 m(G) ≤ r(G)`. -/
theorem two_mG_le_rG [Fintype G] : 2 * mG G ≤ rG G := by
  obtain ⟨M, hM, hc⟩ := exists_mG (G := G)
  obtain ⟨f, hf⟩ := exists_ord M hM.1
  obtain ⟨h1, h2⟩ := im_iii_cap hM hf
  rw [← hc, ← h2]; exact le_rG h1

lemma three_cases {H : Type*} [AddCommGroup H] (h3 : ∀ x : H, x + x + x = 0) {x y z : H}
    (h : x + y + z = 0) : (x = y ∧ y = z) ∨ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  by_cases hxy : x = y
  · subst hxy; left; refine ⟨rfl, ?_⟩
    calc x = (x + x + x) - (x + x + z) + z := by abel
      _ = z := by rw [h3 x, h]; abel
  by_cases hxz : x = z
  · subst hxz
    exfalso; apply hxy
    calc x = (x + x + x) - (x + y + x) + y := by abel
      _ = y := by rw [h3 x, h]; abel
  by_cases hyz : y = z
  · subst hyz
    exfalso; apply hxy
    calc x = (x + y + y) - (y + y + y) + y := by abel
      _ = y := by rw [h3 y, h]; abel
  exact Or.inr ⟨hxy, hxz, hyz⟩

end ImIII

section ImIIIb

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

omit [DecidableEq H] in
@[local simp] lemma z3_12 : (1 : ZMod 3) ≠ 2 := by decide
omit [DecidableEq H] in
@[local simp] lemma z3_02 : (0 : ZMod 3) ≠ 2 := by decide
omit [DecidableEq H] in
@[local simp] lemma z3_21 : (2 : ZMod 3) ≠ 1 := by decide
omit [DecidableEq H] in
@[local simp] lemma z3_20 : (2 : ZMod 3) ≠ 0 := by decide

/-- The line `{(1,0,x), (0,1,x), (2,2,x)}` of `𝔽_3² × H`. -/
def line3 (x : H) : Finset (ZMod 3 × ZMod 3 × H) := {(1, 0, x), (0, 1, x), (2, 2, x)}

/-- `lem:im`(iii), second part: for a cap `X` of a group `H` of exponent `3` (e.g. `𝔽_3^d`), the lines
`{(1,0,x),(0,1,x),(2,2,x)}`, `x ∈ X`, form an induced matching of `𝔽_3² × H`. -/
theorem im_iii_match (h3 : ∀ x : H, x + x + x = 0) {X : Finset H} (hX : IsCap X) :
    IsIndMatch (X.image line3) ∧ (X.image line3).card = X.card := by
  have hinj : Set.InjOn (line3 (H := H)) (X : Set H) := by
    intro s _ t _ e
    have : ((1 : ZMod 3), (0 : ZMod 3), s) ∈ line3 t := by rw [← e]; simp [line3]
    simp [line3] at this
    exact this
  refine ⟨⟨?_, ?_, ?_⟩, card_image_of_injOn hinj⟩
  · intro ℓ hℓ
    obtain ⟨s, -, rfl⟩ := mem_image.1 hℓ
    refine ⟨_, _, _, by simp, by simp, by simp, rfl, ?_⟩
    simp only [Prod.mk_add_mk, Prod.mk_eq_zero]
    exact ⟨by decide, by decide, h3 s⟩
  · intro a ha b hb hab
    obtain ⟨s, -, rfl⟩ := mem_image.1 ha; obtain ⟨t, -, rfl⟩ := mem_image.1 hb
    have hst : s ≠ t := fun e => hab (e ▸ rfl)
    rw [Finset.disjoint_left]
    intro x hxs hxt
    simp only [line3, mem_insert, mem_singleton] at hxs hxt
    rcases hxs with rfl | rfl | rfl <;> rcases hxt with h | h | h <;> simp at h <;>
      first | exact hst h | exact absurd h (by decide)
  · intro ℓ hl hcov
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl, hsum⟩ := hl
    have cases : ∀ w ∈ ({x, y, z} : Finset _), ∃ a ∈ X,
        w = ((1 : ZMod 3), (0 : ZMod 3), a) ∨ w = (0, 1, a) ∨ w = (2, 2, a) := by
      intro w hw
      obtain ⟨ℓ, hℓ, hw⟩ := hcov w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hℓ
      simp only [line3, mem_insert, mem_singleton] at hw
      exact ⟨a, ha, hw⟩
    obtain ⟨a, ha, hx⟩ := cases x (by simp)
    obtain ⟨b, hb, hy⟩ := cases y (by simp)
    obtain ⟨c, hc, hz⟩ := cases z (by simp)
    have e3 : a + b + c = 0 := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> exact congrArg (fun x => x.2.2) hsum
    rcases three_cases h3 e3 with ⟨rfl, rfl⟩ | ⟨d1, d2, d3⟩
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp at hxy hxz hyz <;>
        ( have e1 := congrArg (fun x => x.1) hsum
          have e2 := congrArg (fun x => x.2.1) hsum
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e1 e2
          first
            | exact absurd e1 (by decide)
            | exact absurd e2 (by decide)
            | exact mem_image.2 ⟨a, ha, by ext w; simp [line3]; try tauto⟩)
    · exfalso
      refine hX {a, b, c} ?_ ⟨a, b, c, d1, d2, d3, rfl, e3⟩
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption

end ImIIIb

/-! ## `lem:prod` -/

section Prod

variable {G G' : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup G'] [DecidableEq G']

/-- The product of two triples. -/
def tprod (p : (G × G × G) × (G' × G' × G')) : (G × G') × (G × G') × (G × G') :=
  ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))

/-- `lem:prod`(i): the product of two tri-coloured sum-free families is tri-coloured sum-free, and
has `|I|·|I'|` members. -/
theorem prod_i {S : Finset (G × G × G)} {S' : Finset (G' × G' × G')} (hS : IsTC S)
    (hS' : IsTC S') : IsTC ((S ×ˢ S').image tprod) ∧ ((S ×ˢ S').image tprod).card = S.card * S'.card := by
  have hinj : Function.Injective (tprod (G := G) (G' := G')) := by
    rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ ⟨⟨e, f, g⟩, ⟨e', f', g'⟩⟩ h
    simp only [tprod, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h
    rfl
  refine ⟨?_, by rw [card_image_of_injective _ hinj, card_product]⟩
  intro s hs t ht u hu
  obtain ⟨⟨s1, s2⟩, hs0, rfl⟩ := mem_image.1 hs
  obtain ⟨⟨t1, t2⟩, ht0, rfl⟩ := mem_image.1 ht
  obtain ⟨⟨u1, u2⟩, hu0, rfl⟩ := mem_image.1 hu
  rw [mem_product] at hs0 ht0 hu0
  rw [hinj.eq_iff, hinj.eq_iff]
  simp only [tprod, Prod.mk_add_mk, Prod.mk_eq_zero, Prod.mk.injEq]
  rw [hS s1 hs0.1 t1 ht0.1 u1 hu0.1, hS' s2 hs0.2 t2 ht0.2 u2 hu0.2]
  tauto

/-- The product line of `ℓ` and `ℓ'` with respect to orderings `f`, `f'`. -/
def pline (f : Finset G → Fin 3 → G) (f' : Finset G' → Fin 3 → G') (ℓ : Finset G)
    (ℓ' : Finset G') : Finset (G × G') :=
  univ.image fun k : Fin 3 => (f ℓ k, f' ℓ' k)

/-- `lem:prod`(ii): for groups of exponent `3` (e.g. `𝔽_3^d`, `𝔽_3^{d'}`), the product lines of two
induced matchings form an induced matching with `|M|·|M'|` lines. -/
theorem prod_ii (h3 : ∀ x : G, x + x + x = 0) (h3' : ∀ x : G', x + x + x = 0)
    {M : Finset (Finset G)} {M' : Finset (Finset G')} (hM : IsIndMatch M) (hM' : IsIndMatch M')
    {f : Finset G → Fin 3 → G} {f' : Finset G' → Fin 3 → G'} (hf : IsOrd M f) (hf' : IsOrd M' f') :
    IsIndMatch ((M ×ˢ M').image fun p => pline f f' p.1 p.2) ∧
      ((M ×ˢ M').image fun p => pline f f' p.1 p.2).card = M.card * M'.card := by
  have uniq : ∀ ℓ ∈ M, ∀ ℓ₂ ∈ M, ∀ x, x ∈ ℓ → x ∈ ℓ₂ → ℓ = ℓ₂ := by
    intro ℓ hℓ ℓ₂ hℓ₂ x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (hM.2.1 ℓ hℓ ℓ₂ hℓ₂ hne) hx hx'
  have uniq' : ∀ ℓ ∈ M', ∀ ℓ₂ ∈ M', ∀ x, x ∈ ℓ → x ∈ ℓ₂ → ℓ = ℓ₂ := by
    intro ℓ hℓ ℓ₂ hℓ₂ x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (hM'.2.1 ℓ hℓ ℓ₂ hℓ₂ hne) hx hx'
  have memp : ∀ ℓ ℓ' w, w ∈ pline f f' ℓ ℓ' ↔ ∃ k, (f ℓ k, f' ℓ' k) = w := by
    intro ℓ ℓ' w; simp [pline]
  -- the point `(f ℓ k, f' ℓ' k)` determines `ℓ`, `ℓ'` and `k`
  have pt_inj : ∀ ℓ₁ ∈ M, ∀ ℓ₁' ∈ M', ∀ ℓ₂ ∈ M, ∀ ℓ₂' ∈ M', ∀ k j,
      (f ℓ₁ k, f' ℓ₁' k) = (f ℓ₂ j, f' ℓ₂' j) → ℓ₁ = ℓ₂ ∧ ℓ₁' = ℓ₂' ∧ k = j := by
    intro ℓ₁ h₁ ℓ₁' h₁' ℓ₂ h₂ ℓ₂' h₂' k j e
    simp only [Prod.mk.injEq] at e
    have e1 := uniq _ h₁ _ h₂ _ (hf.mem h₁ k) (e.1 ▸ hf.mem h₂ j)
    have e2 := uniq' _ h₁' _ h₂' _ (hf'.mem h₁' k) (e.2 ▸ hf'.mem h₂' j)
    subst e1; subst e2
    exact ⟨rfl, rfl, (hf ℓ₁ h₁).1 e.1⟩
  have hinj : Set.InjOn (fun p : Finset G × Finset G' => pline f f' p.1 p.2) ((M ×ˢ M' : Finset _) : Set _) := by
    rintro ⟨ℓ₁, ℓ₁'⟩ h₁ ⟨ℓ₂, ℓ₂'⟩ h₂ e
    simp only [coe_product, Set.mem_prod, mem_coe] at h₁ h₂
    have : (f ℓ₁ 0, f' ℓ₁' 0) ∈ pline f f' ℓ₂ ℓ₂' := by
      simp only at e; rw [← e]; exact (memp _ _ _).2 ⟨0, rfl⟩
    obtain ⟨j, hj⟩ := (memp _ _ _).1 this
    obtain ⟨r1, r2, -⟩ := pt_inj _ h₁.1 _ h₁.2 _ h₂.1 _ h₂.2 _ _ hj.symm
    rw [r1, r2]
  refine ⟨⟨?_, ?_, ?_⟩, by rw [card_image_of_injOn hinj, card_product]⟩
  · -- product lines are lines
    intro L hL
    obtain ⟨⟨ℓ, ℓ'⟩, hp, rfl⟩ := mem_image.1 hL
    rw [mem_product] at hp
    have hi := (hf ℓ hp.1).1
    refine ⟨(f ℓ 0, f' ℓ' 0), (f ℓ 1, f' ℓ' 1), (f ℓ 2, f' ℓ' 2), ?_, ?_, ?_, ?_, ?_⟩
    · intro e; exact absurd (hi (congrArg Prod.fst e)) (by decide)
    · intro e; exact absurd (hi (congrArg Prod.fst e)) (by decide)
    · intro e; exact absurd (hi (congrArg Prod.fst e)) (by decide)
    · ext w; rw [memp]; simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩; fin_cases k <;> simp
      · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · simp only [Prod.mk_add_mk, Prod.mk_eq_zero]
      exact ⟨hf.sum hM.1 hp.1, hf'.sum hM'.1 hp.2⟩
  · -- disjointness
    intro a ha b hb hab
    obtain ⟨⟨ℓ₁, ℓ₁'⟩, h₁, rfl⟩ := mem_image.1 ha
    obtain ⟨⟨ℓ₂, ℓ₂'⟩, h₂, rfl⟩ := mem_image.1 hb
    rw [mem_product] at h₁ h₂
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨k, rfl⟩ := (memp _ _ _).1 hw1
    obtain ⟨j, hj⟩ := (memp _ _ _).1 hw2
    obtain ⟨r1, r2, -⟩ := pt_inj _ h₂.1 _ h₂.2 _ h₁.1 _ h₁.2 _ _ hj
    exact hab (by rw [r1, r2])
  · -- induced
    intro L hl hcov
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl, hsum⟩ := hl
    have cov : ∀ w ∈ ({x, y, z} : Finset (G × G')), ∃ ℓ ∈ M, ∃ ℓ' ∈ M', ∃ k,
        (f ℓ k, f' ℓ' k) = w := by
      intro w hw
      obtain ⟨L, hL, hw⟩ := hcov w hw
      obtain ⟨⟨ℓ, ℓ'⟩, hp, rfl⟩ := mem_image.1 hL
      rw [mem_product] at hp
      exact ⟨ℓ, hp.1, ℓ', hp.2, (memp _ _ _).1 hw⟩
    obtain ⟨ℓ₁, h₁, ℓ₁', h₁', k₁, rfl⟩ := cov x (by simp)
    obtain ⟨ℓ₂, h₂, ℓ₂', h₂', k₂, rfl⟩ := cov y (by simp)
    obtain ⟨ℓ₃, h₃, ℓ₃', h₃', k₃, rfl⟩ := cov z (by simp)
    simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at hsum
    -- a line of the second matching through three pairwise distinct `u'`
    have line' : f' ℓ₁' k₁ ≠ f' ℓ₂' k₂ → f' ℓ₁' k₁ ≠ f' ℓ₃' k₃ → f' ℓ₂' k₂ ≠ f' ℓ₃' k₃ →
        ℓ₁' = ℓ₂' ∧ ℓ₂' = ℓ₃' := by
      intro d1 d2 d3
      have hm := hM'.2.2 _ ⟨_, _, _, d1, d2, d3, rfl, hsum.2⟩ (by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [⟨_, h₁', hf'.mem h₁' k₁⟩, ⟨_, h₂', hf'.mem h₂' k₂⟩, ⟨_, h₃', hf'.mem h₃' k₃⟩])
      have r1 := uniq' _ hm _ h₁' _ (by simp) (hf'.mem h₁' k₁)
      have r2 := uniq' _ hm _ h₂' _ (by simp) (hf'.mem h₂' k₂)
      have r3 := uniq' _ hm _ h₃' _ (by simp) (hf'.mem h₃' k₃)
      exact ⟨r1.symm.trans r2, r2.symm.trans r3⟩
    rcases three_cases h3 hsum.1 with ⟨e12, e23⟩ | ⟨d1, d2, d3⟩
    · exfalso
      have r12 := uniq _ h₁ _ h₂ _ (hf.mem h₁ k₁) (e12 ▸ hf.mem h₂ k₂)
      have r23 := uniq _ h₂ _ h₃ _ (hf.mem h₂ k₂) (e23 ▸ hf.mem h₃ k₃)
      subst r12; subst r23
      have k12 := (hf ℓ₁ h₁).1 e12
      have k23 := (hf ℓ₁ h₁).1 e23
      subst k12; subst k23
      rcases three_cases h3' hsum.2 with ⟨e12', -⟩ | ⟨d1', d2', d3'⟩
      · exact hxy (by rw [e12'])
      · obtain ⟨r1, r2⟩ := line' d1' d2' d3'
        subst r1; subst r2
        exact d1' rfl
    · -- the `u` form a line of `M`
      have hm := hM.2.2 _ ⟨_, _, _, d1, d2, d3, rfl, hsum.1⟩ (by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [⟨_, h₁, hf.mem h₁ k₁⟩, ⟨_, h₂, hf.mem h₂ k₂⟩, ⟨_, h₃, hf.mem h₃ k₃⟩])
      have r1 := uniq _ hm _ h₁ _ (by simp) (hf.mem h₁ k₁)
      have r2 := uniq _ hm _ h₂ _ (by simp) (hf.mem h₂ k₂)
      have r3 := uniq _ hm _ h₃ _ (by simp) (hf.mem h₃ k₃)
      obtain rfl : ℓ₁ = ℓ₂ := r1.symm.trans r2
      obtain rfl : ℓ₁ = ℓ₃ := r1.symm.trans r3
      have dk12 : k₁ ≠ k₂ := fun e => d1 (e ▸ rfl)
      have dk13 : k₁ ≠ k₃ := fun e => d2 (e ▸ rfl)
      have dk23 : k₂ ≠ k₃ := fun e => d3 (e ▸ rfl)
      rcases three_cases h3' hsum.2 with ⟨e12', -⟩ | ⟨d1', d2', d3'⟩
      · exfalso
        have r := uniq' _ h₁' _ h₂' _ (hf'.mem h₁' k₁) (e12' ▸ hf'.mem h₂' k₂)
        subst r
        exact dk12 ((hf' ℓ₁' h₁').1 e12')
      · obtain ⟨rfl, rfl⟩ := line' d1' d2' d3'
        refine mem_image.2 ⟨(ℓ₁, ℓ₁'), mem_product.2 ⟨h₁, h₁'⟩, ?_⟩
        symm
        apply eq_of_subset_of_card_le
        · intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> exact (memp _ _ _).2 ⟨_, rfl⟩
        · rw [card_eq_three.2 ⟨_, _, _, hxy, hxz, hyz, rfl⟩]
          exact card_image_le.trans (by simp)

end Prod

/-! ## Consequences for the extremal functions of groups -/

section Ineq

variable {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup G'] [Fintype G'] [DecidableEq G']

/-- `lem:prod`(i): `tc(G × G') ≥ tc(G) tc(G')`. -/
theorem tcG_prod : tcG G * tcG G' ≤ tcG (G × G') := by
  obtain ⟨S, hS, hc⟩ := exists_tcG (G := G)
  obtain ⟨S', hS', hc'⟩ := exists_tcG (G := G')
  obtain ⟨h1, h2⟩ := prod_i hS hS'
  rw [← hc, ← hc', ← h2]
  exact le_tcG h1

/-- `lem:prod`(ii): `m(G × G') ≥ m(G) m(G')` for groups of exponent `3`. -/
theorem mG_prod (h3 : ∀ x : G, x + x + x = 0) (h3' : ∀ x : G', x + x + x = 0) :
    mG G * mG G' ≤ mG (G × G') := by
  obtain ⟨M, hM, hc⟩ := exists_mG (G := G)
  obtain ⟨M', hM', hc'⟩ := exists_mG (G := G')
  obtain ⟨f, hf⟩ := exists_ord M hM.1
  obtain ⟨f', hf'⟩ := exists_ord M' hM'.1
  obtain ⟨h1, h2⟩ := prod_ii h3 h3' hM hM' hf hf'
  rw [← hc, ← hc', ← h2]
  exact le_mG h1

/-- `lem:im`(ii): `tc(G) ≤ m(K × K × G)` when `1 ≠ 0` and `3 ≠ 0` in the finite ring `K`. -/
theorem tcG_le_mG_two {K : Type*} [CommRing K] [Fintype K] [DecidableEq K] (h1 : (1 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) : tcG G ≤ mG (K × K × G) := by
  obtain ⟨S, hS, hc⟩ := exists_tcG (G := G)
  obtain ⟨hm, h2⟩ := im_ii h1 h3 hS
  rw [← hc, ← h2]
  exact le_mG hm

/-- `lem:im`(iii): `r(G) ≤ m(𝔽_3 × 𝔽_3 × G)` for `G` of exponent `3`. -/
theorem rG_le_mG_two (h3 : ∀ x : G, x + x + x = 0) : rG G ≤ mG (ZMod 3 × ZMod 3 × G) := by
  obtain ⟨X, hX, hc⟩ := exists_rG (G := G)
  obtain ⟨hm, h2⟩ := im_iii_match h3 hX
  rw [← hc, ← h2]
  exact le_mG hm

/-- `tc(G) ≤ |G|`: the first coordinates of a tri-coloured family are distinct. -/
theorem tcG_le_card : tcG G ≤ Fintype.card G := by
  obtain ⟨S, hS, hc⟩ := exists_tcG (G := G)
  rw [← hc]
  calc S.card = (S.image Prod.fst).card :=
        (card_image_of_injOn fun s hs t ht e => hS.eq_of_fst hs ht e).symm
    _ ≤ Fintype.card G := card_le_univ _

/-- `3 m(G) ≤ |G|`: the lines of an induced matching are disjoint. -/
theorem three_mG_le_card : 3 * mG G ≤ Fintype.card G := by
  obtain ⟨M, hM, hc⟩ := exists_mG (G := G)
  rw [← hc]
  calc 3 * M.card = (M.biUnion id).card := by
        rw [card_biUnion (t := id) (fun a ha b hb hab => hM.2.1 a ha b hb hab), mul_comm, ← smul_eq_mul,
          ← sum_const]
        refine sum_congr rfl fun ℓ hℓ => ?_
        obtain ⟨x, y, z, h1, h2, h3, rfl, -⟩ := hM.1 ℓ hℓ
        exact (card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩).symm
    _ ≤ Fintype.card G := card_le_univ _

theorem rG_le_card : rG G ≤ Fintype.card G := by
  obtain ⟨X, -, hc⟩ := exists_rG (G := G); rw [← hc]; exact card_le_univ _

/-- The family `{(0,0,0)}` is tri-coloured sum-free: `tc(G) ≥ 1`. -/
theorem one_le_tcG : 1 ≤ tcG G := by
  have : IsTC ({(0, 0, 0)} : Finset (G × G × G)) := by
    intro s hs t ht u hu; simp only [mem_singleton] at hs ht hu; subst hs ht hu; simp
  simpa using le_tcG this

/-- A single line is an induced matching: `m(G) ≥ 1` as soon as `G` has a line. -/
theorem one_le_mG {ℓ : Finset G} (h : IsLine ℓ) : 1 ≤ mG G := by
  have : IsIndMatch ({ℓ} : Finset (Finset G)) := by
    refine ⟨by simpa using h, by simp, fun ℓ' hl hcov => ?_⟩
    obtain ⟨x, y, z, h1, h2, h3, rfl, -⟩ := hl
    obtain ⟨_, hℓ', hx⟩ := hcov x (by simp)
    obtain ⟨_, hℓ'', hy⟩ := hcov y (by simp)
    obtain ⟨_, hℓ''', hz⟩ := hcov z (by simp)
    simp only [mem_singleton] at hℓ' hℓ'' hℓ''' ⊢
    subst hℓ' hℓ'' hℓ'''
    obtain ⟨a, b, c, -, -, -, rfl, -⟩ := h
    -- `{x,y,z}` is a 3-subset of the 3-set `{a,b,c}`
    apply eq_of_subset_of_card_le
    · intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · rw [card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩]; exact card_le_three
  simpa using le_mG this

/-- The diagonal family `((i,0),(0,i),(-i,-i))` is tri-coloured sum-free: `tc(G × G) ≥ |G|`. -/
theorem card_le_tcG_sq : Fintype.card G ≤ tcG (G × G) := by
  let S : Finset ((G × G) × (G × G) × (G × G)) :=
    univ.image fun i : G => ((i, 0), (0, i), (-i, -i))
  have hinj : Function.Injective fun i : G => (((i, 0), (0, i), (-i, -i)) : (G × G) × (G × G) × (G × G)) :=
    fun i j h => by simpa using congrArg (fun x => x.1.1) h
  have : IsTC S := by
    intro s hs t ht u hu
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs; obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    obtain ⟨l, -, rfl⟩ := mem_image.1 hu
    rw [hinj.eq_iff, hinj.eq_iff]
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk_eq_zero, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  have h := le_tcG this
  rwa [card_image_of_injective _ hinj, card_univ] at h

end Ineq

end CompleteInstances

#print axioms CompleteInstances.im_i
#print axioms CompleteInstances.im_ii
#print axioms CompleteInstances.im_ii_extra
#print axioms CompleteInstances.im_iii_cap
#print axioms CompleteInstances.im_iii_match
#print axioms CompleteInstances.prod_i
#print axioms CompleteInstances.prod_ii
#print axioms CompleteInstances.tcG_prod
#print axioms CompleteInstances.mG_prod
