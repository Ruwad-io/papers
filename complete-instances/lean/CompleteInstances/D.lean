/-
# Article D — nearly complete NAE-3-SAT instances: shattering

Formalised statements (labels of `dernier-tour/D/main.tex`):

* `pajor` — `lem:pajor` (Pajor's inequality): `|F| ≤ |sh(F)|` for `F ⊆ {0,1}^X`. Faithful; the proof transfers
  Mathlib's `Finset.card_le_card_shatterer` (set families) to families of Boolean words.
* `star_i` — `lem:star`(i): if the satisfying assignments shatter `Y`, no triple inside `Y` is present.
  Faithful (the proof does not use `|t| = 3`).
* `star_ii` — `lem:star`(ii), first sentence: for `c ∉ Y`, two disjoint pairs `e, e' ⊆ Y` cannot both give present
  triples `e ∪ {c}`, `e' ∪ {c}`. Faithful (proved for any disjoint `e, e' ⊆ Y`, not only pairs).
* `intersecting_pairs_card_le` — `lem:star`(ii), last sentence: a pairwise intersecting family of 2-subsets of `Y`
  has at most `max(|Y| − 1, 3)` members. Faithful.
* `naesharp_lower` — `thm:naesharp`(a), first sentence: if `F` shatters `Y` with `|Y| = y ≥ 4`, then
  `q ≥ C(y,3) + (n − y)·C(y−1,2)`. Faithful. The converse construction is not formalised.

Model: variables form a finite type `α` (`n = |α|`). An instance is `inst : Finset α → Option (α → Bool)`;
`inst t = some s` means that the triple `t` is present with the signed NAE constraint of word `s` (only `s|_t`
matters), `inst t = none` that `t` is missing. `x` violates the constraint iff `x|_t ∈ {s|_t, s̄|_t}`.
`q` is the number of 3-sets `t` with `inst t = none` (`def:nae`). For `star_i`, `star_ii`, `pajor` nothing is
assumed on the domain of `inst`.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace CompleteInstances

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `x` violates the signed NAE constraint with word `s` on `t`. -/
def Violates (t : Finset α) (s x : α → Bool) : Prop :=
  (∀ i ∈ t, x i = s i) ∨ (∀ i ∈ t, x i = !s i)

/-- `x` satisfies the instance. -/
def Sat (inst : Finset α → Option (α → Bool)) (x : α → Bool) : Prop :=
  ∀ t s, inst t = some s → ¬ Violates t s x

/-- The set of satisfying assignments shatters `Y`. -/
def Shattered (inst : Finset α → Option (α → Bool)) (Y : Finset α) : Prop :=
  ∀ a : α → Bool, ∃ x, Sat inst x ∧ ∀ i ∈ Y, x i = a i

/-! ## `lem:star` -/

/-- `lem:star`(i). -/
theorem star_i {inst : Finset α → Option (α → Bool)} {Y : Finset α} (hY : Shattered inst Y)
    {t : Finset α} (ht : t ⊆ Y) : inst t = none := by
  cases h : inst t with
  | none => rfl
  | some s =>
    obtain ⟨x, hx, hxa⟩ := hY s
    exact absurd (Or.inl fun i hi => hxa i (ht hi)) (hx t s h)

/-- `lem:star`(ii): for `c ∉ Y`, the present triples `e ∪ {c}` with `e ⊆ Y` have pairwise intersecting `e`. -/
theorem star_ii {inst : Finset α → Option (α → Bool)} {Y : Finset α} (hY : Shattered inst Y)
    {c : α} (hc : c ∉ Y) {e e' : Finset α} (he : e ⊆ Y) (he' : e' ⊆ Y) (hd : Disjoint e e')
    {s s' : α → Bool} (hs : inst (insert c e) = some s) (hs' : inst (insert c e') = some s') : False := by
  classical
  -- on `e`: the word among `s, s̄` with value `1` at `c`; on `e'`: the one with value `0` at `c`
  let a : α → Bool := fun i =>
    if i ∈ e then (if s c then s i else !s i) else (if s' c then !s' i else s' i)
  obtain ⟨x, hx, hxa⟩ := hY a
  have hae : ∀ i ∈ e, x i = (if s c then s i else !s i) := fun i hi => by
    rw [hxa i (he hi)]; simp [a, hi]
  have hae' : ∀ i ∈ e', x i = (if s' c then !s' i else s' i) := fun i hi => by
    have : i ∉ e := fun h => Finset.disjoint_left.mp hd h hi
    rw [hxa i (he' hi)]; simp [a, this]
  cases hxc : x c
  · -- `x c = false`: `x` violates the constraint on `e' ∪ {c}`
    apply hx _ _ hs'
    cases hsc : s' c
    · left; intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hxc, hsc]
      · rw [hae' i hi, hsc]; rfl
    · right; intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hxc, hsc]; rfl
      · rw [hae' i hi, hsc]; rfl
  · -- `x c = true`: `x` violates the constraint on `e ∪ {c}`
    apply hx _ _ hs
    cases hsc : s c
    · right; intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hxc, hsc]; rfl
      · rw [hae i hi, hsc]; rfl
    · left; intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hxc, hsc]
      · rw [hae i hi, hsc]; rfl

/-! ## `lem:pajor` -/

/-- `F ⊆ {0,1}^α` shatters `Y`. -/
def ShattersW (F : Finset (α → Bool)) (Y : Finset α) : Prop :=
  ∀ a : α → Bool, ∃ x ∈ F, ∀ i ∈ Y, x i = a i

instance (F : Finset (α → Bool)) : DecidablePred (ShattersW F) :=
  fun Y => by unfold ShattersW; infer_instance

/-- Support of a word. -/
def supp (x : α → Bool) : Finset α := univ.filter fun i => x i = true

lemma supp_injective : Function.Injective (supp (α := α)) := by
  intro x y h
  funext i
  have := congrArg (fun S => i ∈ S) h
  simp only [supp, mem_filter, mem_univ, true_and, eq_iff_iff] at this
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- `lem:pajor`: `|F| ≤ |sh(F)|`. -/
theorem pajor (F : Finset (α → Bool)) :
    F.card ≤ (univ.filter fun Y => ShattersW F Y).card := by
  let 𝒜 := F.image supp
  have h1 : 𝒜.card = F.card := card_image_of_injective _ supp_injective
  have h2 : 𝒜.shatterer ⊆ univ.filter fun Y => ShattersW F Y := by
    intro Y hY
    rw [mem_shatterer] at hY
    rw [mem_filter]
    refine ⟨mem_univ _, fun a => ?_⟩
    obtain ⟨u, hu, hYu⟩ := hY (filter_subset (fun i => a i = true) Y)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    refine ⟨x, hx, fun i hi => ?_⟩
    have := congrArg (fun S => i ∈ S) hYu
    simp only [supp, mem_inter, mem_filter, mem_univ, true_and, hi, eq_iff_iff] at this
    cases hx : x i <;> cases ha : a i <;> simp_all
  calc F.card = 𝒜.card := h1.symm
    _ ≤ 𝒜.shatterer.card := card_le_card_shatterer 𝒜
    _ ≤ _ := card_le_card h2

/-! ## `lem:star`(ii), last sentence: intersecting families of pairs -/

lemma pair_of_mem {e : Finset α} (he : e.card = 2) {a : α} (ha : a ∈ e) :
    ∃ z, z ≠ a ∧ e = {a, z} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he
  rcases mem_insert.mp ha with rfl | h
  · exact ⟨y, hxy.symm, rfl⟩
  · rw [mem_singleton] at h; subst h
    exact ⟨x, hxy, pair_comm _ _⟩

/-- A pairwise intersecting family of 2-subsets of `Y` has at most `max(|Y| − 1, 3)` members. -/
theorem intersecting_pairs_card_le (Y : Finset α) (P : Finset (Finset α)) (hP : P ⊆ Y.powersetCard 2)
    (hint : ∀ e ∈ P, ∀ e' ∈ P, ¬ Disjoint e e') : P.card ≤ max (Y.card - 1) 3 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
  · simp
  have hcard : ∀ e ∈ P, e.card = 2 := fun e he => (mem_powersetCard.mp (hP he)).2
  have hsub : ∀ e ∈ P, e ⊆ Y := fun e he => (mem_powersetCard.mp (hP he)).1
  by_cases hstar : ∃ a, ∀ e ∈ P, a ∈ e
  · obtain ⟨a, ha⟩ := hstar
    have haY : a ∈ Y := hsub e0 he0 (ha e0 he0)
    have : P ⊆ (Y.erase a).image (fun z => ({a, z} : Finset α)) := by
      intro e he
      obtain ⟨z, hza, rfl⟩ := pair_of_mem (hcard e he) (ha e he)
      exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hza, hsub _ he (by simp)⟩, rfl⟩
    calc P.card ≤ ((Y.erase a).image (fun z => ({a, z} : Finset α))).card := card_le_card this
      _ ≤ (Y.erase a).card := card_image_le
      _ = Y.card - 1 := card_erase_of_mem haY
      _ ≤ _ := le_max_left _ _
  · push_neg at hstar
    obtain ⟨b0, a, hab, rfl⟩ := card_eq_two.mp (hcard e0 he0)
    -- rename: `e0 = {b0, a}`
    obtain ⟨e1, he1, hbe1⟩ := hstar b0
    obtain ⟨e2, he2, hae2⟩ := hstar a
    -- `e1 ∋ a`, `e1 = {a, c}`
    obtain ⟨w1, hw1e0, hw1e1⟩ := not_disjoint_iff.mp (hint _ he0 _ he1)
    have hw1 : w1 = a := by
      rcases mem_insert.mp hw1e0 with rfl | h
      · exact absurd hw1e1 hbe1
      · exact mem_singleton.mp h
    subst hw1
    obtain ⟨c, hca, rfl⟩ := pair_of_mem (hcard e1 he1) hw1e1
    obtain ⟨w2, hw2e0, hw2e2⟩ := not_disjoint_iff.mp (hint _ he0 _ he2)
    have hw2 : w2 = b0 := by
      rcases mem_insert.mp hw2e0 with rfl | h
      · rfl
      · rw [mem_singleton.mp h] at hw2e2; exact absurd hw2e2 hae2
    subst hw2
    obtain ⟨d, hdb, rfl⟩ := pair_of_mem (hcard e2 he2) hw2e2
    have hcb : c ≠ w2 := fun h => hbe1 (by rw [h]; simp)
    have hda : d ≠ w1 := fun h => hae2 (by rw [h]; simp)
    obtain ⟨w3, hw3e1, hw3e2⟩ := not_disjoint_iff.mp (hint _ he1 _ he2)
    have hcd : c = d := by
      simp only [mem_insert, mem_singleton] at hw3e1 hw3e2
      rcases hw3e1 with rfl | rfl <;> rcases hw3e2 with h | h
      · exact absurd h.symm hab
      · exact absurd h.symm hda
      · exact absurd h hcb
      · exact h
    subst hcd
    -- every member lies in the triangle `{w2, w1, c}`
    have htri : P ⊆ ({w2, w1, c} : Finset α).powersetCard 2 := by
      intro e he
      refine mem_powersetCard.mpr ⟨fun u hu => ?_, hcard e he⟩
      by_contra hu'
      simp only [mem_insert, mem_singleton, not_or] at hu'
      obtain ⟨v, hv, rfl⟩ := pair_of_mem (hcard e he) hu
      have m0 := not_disjoint_iff.mp (hint _ he _ he0)
      have m1 := not_disjoint_iff.mp (hint _ he _ he1)
      have m2 := not_disjoint_iff.mp (hint _ he _ he2)
      simp only [mem_insert, mem_singleton] at m0 m1 m2
      obtain ⟨x0, hx0, hx0'⟩ := m0
      obtain ⟨x1, hx1, hx1'⟩ := m1
      obtain ⟨x2, hx2, hx2'⟩ := m2
      rcases hx0 with rfl | rfl <;> rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
        (try simp_all) <;> (rcases hx0' with h | h <;> rcases hx1' with h' | h' <;> simp_all)
    have h3 : ({w2, w1, c} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hca.symm]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hab, hcb.symm⟩
    calc P.card ≤ (({w2, w1, c} : Finset α).powersetCard 2).card := card_le_card htri
      _ = 3 := by rw [card_powersetCard, h3]; rfl
      _ ≤ _ := le_max_right _ _

/-! ## `thm:naesharp`(a), lower bound -/

/-- The number `q` of missing triples. -/
def missing (inst : Finset α → Option (α → Bool)) : Finset (Finset α) :=
  ((univ : Finset α).powersetCard 3).filter fun t => inst t = none

/-- `thm:naesharp`(a), first sentence: if the satisfying assignments shatter a set of `y ≥ 4` variables, then
`q ≥ g_n(y) = C(y,3) + (n − y) C(y−1,2)`. -/
theorem naesharp_lower {inst : Finset α → Option (α → Bool)} {Y : Finset α} (hY : Shattered inst Y)
    (hy : 4 ≤ Y.card) :
    Y.card.choose 3 + (Fintype.card α - Y.card) * (Y.card - 1).choose 2 ≤ (missing inst).card := by
  classical
  set y := Y.card with hydef
  -- missing pairs for `c`
  let Mc : α → Finset (Finset α) := fun c => (Y.powersetCard 2).filter fun e => inst (insert c e) = none
  let Pc : α → Finset (Finset α) := fun c => (Y.powersetCard 2).filter fun e => ¬ inst (insert c e) = none
  have hPc : ∀ c ∉ Y, (Pc c).card ≤ y - 1 := by
    intro c hc
    have := intersecting_pairs_card_le Y (Pc c) (filter_subset _ _) (by
      intro e he e' he' hd
      simp only [Pc, mem_filter, mem_powersetCard] at he he'
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp he.2
      obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp he'.2
      exact star_ii hY hc he.1.1 he'.1.1 hd hs hs')
    have h3 : max (y - 1) 3 = y - 1 := max_eq_left (by omega)
    rw [h3] at this; exact this
  have hMc : ∀ c ∉ Y, (y - 1).choose 2 ≤ (Mc c).card := by
    intro c hc
    have hsum := card_filter_add_card_filter_not (s := Y.powersetCard 2)
      (fun e => inst (insert c e) = none)
    rw [card_powersetCard] at hsum
    have hP := hPc c hc
    obtain ⟨m, hm⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
    have hch : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [← hydef, hm, hch] at hsum
    simp only [Mc, Pc] at hsum hP ⊢
    rw [hm, Nat.add_sub_cancel]
    rw [hm, Nat.add_sub_cancel] at hP
    omega
  -- the two families of missing triples
  let A := Y.powersetCard 3
  let B := (univ \ Y).biUnion fun c => (Mc c).image (insert c)
  have hA : A ⊆ missing inst := by
    intro t ht
    rw [mem_powersetCard] at ht
    simp only [missing, mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, ht.2⟩, star_i hY ht.1⟩
  have hB : B ⊆ missing inst := by
    intro t ht
    simp only [B, mem_biUnion, mem_image, mem_sdiff, mem_univ, true_and] at ht
    obtain ⟨c, hc, e, he, rfl⟩ := ht
    simp only [Mc, mem_filter, mem_powersetCard] at he
    simp only [missing, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, he.2⟩
    rw [card_insert_of_notMem (fun h => hc (he.1.1 h)), he.1.2]
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro t htA htB
    simp only [B, mem_biUnion, mem_image, mem_sdiff, mem_univ, true_and] at htB
    obtain ⟨c, hc, e, _, rfl⟩ := htB
    exact hc ((mem_powersetCard.mp htA).1 (mem_insert_self c e))
  have hBcard : B.card = ∑ c ∈ univ \ Y, (Mc c).card := by
    rw [card_biUnion]
    · refine sum_congr rfl fun c hc => ?_
      have hc' : c ∉ Y := (mem_sdiff.mp hc).2
      apply card_image_of_injOn
      intro e he e' he' heq
      simp only [Mc, coe_filter, mem_powersetCard, Set.mem_setOf_eq] at he he'
      have h1 : c ∉ e := fun h => hc' (he.1.1 h)
      have h2 : c ∉ e' := fun h => hc' (he'.1.1 h)
      have := congrArg (fun S => Finset.erase S c) heq
      simpa [erase_insert h1, erase_insert h2] using this
    · intro c hc c' hc' hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro t ht ht'
      simp only [mem_image] at ht ht'
      obtain ⟨e, he, rfl⟩ := ht
      obtain ⟨e', he', heq⟩ := ht'
      simp only [Mc, mem_filter, mem_powersetCard] at he he'
      have : c ∈ insert c' e' := heq ▸ mem_insert_self c e
      rcases mem_insert.mp this with h | h
      · exact hne h
      · exact (mem_sdiff.mp (show c ∈ univ \ Y from hc)).2 (he'.1.1 h)
  have hsum : (Fintype.card α - y) * (y - 1).choose 2 ≤ ∑ c ∈ univ \ Y, (Mc c).card := by
    have hcardc : (univ \ Y).card = Fintype.card α - y := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    rw [← hcardc, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun c hc => hMc c (mem_sdiff.mp hc).2
  calc y.choose 3 + (Fintype.card α - y) * (y - 1).choose 2 ≤ A.card + B.card := by
        rw [hBcard, card_powersetCard]; exact Nat.add_le_add_left hsum _
    _ = (A ∪ B).card := (card_union_of_disjoint hAB).symm
    _ ≤ (missing inst).card := card_le_card (union_subset hA hB)

end CompleteInstances

#print axioms CompleteInstances.star_i
#print axioms CompleteInstances.star_ii
#print axioms CompleteInstances.pajor
#print axioms CompleteInstances.intersecting_pairs_card_le
#print axioms CompleteInstances.naesharp_lower
