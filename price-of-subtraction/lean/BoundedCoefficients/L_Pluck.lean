/-
# Part I — `lem:pluck` (plucking lemma of `app:gap`)
-/
import BoundedCoefficients.L_Bool
import BoundedCoefficients.L_Sunflower
import BoundedCoefficients.L_Prob

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {n : ℕ}

/-- Vertex set of a term. -/
def vs (E : Finset (Fin n × Fin n)) : Finset (Fin n ⊕ Fin n) :=
  E.image (fun e => Sum.inl e.1) ∪ E.image (fun e => Sum.inr e.2)

/-- The negative test graph `N(S,T) = (U×V) \ (S×T)` coded by `x` (`x v = true` iff `v ∈ S ∪ T`). -/
def negG (x : Fin n ⊕ Fin n → Bool) : Finset (Fin n × Fin n) :=
  univ.filter (fun e => ¬ (x (Sum.inl e.1) = true ∧ x (Sum.inr e.2) = true))

theorem subset_negG {E : Finset (Fin n × Fin n)} {x : Fin n ⊕ Fin n → Bool} :
    E ⊆ negG x ↔ ∀ e ∈ E, ¬ (x (Sum.inl e.1) = true ∧ x (Sum.inr e.2) = true) := by
  simp [negG, subset_iff]

/-- Right partner of `i` in `E`. -/
noncomputable def partnerR (E : Finset (Fin n × Fin n)) (i : Fin n) : Fin n :=
  if h : ∃ j, (i, j) ∈ E then Classical.choose h else i

theorem partnerR_eq {E : Finset (Fin n × Fin n)} (hE : IsMatching E) {i j : Fin n} (h : (i, j) ∈ E) :
    partnerR E i = j := by
  have h' : ∃ j, (i, j) ∈ E := ⟨j, h⟩
  simp only [partnerR, dif_pos h']
  have := Classical.choose_spec h'
  exact congrArg Prod.snd (hE _ this _ h (Or.inl rfl))

theorem mem_vs_inl {E : Finset (Fin n × Fin n)} {i : Fin n} : Sum.inl i ∈ vs E ↔ ∃ e ∈ E, e.1 = i := by
  simp [vs]

theorem mem_vs_inr {E : Finset (Fin n × Fin n)} {j : Fin n} : Sum.inr j ∈ vs E ↔ ∃ e ∈ E, e.2 = j := by
  simp [vs]

theorem card_vs_le (E : Finset (Fin n × Fin n)) : (vs E).card ≤ 2 * E.card := by
  have h1 := card_image_le (s := E) (f := fun e => (Sum.inl e.1 : Fin n ⊕ Fin n))
  have h2 := card_image_le (s := E) (f := fun e => (Sum.inr e.2 : Fin n ⊕ Fin n))
  exact (card_union_le _ _).trans (by omega)

/-- At most `r!` matchings with at most `r` edges have a given vertex set. -/
theorem card_fiber_vs_le (F : Finset (Finset (Fin n × Fin n))) (r : ℕ)
    (hF : ∀ E ∈ F, IsMatching E ∧ E.card ≤ r) (X : Finset (Fin n ⊕ Fin n)) :
    (F.filter (fun E => vs E = X)).card ≤ r.factorial := by
  classical
  set Fib := F.filter (fun E => vs E = X)
  rcases Fib.eq_empty_or_nonempty with h0 | ⟨E0, hE0⟩
  · rw [h0]; simp
  set A : Finset (Fin n) := univ.filter (fun i => Sum.inl i ∈ X)
  set B : Finset (Fin n) := univ.filter (fun j => Sum.inr j ∈ X)
  have hA : ∀ E ∈ Fib, E.image Prod.fst = A := by
    intro E hE
    have hX := (mem_filter.1 hE).2
    ext i; simp only [A, mem_filter, mem_univ, true_and, mem_image, ← hX, mem_vs_inl]
  have hB : ∀ E ∈ Fib, E.image Prod.snd = B := by
    intro E hE
    have hX := (mem_filter.1 hE).2
    ext j; simp only [B, mem_filter, mem_univ, true_and, mem_image, ← hX, mem_vs_inr]
  have hm : ∀ E ∈ Fib, IsMatching E := fun E hE => (hF E (mem_filter.1 hE).1).1
  let f : Finset (Fin n × Fin n) → List (Fin n) := fun E => A.toList.map (partnerR E)
  have himg : ∀ E ∈ Fib, A.image (partnerR E) = B := by
    intro E hE
    rw [← hA E hE, ← hB E hE, image_image]
    ext j; simp only [mem_image, Function.comp]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, (partnerR_eq (hm E hE) (by simpa using he)).symm⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, partnerR_eq (hm E hE) (by simpa using he)⟩
  have hinjA : ∀ E ∈ Fib, ∀ a ∈ A, ∀ a' ∈ A, partnerR E a = partnerR E a' → a = a' := by
    intro E hE a ha a' ha' h
    rw [← hA E hE] at ha ha'
    obtain ⟨e, he, rfl⟩ := mem_image.1 ha
    obtain ⟨e', he', rfl⟩ := mem_image.1 ha'
    rw [partnerR_eq (hm E hE) (show (e.1, e.2) ∈ E from he), partnerR_eq (hm E hE) (show (e'.1, e'.2) ∈ E from he')] at h
    exact congrArg Prod.fst (hm E hE e he e' he' (Or.inr h))
  have hmaps : Set.MapsTo f Fib ((B.toList).permutations.toFinset) := by
    intro E hE
    rw [mem_coe, List.mem_toFinset, List.mem_permutations]
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.Nodup.map_on (fun a ha a' ha' h => hinjA E hE a (by simpa using ha) a' (by simpa using ha') h)
        (nodup_toList A)
    · exact nodup_toList B
    · rw [List.toFinset_map, toList_toFinset, toList_toFinset, himg E hE]
  have hinj : Set.InjOn f Fib := by
    intro E hE E' hE' h
    have h' : ∀ a ∈ A, partnerR E a = partnerR E' a := by
      intro a ha
      have := List.map_inj_left.1 h a (by simpa using ha)
      exact this
    have sub : ∀ E ∈ Fib, ∀ E' ∈ Fib, (∀ a ∈ A, partnerR E a = partnerR E' a) → E ⊆ E' := by
      intro E hE E' hE' h e he
      have ha : e.1 ∈ A := by rw [← hA E hE]; exact mem_image_of_mem _ he
      have ha' := ha
      rw [← hA E' hE'] at ha'
      obtain ⟨e', he', he'1⟩ := mem_image.1 ha'
      have h1 := partnerR_eq (hm E hE) (show (e.1, e.2) ∈ E from he)
      have h2 := partnerR_eq (hm E' hE') (show (e'.1, e'.2) ∈ E' from he')
      rw [he'1] at h2
      have : e' = e := Prod.ext he'1 (by rw [← h2, ← h1, h e.1 ha])
      rw [← this]; exact he'
    exact Subset.antisymm (sub E hE E' hE' h') (sub E' hE' E hE fun a ha => (h' a ha).symm)
  calc Fib.card ≤ ((B.toList).permutations.toFinset).card := card_le_card_of_injOn f hmaps hinj
    _ ≤ (B.toList).permutations.length := List.toFinset_card_le _
    _ = B.card.factorial := by rw [List.length_permutations, length_toList]
    _ ≤ r.factorial := by
        apply Nat.factorial_le
        rw [← hB E0 hE0]
        exact card_image_le.trans (hF E0 (mem_filter.1 hE0).1).2

/-- Partner (or `none`) of `i` in `Z`. -/
noncomputable def partnerO (Z : Finset (Fin n × Fin n)) (i : Fin n) : Option (Fin n) :=
  if h : ∃ j, (i, j) ∈ Z then some (Classical.choose h) else none

/-- At most `(r+1)^r` matchings live inside a vertex set with at most `r` left and `r` right vertices. -/
theorem card_matchings_inside_le (T : Finset (Finset (Fin n × Fin n))) (WL WR : Finset (Fin n)) (r : ℕ)
    (hL : WL.card ≤ r) (hR : WR.card ≤ r)
    (hT : ∀ Z ∈ T, IsMatching Z ∧ ∀ e ∈ Z, e.1 ∈ WL ∧ e.2 ∈ WR) : T.card ≤ (r + 1) ^ r := by
  classical
  let t : Fin n → Finset (Option (Fin n)) := fun i => if i ∈ WL then insertNone WR else {none}
  let f : Finset (Fin n × Fin n) → (Fin n → Option (Fin n)) := fun Z i => if i ∈ WL then partnerO Z i else none
  have hpo : ∀ Z ∈ T, ∀ i j, (i, j) ∈ Z → partnerO Z i = some j := by
    intro Z hZ i j h
    have h' : ∃ j, (i, j) ∈ Z := ⟨j, h⟩
    simp only [partnerO, dif_pos h']
    congr 1
    exact congrArg Prod.snd ((hT Z hZ).1 _ (Classical.choose_spec h') _ h (Or.inl rfl))
  have hpo' : ∀ (Z : Finset (Fin n × Fin n)) (i j : Fin n), partnerO Z i = some j → (i, j) ∈ Z := by
    intro Z i j h
    simp only [partnerO] at h
    split_ifs at h with h'
    · cases h; exact Classical.choose_spec h'
  have hmaps : Set.MapsTo f T (Fintype.piFinset t) := by
    intro Z hZ
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    simp only [f, t]
    split_ifs with hi
    · cases hp : partnerO Z i with
      | none => simp
      | some j =>
        rw [mem_insertNone]
        intro a ha
        obtain rfl : j = a := Option.some_inj.1 (Option.mem_def.1 ha)
        exact ((hT Z hZ).2 _ (hpo' Z i j hp)).2
    · simp
  have hinj : Set.InjOn f T := by
    intro Z hZ Z' hZ' h
    ext ⟨i, j⟩
    have hi : ∀ Z ∈ T, (i, j) ∈ Z → i ∈ WL := fun Z hZ h => ((hT Z hZ).2 _ h).1
    have key : ∀ Z ∈ T, (i, j) ∈ Z ↔ i ∈ WL ∧ f Z i = some j := by
      intro Z hZ
      constructor
      · intro h; exact ⟨hi Z hZ h, by simp only [f, if_pos (hi Z hZ h)]; exact hpo Z hZ i j h⟩
      · rintro ⟨h1, h2⟩; simp only [f, if_pos h1] at h2; exact hpo' Z i j h2
    rw [key Z hZ, key Z' hZ', h]
  calc T.card ≤ (Fintype.piFinset t).card := card_le_card_of_injOn f hmaps hinj
    _ = ∏ i, (t i).card := Fintype.card_piFinset t
    _ = ∏ i, (if i ∈ WL then WR.card + 1 else 1) := prod_congr rfl fun i _ => by
        simp only [t]; split_ifs <;> simp
    _ = ∏ i ∈ WL, (WR.card + 1) := by rw [prod_ite_mem, univ_inter]
    _ = (WR.card + 1) ^ WL.card := prod_const _
    _ ≤ (r + 1) ^ r := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hL)

/-- `L = l(r+1)^r`. -/
def Lpar (r l : ℕ) : ℕ := l * (r + 1) ^ r

/-- `m = r!(2r)!(L-1)^{2r}`. -/
def mpar (r l : ℕ) : ℕ := r.factorial * (2 * r).factorial * (Lpar r l - 1) ^ (2 * r)

/-- **`lem:pluck`** (plucking).  Every family of more than `m` distinct terms (matchings with at most
`r` edges) contains `l` terms `E₁,…,E_l` and a term `Z ⊆ E_i` (for all `i`) with
`μ(Z accepted and no E_i accepted) ≤ (1-q^r)^l`. -/
theorem lem_pluck (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r l : ℕ) (hl : 2 ≤ l)
    (F : Finset (Finset (Fin n × Fin n))) (hF : ∀ E ∈ F, IsMatching E ∧ E.card ≤ r)
    (hm : mpar r l < F.card) :
    ∃ Es ⊆ F, Es.card = l ∧ ∃ Z : Finset (Fin n × Fin n), (∀ E ∈ Es, Z ⊆ E) ∧
      Pr q (fun x => Z ⊆ negG x ∧ ∀ E ∈ Es, ¬ E ⊆ negG x) ≤ (1 - q ^ r) ^ l := by
  classical
  set L := Lpar r l with hLdef
  have hpow : 1 ≤ (r + 1) ^ r := Nat.one_le_pow _ _ (by omega)
  have hL2 : 2 ≤ L := by simp only [L, Lpar]; nlinarith
  set I := F.image vs
  have hI : (2 * r).factorial * (L - 1) ^ (2 * r) < I.card := by
    have h1 := card_le_mul_card_image F r.factorial (fun X _ => card_fiber_vs_le F r hF X)
    have h2 : r.factorial * ((2 * r).factorial * (L - 1) ^ (2 * r)) < r.factorial * I.card := by
      calc _ = mpar r l := by simp only [mpar, L]; ring
        _ < F.card := hm
        _ ≤ _ := h1
    exact Nat.lt_of_mul_lt_mul_left h2
  obtain ⟨S, hSI, hSc, W, hW⟩ := erdos_rado L (by omega) (2 * r) I (by
    intro X hX
    obtain ⟨E, hE, rfl⟩ := mem_image.1 hX
    exact (card_vs_le E).trans (by have := (hF E hE).2; omega)) hI
  -- representatives
  let g : Finset (Fin n ⊕ Fin n) → Finset (Fin n × Fin n) := fun X =>
    if h : ∃ E ∈ F, vs E = X then Classical.choose h else ∅
  have hg : ∀ X ∈ S, g X ∈ F ∧ vs (g X) = X := by
    intro X hX
    have h : ∃ E ∈ F, vs E = X := by simpa [I] using hSI hX
    simp only [g, dif_pos h]
    exact Classical.choose_spec h
  have hgm : ∀ X ∈ S, IsMatching (g X) ∧ (g X).card ≤ r := fun X hX => hF _ (hg X hX).1
  -- the core lies in every petal set
  have hWX : ∀ X ∈ S, W ⊆ X := by
    intro X hX
    obtain ⟨Y, hY, hYX⟩ := exists_mem_ne (by omega : 1 < S.card) X
    rw [← hW X hX Y hY hYX.symm]; exact inter_subset_left
  obtain ⟨X0, hX0⟩ : S.Nonempty := card_pos.1 (by omega)
  set WL : Finset (Fin n) := univ.filter (fun i => Sum.inl i ∈ W)
  set WR : Finset (Fin n) := univ.filter (fun j => Sum.inr j ∈ W)
  have hWL : WL.card ≤ r := by
    refine (card_le_card (t := (g X0).image Prod.fst) ?_).trans (card_image_le.trans (hgm X0 hX0).2)
    intro i hi
    have : Sum.inl i ∈ vs (g X0) := by rw [(hg X0 hX0).2]; exact hWX X0 hX0 (mem_filter.1 hi).2
    obtain ⟨e, he, rfl⟩ := mem_vs_inl.1 this
    exact mem_image_of_mem _ he
  have hWR : WR.card ≤ r := by
    refine (card_le_card (t := (g X0).image Prod.snd) ?_).trans (card_image_le.trans (hgm X0 hX0).2)
    intro j hj
    have : Sum.inr j ∈ vs (g X0) := by rw [(hg X0 hX0).2]; exact hWX X0 hX0 (mem_filter.1 hj).2
    obtain ⟨e, he, rfl⟩ := mem_vs_inr.1 this
    exact mem_image_of_mem _ he
  -- the inner parts
  let Zf : Finset (Fin n ⊕ Fin n) → Finset (Fin n × Fin n) := fun X =>
    (g X).filter (fun e => Sum.inl e.1 ∈ W ∧ Sum.inr e.2 ∈ W)
  set T := S.image Zf
  have hT : T.card ≤ (r + 1) ^ r := by
    apply card_matchings_inside_le T WL WR r hWL hWR
    intro Z hZ
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hZ
    refine ⟨(hgm X hX).1.subset (filter_subset _ _), fun e he => ?_⟩
    have := (mem_filter.1 he).2
    exact ⟨mem_filter.2 ⟨mem_univ _, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩⟩
  obtain ⟨Z, hZT, hZl⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := Zf) (s := S) (t := T) (n := l)
    (fun X hX => mem_image_of_mem _ hX) ⟨Zf X0, mem_image_of_mem _ hX0⟩
    (by rw [hSc]; simp only [L, Lpar]; rw [mul_comm]; exact Nat.mul_le_mul_left _ hT)
  obtain ⟨S₀, hS₀, hS₀c⟩ := exists_subset_card_eq hZl
  have hS₀S : ∀ X ∈ S₀, X ∈ S := fun X hX => (mem_filter.1 (hS₀ hX)).1
  have hS₀Z : ∀ X ∈ S₀, Zf X = Z := fun X hX => (mem_filter.1 (hS₀ hX)).2
  have ginj : Set.InjOn g S₀ := by
    intro X hX Y hY h
    rw [← (hg X (hS₀S X hX)).2, ← (hg Y (hS₀S Y hY)).2]; exact congrArg vs h
  refine ⟨S₀.image g, ?_, ?_, Z, ?_, ?_⟩
  · intro E hE; obtain ⟨X, hX, rfl⟩ := mem_image.1 hE; exact (hg X (hS₀S X hX)).1
  · rw [card_image_of_injOn ginj, hS₀c]
  · intro E hE; obtain ⟨X, hX, rfl⟩ := mem_image.1 hE; rw [← hS₀Z X hX]; exact filter_subset _ _
  -- the blocks
  let pick : Fin n × Fin n → Fin n ⊕ Fin n := fun d => if Sum.inl d.1 ∉ W then Sum.inl d.1 else Sum.inr d.2
  let P : Finset (Fin n ⊕ Fin n) → Finset (Fin n ⊕ Fin n) := fun X => ((g X) \ Z).image pick
  have hPsub : ∀ X ∈ S₀, ∀ v ∈ P X, v ∈ X ∧ v ∉ W := by
    intro X hX v hv
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hv
    rw [mem_sdiff] at hd
    have hvsX := (hg X (hS₀S X hX)).2
    by_cases h1 : Sum.inl d.1 ∈ W
    · have hp : pick d = Sum.inr d.2 := by simp [pick, h1]
      rw [hp]
      have h2 : Sum.inr d.2 ∉ W := by
        intro h2
        apply hd.2
        rw [← hS₀Z X hX]
        exact mem_filter.2 ⟨hd.1, h1, h2⟩
      refine ⟨?_, h2⟩
      rw [← hvsX]; exact mem_vs_inr.2 ⟨d, hd.1, rfl⟩
    · have hp : pick d = Sum.inl d.1 := by simp [pick, h1]
      rw [hp]
      refine ⟨?_, h1⟩
      rw [← hvsX]; exact mem_vs_inl.2 ⟨d, hd.1, rfl⟩
  have hPdisj : ∀ X ∈ S₀, ∀ Y ∈ S₀, X ≠ Y → Disjoint (P X) (P Y) := by
    intro X hX Y hY hXY
    rw [disjoint_left]
    intro v hvX hvY
    have h1 := hPsub X hX v hvX
    have h2 := hPsub Y hY v hvY
    have : v ∈ X ∩ Y := mem_inter.2 ⟨h1.1, h2.1⟩
    rw [hW X (hS₀S X hX) Y (hS₀S Y hY) hXY] at this
    exact h1.2 this
  have hPc : ∀ X ∈ S₀, (P X).card ≤ r := fun X hX =>
    card_image_le.trans ((card_le_card sdiff_subset).trans (hgm X (hS₀S X hX)).2)
  calc Pr q (fun x => Z ⊆ negG x ∧ ∀ E ∈ S₀.image g, ¬ E ⊆ negG x)
      ≤ Pr q (fun x => ∀ X ∈ S₀, ∃ v ∈ P X, x v = true) := by
        apply Pr_mono hq0 hq1
        rintro x ⟨hZx, hEx⟩ X hX
        have := hEx (g X) (mem_image_of_mem _ hX)
        rw [subset_negG] at this
        push Not at this
        obtain ⟨e, he, h1, h2⟩ := this
        have heZ : e ∉ Z := fun heZ => (subset_negG.1 hZx e heZ) ⟨h1, h2⟩
        refine ⟨pick e, mem_image_of_mem _ (mem_sdiff.2 ⟨he, heZ⟩), ?_⟩
        simp only [pick]; split_ifs <;> assumption
    _ = ∏ X ∈ S₀, (1 - q ^ (P X).card) := by convert Pr_allBlocksHit q S₀ P hPdisj
    _ ≤ ∏ X ∈ S₀, (1 - q ^ r) := by
        apply prod_le_prod₀
        · intro X _; linarith [pow_le_one₀ hq0 hq1 (n := (P X).card)]
        · intro X hX; linarith [pow_le_pow_of_le_one hq0 hq1 (hPc X hX)]
    _ = (1 - q ^ r) ^ l := by rw [prod_const, hS₀c]

end BoundedCoefficients

#print axioms BoundedCoefficients.lem_pluck
