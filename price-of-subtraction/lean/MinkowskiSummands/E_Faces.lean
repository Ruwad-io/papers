/-
# Part II — `lem:select` (face selection) and `thm:faces` (Faces)

Part II of `paper/main.tex`, § 4.

Setting: the grid `Fin n × Fin n`; a block with rows `R'` and columns `C'` (finsets of `Fin n`), the graph `G` is a set
`E` of cells of the block (pairs of subtype elements). `Q = conv V` for a finite non-empty set `V ⊆ ℝ^{n×n}`; a face of
`Q` is `conv(argmax_D V)`; an *edge* is a face of dimension one, i.e. `argmax_D V` is contained in a line and contains
two distinct points `a ≠ b`; its direction is `b - a` (`IsEdgeDir`).
-/
import MinkowskiSummands.E_FaceRect
import MinkowskiSummands.E_Geom
import MinkowskiSummands.E_Transl

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace MinkowskiSummands.E

variable {I : Type} [Fintype I] [DecidableEq I]

/-- `e` is the direction `b - a` of an edge `[a, b]` of `Q = conv V`. -/
def IsEdgeDir (V : Finset (I → ℝ)) (e : I → ℝ) : Prop :=
  ∃ D : I → ℝ, ∃ a ∈ argmaxD V D, ∃ b ∈ argmaxD V D, a ≠ b ∧ e = b - a ∧
    ∀ x ∈ argmaxD V D, ∃ t : ℝ, x = a + t • (b - a)

theorem IsEdgeDir.ne_zero {V : Finset (I → ℝ)} {e : I → ℝ} (h : IsEdgeDir V e) : e ≠ 0 := by
  obtain ⟨D, a, -, b, -, hab, rfl, -⟩ := h
  exact sub_ne_zero.2 hab.symm

theorem IsEdgeDir.exists_mem {V : Finset (I → ℝ)} {e : I → ℝ} (h : IsEdgeDir V e) :
    ∃ a ∈ V, ∃ b ∈ V, e = b - a := by
  obtain ⟨D, a, ha, b, hb, -, rfl, -⟩ := h
  exact ⟨a, (mem_argmaxD.1 ha).1, b, (mem_argmaxD.1 hb).1, rfl⟩

variable {n : ℕ}

/-- `⟨1_σ, D⟩ = ∑_i D_{i σ(i)}` for a permutation matrix. -/
def pv (σ : Equiv.Perm (Fin n)) (D : Fin n × Fin n → ℝ) : ℝ := ∑ i, D (i, σ i)

theorem pv_add (σ : Equiv.Perm (Fin n)) (D D' : Fin n × Fin n → ℝ) : pv σ (D + D') = pv σ D + pv σ D' := by
  simp [pv, sum_add_distrib]
theorem pv_smul (σ : Equiv.Perm (Fin n)) (c : ℝ) (D : Fin n × Fin n → ℝ) : pv σ (c • D) = c * pv σ D := by
  simp [pv, mul_sum]

variable (R' C' : Finset (Fin n))

/-- The block cells: `(i, j) ↦ (i, j)` from `R' × C'` into the grid. -/
def bemb : {i // i ∈ R'} × {j // j ∈ C'} → Fin n × Fin n := fun p => (p.1.1, p.2.1)

theorem bemb_injective : Function.Injective (bemb R' C') := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
  simp only [bemb, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

/-- `z ∈ L_G`: `z` vanishes off the cells of `E` and has zero margins (on the block, hence on the grid). -/
def InLG (E : Finset ({i // i ∈ R'} × {j // j ∈ C'})) (z : Fin n × Fin n → ℝ) : Prop :=
  (∀ c, (∀ p ∈ E, bemb R' C' p ≠ c) → z c = 0) ∧ (∀ i, rowsum (bemb R' C') z i = 0) ∧
    ∀ j, colsum (bemb R' C') z j = 0

/-- The permutations `Z ∪ π`, `π` a perfect matching of `G`: the vertices of the face `B_n^D` of `lem:select`. -/
def InS (E : Finset ({i // i ∈ R'} × {j // j ∈ C'})) (Z : {i // i ∉ R'} ≃ {j // j ∉ C'})
    (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i (hi : i ∉ R'), σ i = (Z ⟨i, hi⟩).1) ∧ ∀ i (hi : i ∈ R'), ∃ hj : σ i ∈ C', (⟨i, hi⟩, ⟨σ i, hj⟩) ∈ E

variable {R' C'}

/-- Gluing a perfect matching `π` of `G` with `Z`. -/
noncomputable def glue (π : {i // i ∈ R'} ≃ {j // j ∈ C'}) (Z : {i // i ∉ R'} ≃ {j // j ∉ C'}) :
    Equiv.Perm (Fin n) :=
  (Equiv.sumCompl (· ∈ R')).symm.trans ((Equiv.sumCongr π Z).trans (Equiv.sumCompl (· ∈ C')))

theorem glue_mem (π : {i // i ∈ R'} ≃ {j // j ∈ C'}) (Z : {i // i ∉ R'} ≃ {j // j ∉ C'}) {i} (hi : i ∈ R') :
    glue π Z i = (π ⟨i, hi⟩).1 := by
  simp [glue, Equiv.sumCompl_symm_apply_of_pos hi]

theorem glue_not_mem (π : {i // i ∈ R'} ≃ {j // j ∈ C'}) (Z : {i // i ∉ R'} ≃ {j // j ∉ C'}) {i}
    (hi : i ∉ R') : glue π Z i = (Z ⟨i, hi⟩).1 := by
  simp [glue, Equiv.sumCompl_symm_apply_of_neg hi]

theorem InS.iff {E : Finset ({i // i ∈ R'} × {j // j ∈ C'})} {Z : {i // i ∉ R'} ≃ {j // j ∉ C'}}
    {σ : Equiv.Perm (Fin n)} (h : InS R' C' E Z σ) : ∀ i, i ∈ R' ↔ σ i ∈ C' := by
  intro i
  constructor
  · intro hi; exact (h.2 i hi).1
  · intro hσ; by_contra hi; rw [h.1 i hi] at hσ; exact (Z ⟨i, hi⟩).2 hσ

/-- The restriction of `σ ∈ S` to the block. -/
noncomputable def restr {E : Finset ({i // i ∈ R'} × {j // j ∈ C'})} {Z : {i // i ∉ R'} ≃ {j // j ∉ C'}}
    (σ : Equiv.Perm (Fin n)) (h : InS R' C' E Z σ) : {i // i ∈ R'} ≃ {j // j ∈ C'} :=
  σ.subtypeEquiv h.iff

theorem restr_PM {E : Finset ({i // i ∈ R'} × {j // j ∈ C'})} {Z : {i // i ∉ R'} ≃ {j // j ∉ C'}}
    (σ : Equiv.Perm (Fin n)) (h : InS R' C' E Z σ) : restr σ h ∈ PMs E := by
  rw [mem_PMs]
  intro i
  obtain ⟨hj, hE⟩ := h.2 i.1 i.2
  simpa [restr] using hE

theorem glue_InS {E : Finset ({i // i ∈ R'} × {j // j ∈ C'})} (Z : {i // i ∉ R'} ≃ {j // j ∉ C'})
    {π : {i // i ∈ R'} ≃ {j // j ∈ C'}} (hπ : π ∈ PMs E) : InS R' C' E Z (glue π Z) := by
  refine ⟨fun i hi => glue_not_mem π Z hi, fun i hi => ⟨by rw [glue_mem π Z hi]; exact (π _).2, ?_⟩⟩
  have := mem_PMs.1 hπ ⟨i, hi⟩
  convert this using 2
  apply Subtype.ext; simp [glue_mem π Z hi]

/-- The vector `1_Z`. -/
noncomputable def zvec (Z : {i // i ∉ R'} ≃ {j // j ∉ C'}) : Fin n × Fin n → ℝ :=
  ∑ i : {i // i ∉ R'}, Pi.single (i.1, (Z i).1) 1

/-- For `σ = Z ∪ π`: `⟨1_σ, w⟩ = ⟨1_π, w⟩ + ⟨1_Z, w⟩`. -/
theorem pv_split (Z : {i // i ∉ R'} ≃ {j // j ∉ C'}) (σ : Equiv.Perm (Fin n))
    (π : {i // i ∈ R'} ≃ {j // j ∈ C'}) (hπ : ∀ i : {i // i ∈ R'}, σ i.1 = (π i).1)
    (hZ : ∀ i : {i // i ∉ R'}, σ i.1 = (Z i).1) (w : Fin n × Fin n → ℝ) :
    pv σ w = pmVal (bemb R' C') π w + dot (zvec Z) w := by
  rw [pv, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ R') (fun i => w (i, σ i))]
  congr 1
  · simp only [pmVal, bemb, hπ]; convert rfl
  · rw [zvec, dot_comm, dot_sum_right]
    refine sum_congr rfl fun i _ => ?_
    rw [dot_single, hZ, mul_one]


/-! ## The direction `D₀` selecting the face `{Z ∪ π}` of `B_n` -/

section select
variable (E : Finset ({i // i ∈ R'} × {j // j ∈ C'})) (Z : {i // i ∉ R'} ≃ {j // j ∉ C'})

open Classical in
/-- `D₀ = 1_Z - s`, `s = 1` on the block cells outside `E`. -/
noncomputable def D0 : Fin n × Fin n → ℝ := fun c =>
  if h : c.1 ∈ R' then
    (if h' : c.2 ∈ C' then (if (⟨c.1, h⟩, ⟨c.2, h'⟩) ∈ E then 0 else -1) else 0)
  else (if c.2 = (Z ⟨c.1, h⟩).1 then 1 else 0)

open Classical in
/-- Row-wise upper bound of `D₀`. -/
noncomputable def ub (i : Fin n) : ℝ := if i ∈ R' then 0 else 1

theorem D0_le (c : Fin n × Fin n) : D0 E Z c ≤ ub (R' := R') c.1 := by
  classical
  unfold D0 ub
  split_ifs <;> norm_num

theorem pv_D0_le (σ : Equiv.Perm (Fin n)) : pv σ (D0 E Z) ≤ ∑ i, ub (R' := R') i :=
  sum_le_sum fun i _ => D0_le E Z (i, σ i)

theorem pv_D0_S {σ : Equiv.Perm (Fin n)} (h : InS R' C' E Z σ) : pv σ (D0 E Z) = ∑ i, ub (R' := R') i := by
  classical
  refine sum_congr rfl fun i _ => ?_
  unfold D0 ub
  by_cases hi : i ∈ R'
  · obtain ⟨hj, hE⟩ := h.2 i hi
    simp [hi, hj, hE]
  · simp [hi, h.1 i hi]

theorem InS_of_pv_D0 {σ : Equiv.Perm (Fin n)} (h : pv σ (D0 E Z) = ∑ i, ub (R' := R') i) :
    InS R' C' E Z σ := by
  classical
  have hterm : ∀ i, D0 E Z (i, σ i) = ub (R' := R') i := by
    intro i
    exact (sum_eq_sum_iff_of_le (fun i _ => D0_le E Z (i, σ i))).1 h i (mem_univ i)
  have hZ : ∀ i (hi : i ∉ R'), σ i = (Z ⟨i, hi⟩).1 := by
    intro i hi
    have := hterm i
    unfold D0 ub at this
    simp only [hi, dif_neg, not_false_eq_true, if_false] at this
    by_contra hne
    rw [if_neg hne] at this; norm_num at this
  refine ⟨hZ, fun i hi => ?_⟩
  have hC : σ i ∈ C' := by
    by_contra hj
    set i' := (Z.symm ⟨σ i, hj⟩).1 with hi'
    have hi'R : i' ∉ R' := (Z.symm ⟨σ i, hj⟩).2
    have : σ i' = σ i := by
      rw [hZ i' hi'R]
      simp [hi']
    have := σ.injective this
    rw [this] at hi'R; exact hi'R hi
  refine ⟨hC, ?_⟩
  have := hterm i
  unfold D0 ub at this
  simp only [hi, hC, dif_pos, if_true] at this
  by_contra hE
  rw [if_neg hE] at this; norm_num at this

theorem perm_argmax_D0 (hS : ∃ σ0, InS R' C' E Z σ0) (σ : Equiv.Perm (Fin n)) :
    (∀ τ, pv τ (D0 E Z) ≤ pv σ (D0 E Z)) ↔ InS R' C' E Z σ := by
  constructor
  · intro hmax
    obtain ⟨σ0, h0⟩ := hS
    have := hmax σ0
    rw [pv_D0_S E Z h0] at this
    exact InS_of_pv_D0 E Z (le_antisymm (pv_D0_le E Z σ) this)
  · intro h τ
    rw [pv_D0_S E Z h]; exact pv_D0_le E Z τ

/-- The subspace `W` of directions that are constant on the face `{Z ∪ π}` (its orthogonal complement is `L_G`). -/
def Wsub : Submodule ℝ (Fin n × Fin n → ℝ) where
  carrier := {D | ∀ σ τ, InS R' C' E Z σ → InS R' C' E Z τ → pv σ D = pv τ D}
  add_mem' := by
    intro a b ha hb σ τ hσ hτ
    simp only [Set.mem_setOf_eq] at ha hb
    rw [pv_add, pv_add, ha σ τ hσ hτ, hb σ τ hσ hτ]
  zero_mem' := by intro σ τ _ _; simp [pv]
  smul_mem' := by
    intro c a ha σ τ hσ hτ
    simp only [Set.mem_setOf_eq] at ha
    rw [pv_smul, pv_smul, ha σ τ hσ hτ]

/-- `W^⊥ ⊆ L_G`: a vector outside `L_G` pairs non-trivially with some element of `W`. -/
theorem exists_W_of_not_LG {e : Fin n × Fin n → ℝ} (he : ¬ InLG R' C' E e) :
    ∃ u ∈ Wsub E Z, dot e u ≠ 0 := by
  classical
  unfold InLG at he
  push Not at he
  by_cases h1 : ∃ c, (∀ p ∈ E, bemb R' C' p ≠ c) ∧ e c ≠ 0
  · obtain ⟨c, hc, hec⟩ := h1
    refine ⟨Pi.single c 1, ?_, by rw [dot_single, mul_one]; exact hec⟩
    -- `σ ∈ S` uses the cell `c` or not, independently of `σ`
    have key : ∀ σ, InS R' C' E Z σ → pv σ (Pi.single c 1) =
        if (∃ h : c.1 ∉ R', c.2 = (Z ⟨c.1, h⟩).1) then 1 else 0 := by
      intro σ hσ
      unfold pv
      rw [sum_eq_single c.1]
      · by_cases hR : c.1 ∈ R'
        · have hne : (c.1, σ c.1) ≠ c := by
            intro heq
            obtain ⟨hj, hE⟩ := hσ.2 c.1 hR
            exact hc _ hE (by simpa [bemb] using heq)
          rw [Pi.single_apply, if_neg hne, if_neg]
          rintro ⟨h, -⟩; exact h hR
        · rw [Pi.single_apply, hσ.1 c.1 hR]
          by_cases h2 : c.2 = (Z ⟨c.1, hR⟩).1
          · rw [if_pos (by ext <;> simp [h2]), if_pos ⟨hR, h2⟩]
          · rw [if_neg, if_neg]
            · rintro ⟨_, h⟩; exact h2 h
            · intro heq; exact h2 (congrArg Prod.snd heq).symm
      · intro i _ hi
        rw [Pi.single_apply, if_neg]
        intro heq; exact hi (congrArg Prod.fst heq)
      · simp
    intro σ τ hσ hτ
    rw [key σ hσ, key τ hτ]
  push Not at h1
  have h1' : ∀ c, (∀ p ∈ E, bemb R' C' p ≠ c) → e c = 0 := fun c hc => h1 c hc
  obtain ⟨i, hi⟩ | ⟨j, hj⟩ : (∃ i, rowsum (bemb R' C') e i ≠ 0) ∨ (∃ j, colsum (bemb R' C') e j ≠ 0) := by
    by_contra hcon; push Not at hcon
    exact absurd (he h1' hcon.1) (by push Not; exact hcon.2)
  · refine ⟨∑ j : {j // j ∈ C'}, Pi.single (i.1, j.1) 1, ?_, ?_⟩
    · have key : ∀ σ, InS R' C' E Z σ → pv σ (∑ j : {j // j ∈ C'}, Pi.single (i.1, j.1) 1) = 1 := by
        intro σ hσ
        unfold pv
        simp only [Finset.sum_apply, Pi.single_apply, Prod.mk.injEq]
        rw [sum_comm, sum_eq_single ⟨σ i.1, (hσ.2 i.1 i.2).1⟩]
        · rw [sum_eq_single i.1] <;> simp
        · intro j _ hj
          apply sum_eq_zero
          intro k _
          rw [if_neg]; rintro ⟨rfl, h⟩; exact hj (Subtype.ext h.symm)
        · simp
      intro σ τ hσ hτ; rw [key σ hσ, key τ hτ]
    · rw [dot_sum_right]
      simp only [dot_single, mul_one]
      exact hi
  · refine ⟨∑ i : {i // i ∈ R'}, Pi.single (i.1, j.1) 1, ?_, ?_⟩
    · have key : ∀ σ, InS R' C' E Z σ → pv σ (∑ i : {i // i ∈ R'}, Pi.single (i.1, j.1) 1) = 1 := by
        intro σ hσ
        have hR : σ.symm j.1 ∈ R' := by
          rw [hσ.iff]; simp
        unfold pv
        simp only [Finset.sum_apply, Pi.single_apply, Prod.mk.injEq]
        rw [sum_comm, sum_eq_single ⟨σ.symm j.1, hR⟩]
        · rw [sum_eq_single (σ.symm j.1)] <;> simp
        · intro i' _ hi'
          apply sum_eq_zero
          intro k _
          rw [if_neg]; rintro ⟨rfl, h⟩; apply hi'; apply Subtype.ext; show i'.1 = σ.symm j.1; rw [← h]; simp
        · simp
      intro σ τ hσ hτ; rw [key σ hσ, key τ hτ]
    · rw [dot_sum_right]
      simp only [dot_single, mul_one]
      exact hj


theorem dot_add_smul (x D0 D1 : Fin n × Fin n → ℝ) (ε : ℝ) : dot x (D0 + ε • D1) = dot x D0 + ε * dot x D1 := by
  rw [dot_add_right, dot_smul_right]

/-- **`lem:select` (Face selection).** Let `G` (cells `E` of the block `R' × C'`) have a perfect matching, `Z` a perfect
matching of the complementary rows and columns, and `Q = conv V` a polytope none of whose edges is parallel to a non-zero
element of `L_G`. There is `D` such that the vertices of `B_n` maximizing `⟨·, D⟩` are exactly the permutations
`Z ∪ π` (`π` a perfect matching of `G`), and `Q^D` is a single point. -/
theorem face_select (hS : ∃ σ0, InS R' C' E Z σ0) (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (hQ : ∀ e, IsEdgeDir V e → ¬ ∃ z, InLG R' C' E z ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z) :
    ∃ D : Fin n × Fin n → ℝ, (∀ σ, (∀ τ, pv τ D ≤ pv σ D) ↔ InS R' C' E Z σ) ∧
      ∃ q, argmaxD V D = {q} := by
  classical
  set EV := ((V ×ˢ V).filter (fun ab => IsEdgeDir V (ab.2 - ab.1))).image (fun ab => ab.2 - ab.1) with hEVdef
  have hEV : ∀ e ∈ EV, ∃ u ∈ Wsub E Z, dot (id e) u ≠ 0 := by
    intro e he
    obtain ⟨ab, hab, rfl⟩ := mem_image.1 he
    have hedge := (mem_filter.1 hab).2
    apply exists_W_of_not_LG
    intro hL
    exact hQ _ hedge ⟨_, hL, hedge.ne_zero, 1, by simp⟩
  obtain ⟨D1, hD1W, hD1⟩ := exists_generic (Wsub E Z) EV id hEV
  obtain ⟨ε1, hε1, hlexV⟩ := lex_argmax V (fun x => dot x (D0 E Z)) (fun x => dot x D1)
  obtain ⟨ε2, hε2, hlexP⟩ := lex_argmax (univ : Finset (Equiv.Perm (Fin n))) (fun σ => pv σ (D0 E Z))
    (fun σ => pv σ D1)
  set ε := min ε1 ε2 with hε
  have hε0 : 0 < ε := lt_min hε1 hε2
  set D := D0 E Z + ε • D1 with hD
  refine ⟨D, fun σ => ?_, ?_⟩
  · have hpv : ∀ τ, pv τ D = pv τ (D0 E Z) + ε * pv τ D1 := fun τ => by rw [hD, pv_add, pv_smul]
    simp only [hpv]
    have := hlexP ε hε0 (min_le_right _ _) σ (mem_univ σ)
    simp only [mem_univ, true_implies, forall_const] at this
    rw [this]
    constructor
    · rintro ⟨h1, -⟩; exact (perm_argmax_D0 E Z hS σ).1 h1
    · intro hσ
      refine ⟨(perm_argmax_D0 E Z hS σ).2 hσ, fun b hb => ?_⟩
      have hbS := (perm_argmax_D0 E Z hS b).1 hb
      exact le_of_eq (hD1W b σ hbS hσ)
  · -- `Q^D` is a vertex
    have hF1 : ∀ x, x ∈ argmaxD V D ↔ x ∈ V ∧ (∀ y ∈ V, dot y (D0 E Z) ≤ dot x (D0 E Z)) ∧
        ∀ y ∈ V, (∀ c ∈ V, dot c (D0 E Z) ≤ dot y (D0 E Z)) → dot y D1 ≤ dot x D1 := by
      intro x
      rw [mem_argmaxD]
      simp only [hD, dot_add_smul]
      constructor
      · rintro ⟨hx, hmax⟩; exact ⟨hx, (hlexV ε hε0 (min_le_left _ _) x hx).1 hmax⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, (hlexV ε hε0 (min_le_left _ _) x hx).2 h⟩
    have hsub : ∀ x ∈ argmaxD V D, ∀ y ∈ argmaxD V D, x = y := by
      intro x hx y hy
      by_contra hxy
      obtain ⟨D'', a, ha, b, hb, hab, hcol⟩ := exists_edge (argmaxD V D) hx hy hxy
      obtain ⟨ε3, hε3, hlex3⟩ := lex_argmax V (fun x => dot x D) (fun x => dot x D'')
      set D' := D + ε3 • D'' with hD'
      have haF := (mem_argmaxD.1 ha).1
      have hbF := (mem_argmaxD.1 hb).1
      have hface : argmaxD V D' = argmaxD (argmaxD V D) D'' := by
        ext x
        simp only [mem_argmaxD, hD', dot_add_smul]
        constructor
        · rintro ⟨hx, hmax⟩
          obtain ⟨h1, h2⟩ := (hlex3 ε3 hε3 le_rfl x hx).1 hmax
          exact ⟨⟨hx, h1⟩, fun y hy => h2 y hy.1 hy.2⟩
        · rintro ⟨⟨hx, h1⟩, h2⟩
          exact ⟨hx, (hlex3 ε3 hε3 le_rfl x hx).2 ⟨h1, fun y hy hym => h2 y ⟨hy, hym⟩⟩⟩
      have hedge : IsEdgeDir V (b - a) :=
        ⟨D', a, hface ▸ ha, b, hface ▸ hb, hab, rfl, fun x hx => hcol x (hface ▸ hx)⟩
      have hmem : b - a ∈ EV := by
        rw [hEVdef]
        exact mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_product.2
          ⟨(mem_argmaxD.1 haF).1, (mem_argmaxD.1 hbF).1⟩, hedge⟩, rfl⟩
      apply hD1 _ hmem
      obtain ⟨ha1, ha2, ha3⟩ := (hF1 a).1 haF
      obtain ⟨hb1, hb2, hb3⟩ := (hF1 b).1 hbF
      have e1 := ha3 b hb1 hb2
      have e2 := hb3 a ha1 ha2
      simp only [id, dot_sub_left']
      linarith
    obtain ⟨q, hq⟩ := argmaxD_nonempty hV D
    exact ⟨q, eq_singleton_iff_unique_mem.2 ⟨hq, fun x hx => hsub x hx q hq⟩⟩

end select

theorem argmaxD_eq_argmaxR (A : Finset (I → ℝ)) (D : I → ℝ) : argmaxD A D = argmaxR A (fun x => dot x D) := by
  ext x; rw [mem_argmaxD, mem_argmaxR]

/-- **`thm:faces` (Faces).** Let `G` be a bipartite graph on an `N × N` block (`N ≥ 3`) of the `n × n` grid with a perfect
matching and no forced edge, and `Q = conv V` a polytope none of whose edges is parallel to a non-zero element of `L_G`.
Every STC computing `f_{B_n + Q} = f_{B_n} + f_Q` on `ℝ^{n×n}` satisfies `2 size₊ + W ≥ β(G)`, in the multiplicative form
`pm(G) ≤ (2 size₊ + W) · max_{(R,C) balanced} #{M : M(R) = C}` (see `face_rect`). -/
theorem faces (E : Finset ({i // i ∈ R'} × {j // j ∈ C'})) (hN : 3 ≤ R'.card) (hPM : (PMs E).Nonempty)
    (hforced : ∀ e ∈ E, ∃ M ∈ PMs E, M e.1 ≠ e.2)
    (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (hQ : ∀ e, IsEdgeDir V e → ¬ ∃ z, InLG R' C' E z ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z)
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w)) :
    (PMs E).card ≤ (2 * C.sizePlus + C.W) * rectMax E := by
  classical
  -- a perfect matching `Z` of the complementary rows and columns
  have hcard : R'.card = C'.card := by
    obtain ⟨M, -⟩ := hPM
    simpa using Fintype.card_congr M
  have hZcard : Fintype.card {i // i ∉ R'} = Fintype.card {j // j ∉ C'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [hcard]
  let Z : {i // i ∉ R'} ≃ {j // j ∉ C'} := Fintype.equivOfCardEq hZcard
  have hS : ∃ σ0, InS R' C' E Z σ0 := by
    obtain ⟨π, hπ⟩ := hPM; exact ⟨glue π Z, glue_InS Z hπ⟩
  obtain ⟨D, hDperm, q, hq⟩ := face_select E Z hS V hV hQ
  set Cp := C.prune D with hCpdef
  set A := C.coeff C.out with hAdef
  have hA := C.coeff_nonempty C.out
  have hfA : ∀ u, A.sup' hA (fun x => dot x u) = assignVal n u + V.sup' hV (fun v => dot v u) := by
    intro u; rw [← hC u, eval_eq]
  have hlin : ∀ (x w : Fin n × Fin n → ℝ) (t : ℝ), dot x (w + t • D) = dot x w + t * dot x D := by
    intro x w t; rw [dot_add_right, dot_smul_right]
  have hpvlin : ∀ σ (w : Fin n × Fin n → ℝ) (t : ℝ), pv σ (w + t • D) = pv σ w + t * pv σ D := by
    intro σ w t; rw [pv_add, pv_smul]
  have hassign : ∀ u, assignVal n u = (univ : Finset (Equiv.Perm (Fin n))).sup' univ_nonempty (fun σ => pv σ u) :=
    fun u => rfl
  -- the face of `B_n` is `{Z ∪ π}` and the face of `Q` is `{q}`
  have hSface : ∀ w, (argmaxR (univ : Finset (Equiv.Perm (Fin n))) (fun σ => pv σ D)).sup'
      (argmaxR_nonempty univ_nonempty _) (fun σ => pv σ w) =
      (PMs E).sup' hPM (pmVal (bemb R' C') · w) + dot (zvec Z) w := by
    intro w
    have hmemS : ∀ σ, σ ∈ argmaxR (univ : Finset (Equiv.Perm (Fin n))) (fun σ => pv σ D) ↔ InS R' C' E Z σ := by
      intro σ; rw [mem_argmaxR, ← hDperm σ]; simp
    apply le_antisymm
    · apply sup'_le
      intro σ hσ
      have hσS := (hmemS σ).1 hσ
      rw [pv_split Z σ (restr σ hσS) (fun i => rfl) (fun i => hσS.1 i.1 i.2) w]
      exact add_le_add (le_sup' (pmVal (bemb R' C') · w) (restr_PM σ hσS)) le_rfl
    · obtain ⟨π, hπ, e⟩ := exists_mem_eq_sup' hPM (pmVal (bemb R' C') · w)
      rw [e]
      have hgS := glue_InS Z hπ (E := E)
      rw [← pv_split Z (glue π Z) π (fun i => glue_mem π Z i.2) (fun i => glue_not_mem π Z i.2) w]
      exact le_sup' (fun σ => pv σ w) ((hmemS _).2 hgS)
  have hqface : ∀ w, (argmaxR V (fun x => dot x D)).sup' (argmaxR_nonempty hV _) (fun x => dot x w) = dot q w := by
    intro w
    have : argmaxR V (fun x => dot x D) = {q} := by rw [← argmaxD_eq_argmaxR, hq]
    simp only [this, sup'_singleton]
  have hC' : ∀ w, Cp.eval w Cp.out = (PMs E).sup' hPM (pmVal (bemb R' C') · w) + dot (q + zvec Z) w := by
    intro w
    rw [hCpdef, prune_eval]
    obtain ⟨T1, hT1⟩ := dir_deriv A hA (fun x => dot x w) (fun x => dot x D)
    obtain ⟨T2, hT2⟩ := dir_deriv (univ : Finset (Equiv.Perm (Fin n))) univ_nonempty (fun σ => pv σ w)
      (fun σ => pv σ D)
    obtain ⟨T3, hT3⟩ := dir_deriv V hV (fun x => dot x w) (fun x => dot x D)
    set t := max T1 (max T2 T3)
    have h1 := hT1 t (le_max_left _ _)
    have h2 := hT2 t ((le_max_left _ _).trans (le_max_right _ _))
    have h3 := hT3 t ((le_max_right _ _).trans (le_max_right _ _))
    have e1 : A.sup' hA (fun x => dot x w + t * dot x D) =
        assignVal n (w + t • D) + V.sup' hV (fun v => dot v (w + t • D)) := by
      rw [← hfA]; simp only [hlin]
    have e2 : assignVal n (w + t • D) =
        (univ : Finset (Equiv.Perm (Fin n))).sup' univ_nonempty (fun σ => pv σ w + t * pv σ D) := by
      rw [hassign]; simp only [hpvlin]
    have e3 : V.sup' hV (fun v => dot v (w + t • D)) = V.sup' hV (fun v => dot v w + t * dot v D) := by
      simp only [hlin]
    have e4 := hfA D
    rw [hassign D] at e4
    rw [e2, e3, h1, h2, h3, e4] at e1
    have hAR : (argmaxD A D).sup' (argmaxD_nonempty hA D) (fun x => dot x w) =
        (argmaxR A (fun x => dot x D)).sup' (argmaxR_nonempty hA _) (fun x => dot x w) :=
      sup'_congr _ (argmaxD_eq_argmaxR A D) (fun _ _ => rfl)
    rw [hAR, dot_add_left]
    have := hSface w
    have := hqface w
    linarith
  have hmain := face_rect (bemb R' C') (bemb_injective R' C') E (by simpa using hN) hPM hforced
    (q + zvec Z) Cp hC'
  calc (PMs E).card ≤ (2 * Cp.sizePlus + Cp.W) * rectMax E := hmain
    _ ≤ (2 * C.sizePlus + C.W) * rectMax E := by
        apply Nat.mul_le_mul_right
        rw [hCpdef, prune_sizePlus]
        exact Nat.add_le_add_left (prune_W C D) _

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.face_select
#print axioms MinkowskiSummands.E.faces
