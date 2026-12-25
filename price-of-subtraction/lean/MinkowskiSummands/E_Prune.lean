/-
# Part II — `lem:prune` (face pruning) and `lem:subst` (substitution)

Part II of `paper/main.tex`, § 2.
-/
import MinkowskiSummands.E_Circuit

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace MinkowskiSummands.E

variable {I : Type} [Fintype I] [DecidableEq I]

/-- `A^D`: the points of `A` maximizing `⟨·, D⟩`. -/
noncomputable def argmaxD (A : Finset (I → ℝ)) (D : I → ℝ) : Finset (I → ℝ) :=
  A.filter fun x => ∀ y ∈ A, dot y D ≤ dot x D

theorem mem_argmaxD {A : Finset (I → ℝ)} {D x : I → ℝ} :
    x ∈ argmaxD A D ↔ x ∈ A ∧ ∀ y ∈ A, dot y D ≤ dot x D := by
  simp [argmaxD]

theorem argmaxD_nonempty {A : Finset (I → ℝ)} (hA : A.Nonempty) (D : I → ℝ) : (argmaxD A D).Nonempty := by
  obtain ⟨x, hx, e⟩ := exists_mem_eq_sup' hA (fun x => dot x D)
  exact ⟨x, mem_argmaxD.2 ⟨hx, fun y hy => e ▸ le_sup' (fun x => dot x D) hy⟩⟩

/-- The gates of the pruned circuit `Φ^D`: every wire `h → g` into a maximum gate with `f_h(D) < f_g(D)` is deleted. -/
noncomputable def pruneGate (C : STC I) (D : I → ℝ) (j : Fin C.m) : Gate I C.m :=
  match C.gate j with
  | .max l => .max (l.filter fun h => C.eval D h = C.eval D j)
  | g => g

theorem pruneGate_max (C : STC I) (D : I → ℝ) {j : Fin C.m} {l} (h : C.gate j = .max l) :
    pruneGate C D j = .max (l.filter fun h => C.eval D h = C.eval D j) := by
  simp [pruneGate, h]

theorem eval_child_le (C : STC I) (D : I → ℝ) {j : Fin C.m} {l} (h : C.gate j = .max l) {k} (hk : k ∈ l) :
    C.eval D k ≤ C.eval D j := by
  have hne : l.toFinset.Nonempty := (List.toFinset_nonempty_iff _).2 (C.max_wf j l h).1
  rw [eval_max C D h hne]
  exact le_sup' (C.eval D) (List.mem_toFinset.2 hk)

theorem exists_child_eq (C : STC I) (D : I → ℝ) {j : Fin C.m} {l} (h : C.gate j = .max l) :
    ∃ k ∈ l, C.eval D k = C.eval D j := by
  have hne : l.toFinset.Nonempty := (List.toFinset_nonempty_iff _).2 (C.max_wf j l h).1
  obtain ⟨k, hk, e⟩ := exists_mem_eq_sup' hne (C.eval D)
  exact ⟨k, List.mem_toFinset.1 hk, by rw [eval_max C D h hne, e]⟩

/-- The pruned circuit `Φ^D` of `lem:prune`. -/
noncomputable def STC.prune (C : STC I) (D : I → ℝ) : STC I where
  m := C.m
  gate := pruneGate C D
  out := C.out
  max_wf := by
    intro j l' h'
    cases h : C.gate j with
    | max l =>
      rw [pruneGate_max C D h] at h'
      cases h'
      obtain ⟨k, hk, e⟩ := exists_child_eq C D h
      refine ⟨?_, fun c hc => (C.max_wf j l h).2 c (List.mem_filter.1 hc).1⟩
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hk, by simpa using e⟩)
    | _ => simp [pruneGate, h] at h'
  add_wf := by
    intro j a b h'
    cases h : C.gate j with
    | add a' b' => simp [pruneGate, h] at h'; obtain ⟨rfl, rfl⟩ := h'; exact C.add_wf j _ _ h
    | max l => simp [pruneGate, h] at h'
    | _ => simp [pruneGate, h] at h'
  scal_wf := by
    intro j c a h'
    cases h : C.gate j with
    | scal c' a' => simp [pruneGate, h] at h'; obtain ⟨rfl, rfl⟩ := h'; exact C.scal_wf j _ _ h
    | max l => simp [pruneGate, h] at h'
    | _ => simp [pruneGate, h] at h'

theorem argmaxD_add (A B : Finset (I → ℝ)) (hA : A.Nonempty) (hB : B.Nonempty) (D : I → ℝ) :
    argmaxD (image₂ (· + ·) A B) D = image₂ (· + ·) (argmaxD A D) (argmaxD B D) := by
  obtain ⟨a0, ha0⟩ := argmaxD_nonempty hA D
  obtain ⟨b0, hb0⟩ := argmaxD_nonempty hB D
  rw [mem_argmaxD] at ha0 hb0
  ext z
  simp only [mem_argmaxD, mem_image₂]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hmax⟩
    have h1 := hmax (a0 + y) ⟨a0, ha0.1, y, hy, rfl⟩
    have h2 := hmax (x + b0) ⟨x, hx, b0, hb0.1, rfl⟩
    simp only [dot_add_left] at h1 h2
    refine ⟨x, ⟨hx, fun x' hx' => ?_⟩, y, ⟨hy, fun y' hy' => ?_⟩, rfl⟩
    · linarith [ha0.2 x' hx', hb0.2 y hy]
    · linarith [hb0.2 y' hy', ha0.2 x hx]
  · rintro ⟨x, ⟨hx, hxm⟩, y, ⟨hy, hym⟩, rfl⟩
    refine ⟨⟨x, hx, y, hy, rfl⟩, ?_⟩
    rintro _ ⟨x', hx', y', hy', rfl⟩
    simp only [dot_add_left]
    linarith [hxm x' hx', hym y' hy']

theorem argmaxD_smul (A : Finset (I → ℝ)) {c : ℝ} (hc : 0 < c) (D : I → ℝ) :
    argmaxD (A.image (c • ·)) D = (argmaxD A D).image (c • ·) := by
  ext z
  simp only [mem_argmaxD, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    dot_smul_left]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    refine ⟨x, ⟨hx, fun y hy => ?_⟩, rfl⟩
    have := hmax y hy
    rw [dot_smul_left] at this
    exact le_of_mul_le_mul_left this hc
  · rintro ⟨x, ⟨hx, hxm⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun y hy => ?_⟩
    rw [dot_smul_left]
    exact mul_le_mul_of_nonneg_left (hxm y hy) hc.le

/-- **`lem:prune`**, coefficient sets: every gate of `Φ^D` has coefficient set `A_g^D`. -/
theorem prune_coeff (C : STC I) (D : I → ℝ) :
    ∀ j : Fin C.m, (C.prune D).coeff j = argmaxD (C.coeff j) D := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  cases h : C.gate j with
  | input i =>
    have h' : (C.prune D).gate j = .input i := by simp [STC.prune, pruneGate, h]
    rw [coeff_input _ h', coeff_input C h]
    ext x; simp only [mem_argmaxD, mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun y hy => by rw [hy]⟩
    · exact fun h => h.1
  | zero =>
    have h' : (C.prune D).gate j = .zero := by simp [STC.prune, pruneGate, h]
    rw [coeff_zero _ h', coeff_zero C h]
    ext x; simp only [mem_argmaxD, mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun y hy => by rw [hy]⟩
    · exact fun h => h.1
  | add a b =>
    have h' : (C.prune D).gate j = .add a b := by simp [STC.prune, pruneGate, h]
    obtain ⟨ha, hb⟩ := C.add_wf j a b h
    rw [coeff_add _ h', coeff_add C h, ih a ha, ih b hb,
      argmaxD_add _ _ (C.coeff_nonempty a) (C.coeff_nonempty b)]
  | scal c a =>
    have h' : (C.prune D).gate j = .scal c a := by simp [STC.prune, pruneGate, h]
    obtain ⟨hc, ha⟩ := C.scal_wf j c a h
    rw [coeff_scal _ h', coeff_scal C h, ih a ha, argmaxD_smul _ hc]
  | max l =>
    have h' : (C.prune D).gate j = .max (l.filter fun h => C.eval D h = C.eval D j) := by
      simp [STC.prune, pruneGate, h]
    rw [coeff_max _ h', coeff_max C h]
    have hlt := (C.max_wf j l h).2
    ext x
    simp only [mem_biUnion, List.mem_toFinset, mem_argmaxD]
    -- `f_g(D) = max_{y ∈ A_g} ⟨y, D⟩`
    have hval : ∀ k, C.eval D k = (C.coeff k).sup' (C.coeff_nonempty k) (fun x => dot x D) :=
      fun k => eval_eq C D k
    constructor
    · rintro ⟨k, hkf, hx⟩
      obtain ⟨hk, hke⟩ := List.mem_filter.1 hkf
      have hke : C.eval D k = C.eval D j := of_decide_eq_true hke
      rw [ih k (hlt k hk), mem_argmaxD] at hx
      obtain ⟨hxk, hxm⟩ := hx
      have hdx : dot x D = C.eval D k := by
        rw [hval k]
        exact le_antisymm (le_sup' (fun x => dot x D) hxk) (sup'_le _ _ hxm)
      refine ⟨⟨k, hk, hxk⟩, ?_⟩
      rintro y ⟨k', hk', hyk'⟩
      have : dot y D ≤ C.eval D k' := by rw [hval k']; exact le_sup' (fun x => dot x D) hyk'
      linarith [eval_child_le C D h hk']
    · rintro ⟨⟨k, hk, hxk⟩, hxm⟩
      have hdx : dot x D ≤ C.eval D k := by rw [hval k]; exact le_sup' (fun x => dot x D) hxk
      have hge : C.eval D j ≤ dot x D := by
        obtain ⟨k', hk', e⟩ := exists_child_eq C D h
        obtain ⟨y, hy, ey⟩ := exists_mem_eq_sup' (C.coeff_nonempty k') (fun x => dot x D)
        have := hxm y ⟨k', hk', hy⟩
        rw [← e, hval k', ey]; exact this
      have hkj := eval_child_le C D h hk
      refine ⟨k, List.mem_filter.2 ⟨hk, decide_eq_true (by linarith)⟩, ?_⟩
      rw [ih k (hlt k hk), mem_argmaxD]
      refine ⟨hxk, fun y hy => hxm y ⟨k, hk, hy⟩⟩

/-- **`lem:prune`**: `Φ^D` computes the support function of `A_out^D` (whose convex hull is the face `K^D`). -/
theorem prune_eval (C : STC I) (D w : I → ℝ) :
    (C.prune D).eval w (C.prune D).out =
      (argmaxD (C.coeff C.out) D).sup' (argmaxD_nonempty (C.coeff_nonempty _) D) (fun x => dot x w) := by
  rw [eval_eq]
  exact sup'_congr _ (prune_coeff C D C.out) fun _ _ => rfl

/-- **`lem:prune`**: no more additions. -/
theorem prune_sizePlus (C : STC I) (D : I → ℝ) : (C.prune D).sizePlus = C.sizePlus := by
  have hisAdd : ∀ j : Fin C.m, ((C.prune D).gate j).isAdd = (C.gate j).isAdd := by
    intro j
    show (pruneGate C D j).isAdd = _
    cases h : C.gate j <;> simp [pruneGate, h, Gate.isAdd]
  unfold STC.sizePlus
  exact congrArg Finset.card (Finset.filter_congr fun j _ => by rw [hisAdd j])

/-- **`lem:prune`**: no more maximum wires. -/
theorem prune_W (C : STC I) (D : I → ℝ) : (C.prune D).W ≤ C.W := by
  unfold STC.W
  apply sum_le_sum
  intro j _
  have e : (C.prune D).gate j = pruneGate C D j := rfl
  rw [e]
  cases h : C.gate j with
  | max l => simp only [pruneGate, h]; exact List.length_filter_le _ _
  | _ => simp [pruneGate, h]


/-! ## `lem:subst` (Substitution) -/

/-- Coefficient sets are non-negative (`A_g ⊆ ℝ^I_{≥0}`). -/
theorem coeff_nonneg (C : STC I) : ∀ j : Fin C.m, ∀ x ∈ C.coeff j, 0 ≤ x := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  intro x hx
  cases h : C.gate j with
  | input i =>
    rw [coeff_input C h, mem_singleton] at hx; subst hx
    intro c; simp only [Pi.zero_apply, Pi.single_apply]; split_ifs <;> norm_num
  | zero => rw [coeff_zero C h, mem_singleton] at hx; subst hx; exact le_rfl
  | max l =>
    rw [coeff_max C h, mem_biUnion] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    exact ih k ((C.max_wf j l h).2 k (List.mem_toFinset.1 hk)) x hxk
  | add a b =>
    rw [coeff_add C h] at hx
    obtain ⟨x1, h1, x2, h2, rfl⟩ := mem_image₂.1 hx
    exact add_nonneg (ih a (C.add_wf j a b h).1 x1 h1) (ih b (C.add_wf j a b h).2 x2 h2)
  | scal c a =>
    rw [coeff_scal C h] at hx
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
    exact smul_nonneg (C.scal_wf j c a h).1.le (ih a (C.scal_wf j c a h).2 x' hx')

/-- Nodes `(g, x)` of a derivation of `u ∈ A_out`, together with the data `(α, y)` passed down as in `lem:subst`: a
maximum gate passes `(α, y)` to the chosen child, a scalar gate `λ` passes `(λα, y)` to its child (which carries
`x/λ`), an addition gate passes `(α, y + α x_sib)`. -/
inductive DNode (C : STC I) (u : I → ℝ) : Fin C.m → (I → ℝ) → ℝ → (I → ℝ) → Prop
  | root (hu : u ∈ C.coeff C.out) : DNode C u C.out u 1 0
  | max {g h : Fin C.m} {l} {x : I → ℝ} {α : ℝ} {y : I → ℝ} (hg : C.gate g = .max l) (hh : h ∈ l)
      (hx : x ∈ C.coeff h) : DNode C u g x α y → DNode C u h x α y
  | scal {g h : Fin C.m} {c : ℝ} {x : I → ℝ} {α : ℝ} {y : I → ℝ} (hg : C.gate g = .scal c h) :
      DNode C u g x α y → DNode C u h (c⁻¹ • x) (c * α) y
  | addL {g a b : Fin C.m} {x x1 x2 : I → ℝ} {α : ℝ} {y : I → ℝ} (hg : C.gate g = .add a b)
      (h1 : x1 ∈ C.coeff a) (h2 : x2 ∈ C.coeff b) (hs : x1 + x2 = x) :
      DNode C u g x α y → DNode C u a x1 α (y + α • x2)
  | addR {g a b : Fin C.m} {x x1 x2 : I → ℝ} {α : ℝ} {y : I → ℝ} (hg : C.gate g = .add a b)
      (h1 : x1 ∈ C.coeff a) (h2 : x2 ∈ C.coeff b) (hs : x1 + x2 = x) :
      DNode C u g x α y → DNode C u b x2 α (y + α • x1)

/-- **`lem:subst` (Substitution, [HS]).** At a node `(g, x)` of a derivation of `u`, with the data `(α, y)` passed down
as described: `x ∈ A_g`, `α > 0`, `y ≥ 0`, `u = α x + y`, and `α x' + y ∈ A_out` for every `x' ∈ A_g`. -/
theorem subst {C : STC I} {u : I → ℝ} {g : Fin C.m} {x : I → ℝ} {α : ℝ} {y : I → ℝ}
    (h : DNode C u g x α y) :
    x ∈ C.coeff g ∧ 0 < α ∧ 0 ≤ y ∧ u = α • x + y ∧ ∀ x' ∈ C.coeff g, α • x' + y ∈ C.coeff C.out := by
  induction h with
  | root hu => exact ⟨hu, one_pos, le_rfl, by simp, fun x' hx' => by simpa using hx'⟩
  | @max g h l x α y hg hh hx _ ih =>
    obtain ⟨-, hα, hy, hu, hsub⟩ := ih
    have hsub' : C.coeff h ⊆ C.coeff g := by
      rw [coeff_max C hg]; exact subset_biUnion_of_mem C.coeff (List.mem_toFinset.2 hh)
    exact ⟨hx, hα, hy, hu, fun x' hx' => hsub x' (hsub' hx')⟩
  | @scal g h c x α y hg _ ih =>
    obtain ⟨hx, hα, hy, hu, hsub⟩ := ih
    have hc := (C.scal_wf g c h hg).1
    rw [coeff_scal C hg] at hx hsub
    obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hx
    refine ⟨by rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul], mul_pos hc hα, hy, ?_, fun x' hx' => ?_⟩
    · rw [hu, smul_smul, smul_smul, smul_smul]
      congr 2
      field_simp
    · have := hsub (c • x') (mem_image_of_mem _ hx')
      rwa [smul_smul, mul_comm] at this
  | @addL g a b x x1 x2 α y hg h1 h2 hs _ ih =>
    obtain ⟨-, hα, hy, hu, hsub⟩ := ih
    refine ⟨h1, hα, add_nonneg hy (smul_nonneg hα.le (coeff_nonneg C b x2 h2)), ?_, fun x' hx' => ?_⟩
    · rw [hu, ← hs, smul_add]; abel
    · have := hsub (x' + x2) (by rw [coeff_add C hg]; exact mem_image₂_of_mem hx' h2)
      convert this using 1; rw [smul_add]; abel
  | @addR g a b x x1 x2 α y hg h1 h2 hs _ ih =>
    obtain ⟨-, hα, hy, hu, hsub⟩ := ih
    refine ⟨h2, hα, add_nonneg hy (smul_nonneg hα.le (coeff_nonneg C a x1 h1)), ?_, fun x' hx' => ?_⟩
    · rw [hu, ← hs, smul_add]; abel
    · have := hsub (x1 + x') (by rw [coeff_add C hg]; exact mem_image₂_of_mem h1 hx')
      convert this using 1; rw [smul_add]; abel

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.prune_coeff
#print axioms MinkowskiSummands.E.prune_eval
#print axioms MinkowskiSummands.E.prune_sizePlus
#print axioms MinkowskiSummands.E.prune_W
#print axioms MinkowskiSummands.E.coeff_nonneg
#print axioms MinkowskiSummands.E.subst
