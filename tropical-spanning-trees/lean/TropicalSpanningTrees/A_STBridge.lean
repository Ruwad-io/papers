/-
# Article A1 — bridge to `SpanningTree.lean`: `TropicalSpanningTrees.Model.main_theorem` follows from `thm_main`

`TropicalSpanningTrees.Model.STC` (straight-line program, indices read with `getD`, an index that is not earlier reads `0`)
is translated into a `Circ` with one extra `zero` gate in front (`toCirc`); the translation keeps the
computed function and does not increase the number of `+` gates.  Then `TropicalSpanningTrees.Model.main_theorem`'s
statement (`e^{n/2048} ≤ size₊`) is derived from `thm_main` (`S(n) ≤ size₊`) and from `size₊ ≥ 2`.
`SpanningTree.lean` itself is not modified: the statement is reproved here as `stc_main_theorem`.
-/
import TropicalSpanningTrees.SpanningTree
import TropicalSpanningTrees.A_STMain

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace TropicalSpanningTrees.A

namespace Bridge

variable {I : Type}

theorem evalGates_append (w : I → ℝ) (l : List (TropicalSpanningTrees.Model.Gate I)) (g : TropicalSpanningTrees.Model.Gate I) :
    TropicalSpanningTrees.Model.evalGates w (l ++ [g]) = TropicalSpanningTrees.Model.evalGates w l ++ [g.eval w (TropicalSpanningTrees.Model.evalGates w l)] := by
  unfold TropicalSpanningTrees.Model.evalGates; rw [List.foldl_append]; rfl

theorem length_evalGates (w : I → ℝ) (l : List (TropicalSpanningTrees.Model.Gate I)) :
    (TropicalSpanningTrees.Model.evalGates w l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l g ih => rw [evalGates_append]; simp [ih]

theorem evalGates_get (w : I → ℝ) (l : List (TropicalSpanningTrees.Model.Gate I)) : ∀ k (hk : k < l.length),
    (TropicalSpanningTrees.Model.evalGates w l)[k]'(by rw [length_evalGates]; exact hk) =
      (l[k]).eval w (TropicalSpanningTrees.Model.evalGates w (l.take k)) := by
  induction l using List.reverseRecOn with
  | nil => intro k hk; simp at hk
  | append_singleton l g ih =>
    intro k hk
    have hk' : k < l.length + 1 := by simpa using hk
    simp only [evalGates_append]
    rcases Nat.lt_or_ge k l.length with h | h
    · rw [List.getElem_append_left (by rw [length_evalGates]; exact h), ih k h,
        List.getElem_append_left h, List.take_append_of_le_length h.le]
    · have hkl : k = l.length := by omega
      subst hkl
      rw [List.getElem_append_right (by rw [length_evalGates]), List.getElem_append_right le_rfl]
      simp [length_evalGates]

theorem evalGates_take (w : I → ℝ) (l : List (TropicalSpanningTrees.Model.Gate I)) (k : ℕ) :
    TropicalSpanningTrees.Model.evalGates w (l.take k) = (TropicalSpanningTrees.Model.evalGates w l).take k := by
  apply List.ext_getElem
  · simp [length_evalGates]
  · intro i h1 h2
    have hi : i < (l.take k).length := by rwa [length_evalGates] at h1
    have hil : i < l.length := by simp at hi; omega
    rw [evalGates_get w _ i hi, List.getElem_take, List.getElem_take, evalGates_get w l i hil,
      List.take_take]
    simp at hi; rw [min_eq_left (by omega)]

/-- An index `j` read by gate `m` (a gate of `Circ` numbered `m ≥ 1`): earlier gate `j + 1` if
`j < m - 1`, otherwise the `zero` gate `0`. -/
def idx {m : ℕ} (hm : 0 < m) (j : ℕ) : Fin m :=
  if h : j + 1 < m then ⟨j + 1, h⟩ else ⟨0, hm⟩

/-- Translation of one gate. -/
def trGate {m : ℕ} (hm : 0 < m) : (g : TropicalSpanningTrees.Model.Gate I) → g.PosScalar → Kind I m
  | .var i, _ => .var i
  | .zero, _ => .zero
  | .max j js, _ => .max (insert (idx hm j) (js.map (idx hm)).toFinset) (insert_nonempty _ _)
  | .add j k, _ => .add (idx hm j) (idx hm k)
  | .smul c j, hg => .smul c hg (idx hm j)

/-- The translated circuit: gate `0` is `zero`, gate `k + 1` is the `k`-th gate of the program. -/
noncomputable def toCirc (Φ : TropicalSpanningTrees.Model.STC I) : Circ I where
  size := Φ.gates.length + 1
  kind := fun k =>
    if h : k.val = 0 then .zero
    else trGate (m := k.val) (by omega) (Φ.gates[k.val - 1]'(by have := k.2; omega))
      (Φ.pos _ (List.getElem_mem _))
  out := ⟨Φ.gates.length, by omega⟩

theorem kind_succ (Φ : TropicalSpanningTrees.Model.STC I) {k : ℕ} (hk : k < Φ.gates.length) (g : TropicalSpanningTrees.Model.Gate I)
    (hg : g.PosScalar) (h : g = Φ.gates[k]) :
    (toCirc Φ).kind ⟨k + 1, by show _ < Φ.gates.length + 1; omega⟩ = trGate (m := k + 1) (by omega) g hg := by
  subst h; rfl

theorem eval_zero_gate (Φ : TropicalSpanningTrees.Model.STC I) (w : I → ℝ) (i : Fin (toCirc Φ).size) (hi : i.val = 0) :
    (toCirc Φ).eval w i = 0 := by
  apply Circ.eval_zero
  obtain ⟨i, hi'⟩ := i
  simp only at hi; subst hi
  rfl

theorem foldl_max_ge (L : List ℝ) : ∀ b : ℝ, b ≤ L.foldl max b ∧ ∀ x ∈ L, x ≤ L.foldl max b := by
  induction L with
  | nil => intro b; simp
  | cons a L ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b a)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨(le_max_left b a).trans h1, ?_⟩
    rintro x (rfl | hx)
    · exact (le_max_right b x).trans h1
    · exact h2 x hx

theorem foldl_max_mem (L : List ℝ) : ∀ b : ℝ, L.foldl max b = b ∨ L.foldl max b ∈ L := by
  induction L with
  | nil => intro b; simp
  | cons a L ih =>
    intro b
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max b a) with h | h
    · rw [h]; rcases max_choice b a with h' | h' <;> rw [h'] <;> simp
    · exact Or.inr (Or.inr h)

/-- The translation computes the same values: gate `k + 1` of `toCirc Φ` computes the value of the
`k`-th gate of the program. -/
theorem eval_toCirc (Φ : TropicalSpanningTrees.Model.STC I) (w : I → ℝ) : ∀ k (hk : k < Φ.gates.length),
    (toCirc Φ).eval w ⟨k + 1, by show _ < Φ.gates.length + 1; omega⟩ =
      (TropicalSpanningTrees.Model.evalGates w Φ.gates)[k]'(by rw [length_evalGates]; exact hk) := by
  intro k
  induction' k using Nat.strong_induction_on with k ih
  intro hk
  set vals := TropicalSpanningTrees.Model.evalGates w (Φ.gates.take k) with hvals
  have hlen : vals.length = k := by rw [hvals, length_evalGates]; simp; omega
  have hidx : ∀ j, (toCirc Φ).eval w ((toCirc Φ).lift (k := ⟨k + 1, by show _ < Φ.gates.length + 1; omega⟩)
      (idx (m := k + 1) (by omega) j)) = vals.getD j 0 := by
    intro j
    unfold idx
    split_ifs with hj
    · have hjk : j < k := by omega
      have := ih j hjk (by omega)
      have e : (toCirc Φ).lift (k := ⟨k + 1, by show _ < Φ.gates.length + 1; omega⟩) (⟨j + 1, hj⟩ : Fin (k + 1)) =
          ⟨j + 1, by show _ < Φ.gates.length + 1; omega⟩ := rfl
      rw [e, this, hvals, evalGates_take, List.getD_eq_getElem?_getD, List.getElem?_take,
        if_pos hjk, List.getElem?_eq_getElem (by rw [length_evalGates]; omega)]
      rfl
    · rw [eval_zero_gate Φ w _ rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  rw [evalGates_get w Φ.gates k hk]
  have hpos := Φ.pos _ (List.getElem_mem hk)
  revert hpos
  generalize hg : Φ.gates[k] = g
  intro hpos
  have hkind := kind_succ Φ hk g hpos hg.symm
  cases g with
  | var i => rw [Circ.eval_var _ _ hkind]; rfl
  | zero => rw [Circ.eval_zero _ _ hkind]; rfl
  | add a b =>
    rw [Circ.eval_add _ _ hkind, hidx, hidx]; rfl
  | smul c a =>
    rw [Circ.eval_smul _ _ hkind, hidx]; rfl
  | max j js =>
    rw [Circ.eval_max _ _ hkind]
    simp only [TropicalSpanningTrees.Model.Gate.eval]
    set F : ℕ → ℝ := fun j => vals.getD j 0
    obtain ⟨hb, hL⟩ := foldl_max_ge (js.map F) (F j)
    apply le_antisymm
    · refine sup'_le _ _ fun a ha => ?_
      rw [mem_insert, List.mem_toFinset, List.mem_map] at ha
      rcases ha with rfl | ⟨j', hj', rfl⟩
      · rw [hidx]; exact hb
      · rw [hidx]; exact hL _ (List.mem_map.2 ⟨j', hj', rfl⟩)
    · rcases foldl_max_mem (js.map F) (F j) with h | h
      · rw [h]; show vals.getD j 0 ≤ _; rw [← hidx j]
        exact le_sup' (fun a => (toCirc Φ).eval w ((toCirc Φ).lift a)) (mem_insert_self _ _)
      · obtain ⟨j', hj', hj'e⟩ := List.mem_map.1 h
        rw [← hj'e]; show vals.getD j' 0 ≤ _; rw [← hidx j']
        exact le_sup' (fun a => (toCirc Φ).eval w ((toCirc Φ).lift a))
          (mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨j', hj', rfl⟩)))

theorem value_toCirc (Φ : TropicalSpanningTrees.Model.STC I) (w : I → ℝ) : (toCirc Φ).value w = Φ.eval w := by
  unfold Circ.value TropicalSpanningTrees.Model.STC.eval
  rcases Nat.eq_zero_or_pos Φ.gates.length with h | h
  · rw [eval_zero_gate _ _ _ (show Φ.gates.length = 0 from h)]
    have : TropicalSpanningTrees.Model.evalGates w Φ.gates = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_evalGates, h])
    rw [this]; rfl
  · obtain ⟨L, hL⟩ : ∃ L, Φ.gates.length = L + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have e : (toCirc Φ).out = ⟨L + 1, by show _ < Φ.gates.length + 1; omega⟩ :=
      Fin.ext (show Φ.gates.length = L + 1 from hL)
    rw [e, eval_toCirc Φ w L (by omega), List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp [length_evalGates, hL]

theorem card_filter_fin {α : Type} (p : α → Bool) : ∀ l : List α,
    (univ.filter (fun i : Fin l.length => p l[i] = true)).card = (l.filter p).length
  | [] => rfl
  | a :: l => by
    have ih := card_filter_fin p l
    rw [card_filter] at ih ⊢
    show (∑ i : Fin (l.length + 1), if p (a :: l)[i.val] = true then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_succ, Fin.val_zero, List.getElem_cons_succ, List.getElem_cons_zero, ih,
      List.filter_cons]
    split <;> simp_all <;> omega

theorem isAdd_succ (Φ : TropicalSpanningTrees.Model.STC I) {k : ℕ} (hk : k < Φ.gates.length) :
    (toCirc Φ).isAdd ⟨k + 1, by show _ < Φ.gates.length + 1; omega⟩ = (Φ.gates[k]).isAdd := by
  have hpos := Φ.pos _ (List.getElem_mem hk)
  revert hpos
  generalize hg : Φ.gates[k] = g
  intro hpos
  have hkind := kind_succ Φ hk g hpos hg.symm
  unfold Circ.isAdd
  rw [hkind]
  cases g <;> rfl

theorem sizePlus_toCirc (Φ : TropicalSpanningTrees.Model.STC I) : (toCirc Φ).sizePlus ≤ Φ.sizePlus := by
  unfold Circ.sizePlus TropicalSpanningTrees.Model.STC.sizePlus
  rw [← card_filter_fin]
  have hsub : (toCirc Φ).addGates ⊆
      (univ.filter (fun i : Fin Φ.gates.length => Φ.gates[i].isAdd = true)).image
        (fun i => (⟨i.val + 1, by have := i.2; show _ < Φ.gates.length + 1; omega⟩ :
          Fin (toCirc Φ).size)) := by
    intro k hk
    simp only [Circ.addGates, mem_filter, mem_univ, true_and] at hk
    have hk0 : k.val ≠ 0 := by
      intro h0
      have : (toCirc Φ).kind k = .zero := by
        obtain ⟨k, hk'⟩ := k; simp only at h0; subst h0; rfl
      unfold Circ.isAdd at hk; rw [this] at hk; simp at hk
    have hkl : k.val - 1 < Φ.gates.length := by
      have h' : k.val < Φ.gates.length + 1 := k.2; omega
    have e : k = ⟨(k.val - 1) + 1, by show _ < Φ.gates.length + 1; omega⟩ :=
      Fin.ext (by simp; omega)
    rw [mem_image]
    refine ⟨⟨k.val - 1, hkl⟩, ?_, e.symm⟩
    rw [e, isAdd_succ Φ hkl] at hk
    simpa using hk
  exact (card_le_card hsub).trans card_image_le

end Bridge

/-! ### `size₊ ≥ 2` -/

namespace Circ

variable {I : Type} [Fintype I] [DecidableEq I]

/-- If `size₊(Φ) ≤ 1`, every `x ∈ A_k` has at most `1 + #{+ gates ≤ k}` nonzero coordinates. -/
theorem supp_le (Φ : Circ I) (h1 : Φ.sizePlus ≤ 1) : ∀ k : Fin Φ.size, ∀ x ∈ Φ.A k,
    (univ.filter (fun e => x e ≠ 0)).card ≤ 1 + (Φ.addGates.filter (fun g => g.val ≤ k.val)).card := by
  intro k
  induction' hv : k.val using Nat.strong_induction_on with v ih generalizing k
  subst hv
  intro x hx
  have mono : ∀ a : Fin k, (Φ.addGates.filter (fun g => g.val ≤ (Φ.lift a).val)).card ≤
      (Φ.addGates.filter (fun g => g.val ≤ k.val)).card := by
    intro a
    apply card_le_card; intro g hg
    rw [mem_filter] at hg ⊢
    exact ⟨hg.1, hg.2.trans (Φ.lift_lt a).le⟩
  have ih' : ∀ a : Fin k, ∀ y ∈ Φ.A (Φ.lift a), (univ.filter (fun e => y e ≠ 0)).card ≤
      1 + (Φ.addGates.filter (fun g => g.val ≤ (Φ.lift a).val)).card :=
    fun a => ih _ (Φ.lift_lt a) _ rfl
  cases hk : Φ.kind k with
  | var i =>
    rw [Φ.A_var hk, mem_singleton] at hx; subst hx
    have : univ.filter (fun e => (Pi.single i (1 : ℝ) : I → ℝ) e ≠ 0) ⊆ {i} := by
      intro e he; simp only [mem_filter, mem_univ, true_and] at he
      rw [mem_singleton]; by_contra hne; exact he (by simp [Pi.single_apply, hne])
    exact (card_le_card this).trans (by simp)
  | zero =>
    rw [Φ.A_zero hk, mem_singleton] at hx; subst hx
    simp
  | max s hs =>
    rw [Φ.A_max hk, mem_biUnion] at hx
    obtain ⟨a, -, hxa⟩ := hx
    exact (ih' a x hxa).trans (by have := mono a; omega)
  | smul c hc a =>
    rw [Φ.A_smul hk, mem_image] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    have : univ.filter (fun e => (c • x₀) e ≠ 0) = univ.filter (fun e => x₀ e ≠ 0) := by
      ext e; simp [hc.ne']
    rw [this]; exact (ih' a x₀ hx₀).trans (by have := mono a; omega)
  | add a b =>
    rw [Φ.A_add hk, mem_image₂] at hx
    obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := hx
    have hkA : k ∈ Φ.addGates := Φ.mem_addGates hk
    have honly : ∀ g ∈ Φ.addGates, g = k := by
      intro g hg
      have : Φ.addGates.card ≤ 1 := h1
      exact card_le_one.1 this g hg k hkA
    have hzero : ∀ c : Fin k, (Φ.addGates.filter (fun g => g.val ≤ (Φ.lift c).val)).card = 0 := by
      intro c
      rw [card_eq_zero, filter_eq_empty_iff]
      intro g hg hle
      rw [honly g hg] at hle
      have := Φ.lift_lt c; omega
    have hk1 : 1 ≤ (Φ.addGates.filter (fun g => g.val ≤ k.val)).card :=
      card_pos.2 ⟨k, mem_filter.2 ⟨hkA, le_rfl⟩⟩
    have hsub : univ.filter (fun e => (x₁ + x₂) e ≠ 0) ⊆
        univ.filter (fun e => x₁ e ≠ 0) ∪ univ.filter (fun e => x₂ e ≠ 0) := by
      intro e he
      simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at he ⊢
      by_contra hc; push Not at hc; exact he (by rw [hc.1, hc.2, add_zero])
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have a1 := ih' a x₁ h₁; have b1 := ih' b x₂ h₂
    rw [hzero a] at a1; rw [hzero b] at b1
    omega

/-- `size₊(Φ) ≥ 2` as soon as `Φ(𝟙_{e}) ≤ 1` for all `e` and `Φ(𝟙_B) > 2` for some `B`. -/
theorem two_le_sizePlus (Φ : Circ I) (h1 : ∀ e, Φ.value (ind {e}) ≤ 1) (B : Finset I)
    (hB : 2 < Φ.value (ind B)) : 2 ≤ Φ.sizePlus := by
  by_contra h
  push Not at h
  obtain ⟨-, u, hu, hue⟩ := Φ.isGreatest_eval (ind B) Φ.out
  rw [dot_ind] at hue
  have hs := Φ.supp_le (by omega) Φ.out u hu
  have hc : (Φ.addGates.filter (fun g => g.val ≤ Φ.out.val)).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans (by unfold sizePlus at h; omega)
  have hu1 : ∀ e, u e ≤ 1 := fun e => by
    have := (Φ.le_value hu {e}).trans (h1 e); simpa using this
  have hsum : ∑ e ∈ B, u e ≤ ((univ.filter (fun e => u e ≠ 0)).card : ℝ) := by
    calc ∑ e ∈ B, u e ≤ ∑ e ∈ univ.filter (fun e => u e ≠ 0), u e := by
          rw [← sum_filter_add_sum_filter_not B (fun e => u e ≠ 0)]
          have : ∑ e ∈ B.filter (fun e => ¬ u e ≠ 0), u e = 0 :=
            sum_eq_zero fun e he => by simpa using (mem_filter.1 he).2
          rw [this, add_zero]
          apply sum_le_sum_of_subset_of_nonneg
          · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he.2
          · intro e _ _; exact Φ.A_nonneg _ u hu e
      _ ≤ ∑ _e ∈ univ.filter (fun e => u e ≠ 0), (1 : ℝ) := sum_le_sum fun e _ => hu1 e
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hn2 : (univ.filter (fun e => u e ≠ 0)).card ≤ 2 := by omega
  have : ((univ.filter (fun e => u e ≠ 0)).card : ℝ) ≤ 2 := by exact_mod_cast hn2
  unfold value at hB
  linarith

end Circ

/-! ### Sets versus finsets, and the bound `e^{n/2048}` -/

namespace Bridge

variable {n : ℕ}

theorem ind_coe (F : Finset (Edge n)) : TropicalSpanningTrees.Model.ind (↑F : Set (Edge n)) = Circ.ind F := by
  funext e; simp [TropicalSpanningTrees.Model.ind, Circ.ind, Set.indicator_apply]

theorem ind_singleton (e : Edge n) : TropicalSpanningTrees.Model.ind ({e} : Set (Edge n)) = Circ.ind {e} := by
  rw [← coe_singleton, ind_coe]

theorem edgesIn_coe (S : Finset (Fin n)) : TropicalSpanningTrees.Model.edgesIn S = ↑(TropicalSpanningTrees.A.edgesIn S) := by
  ext e; simp [TropicalSpanningTrees.Model.edgesIn, TropicalSpanningTrees.A.edgesIn]

theorem pathEdges_coe (σ : Equiv.Perm (Fin n)) : TropicalSpanningTrees.Model.pathEdges σ = ↑(pathE σ) := by
  ext e
  simp only [TropicalSpanningTrees.Model.pathEdges, Set.mem_setOf_eq, mem_coe, pathE, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, h, he⟩
    refine ⟨⟨i.val, ?_⟩, Subtype.ext (by rw [he]; rfl)⟩
    omega
  · rintro ⟨i, rfl⟩
    have hi := i.2
    refine ⟨⟨i.val, by omega⟩, ?_, rfl⟩
    show i.val + 1 < n
    omega

/-- `e^{n/2048} ≤ s` as soon as `s ≥ 2` and `s ≥ S(n)` (`n ≥ 4`). -/
theorem exp_le_of (n : ℕ) (s : ℕ) (h2 : 2 ≤ s) (hS : Sn n ≤ s) :
    Real.exp ((n : ℝ) / 2048) ≤ s := by
  have h2R : (2 : ℝ) ≤ s := by exact_mod_cast h2
  by_cases hn : n ≤ 1419
  · have hnR : (n : ℝ) ≤ 1419 := by exact_mod_cast hn
    have hl := Real.log_two_gt_d9
    calc Real.exp ((n : ℝ) / 2048) ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.2; rw [div_le_iff₀ (by norm_num)]; nlinarith
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ s := h2R
  push Not at hn
  refine le_trans ?_ hS
  have hnR : (1420 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold Sn
  rw [le_div_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
  have hq : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ n := by
    calc (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = n := Real.rpow_one _
  have hlog : (1 : ℝ) / 9 ≤ Real.log (9 / 8) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    norm_num at this ⊢; linarith
  set c0 : ℝ := 2021 / 55296
  set c : ℝ := Real.log (9 / 8) / 3 - 1 / 2048
  have hc : c0 ≤ c := by simp only [c0, c]; linarith
  have hc0 : 0 ≤ c0 := by norm_num
  have hexp : (c0 * n) ^ 4 / 24 ≤ Real.exp (c * n) := by
    have h1 : (c0 * n) ^ 4 ≤ (c * n) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc hn0.le) 4
    have h2 := Real.pow_div_factorial_le_exp (c * n) (by nlinarith) 4
    have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24] at h2
    exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans h2
  have h80 : 80 * (n : ℝ) ≤ (c0 * n) ^ 4 / 24 := by
    have h3 : (1420 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hnR 3
    have h4 : (1920 : ℝ) ≤ c0 ^ 4 * 1420 ^ 3 := by simp only [c0]; norm_num
    have h5 : (1920 : ℝ) ≤ c0 ^ 4 * (n : ℝ) ^ 3 :=
      h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have : (c0 * n) ^ 4 / 24 = (c0 ^ 4 * (n : ℝ) ^ 3) * n / 24 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith
  have e : Real.log (9 / 8) * ((n : ℝ) / 3) = (n : ℝ) / 2048 + c * n := by
    simp only [c]; ring
  rw [e, Real.exp_add]
  have hE := Real.exp_pos ((n : ℝ) / 2048)
  calc Real.exp ((n : ℝ) / 2048) * (80 * (n : ℝ) ^ ((1 : ℝ) / 4))
      ≤ Real.exp ((n : ℝ) / 2048) * (80 * n) := by gcongr
    _ ≤ Real.exp ((n : ℝ) / 2048) * Real.exp (c * n) := by
        apply mul_le_mul_of_nonneg_left (h80.trans hexp) hE.le

end Bridge

/-- **`TropicalSpanningTrees.Model.main_theorem` of `SpanningTree.lean`, proved** (same statement, same model `TropicalSpanningTrees.Model.STC`).
A scalar tropical circuit (straight-line program) that passes the four test families on `K_n`,
`n ≥ 4`, has at least `e^{n/2048}` addition gates.  Proof: translation `Bridge.toCirc` (same values,
no more `+` gates), `thm_main` (`S(n) ≤ size₊`, hypothesis (iii) unused), `size₊ ≥ 2`
(`Circ.two_le_sizePlus`), and `e^{n/2048} ≤ max(2, S(n))` (`Bridge.exp_le_of`). -/
theorem stc_main_theorem {n : ℕ} (hn : 4 ≤ n) (Φ : TropicalSpanningTrees.Model.STC (TropicalSpanningTrees.Model.Edge n))
    (h : TropicalSpanningTrees.Model.PassesTests Φ) : Real.exp ((n : ℝ) / 2048) ≤ (Φ.sizePlus : ℝ) := by
  set Ψ := Bridge.toCirc Φ
  have h1 : ∀ e, Ψ.value (Circ.ind {e}) ≤ 1 := by
    intro e; rw [Bridge.value_toCirc, ← Bridge.ind_singleton]; exact h.hEdge e
  have h2 : ∀ S : Finset (Fin n), S.card = 3 → Ψ.value (Circ.ind (edgesIn S)) ≤ 2 := by
    intro S hS
    rw [Bridge.value_toCirc, ← Bridge.ind_coe, ← Bridge.edgesIn_coe]; exact h.hTriangle S hS
  have h4 : ∀ σ : Equiv.Perm (Fin n), (n : ℝ) - 1 ≤ Ψ.value (Circ.ind (pathE σ)) := by
    intro σ
    rw [Bridge.value_toCirc, ← Bridge.ind_coe, ← Bridge.pathEdges_coe]; exact h.hPath σ
  have hS := thm_main n hn Ψ h1 h2 h4
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2' : 2 ≤ Ψ.sizePlus := Ψ.two_le_sizePlus h1 (pathE 1) (by linarith [h4 1])
  have hle : (Ψ.sizePlus : ℝ) ≤ Φ.sizePlus := by exact_mod_cast Bridge.sizePlus_toCirc Φ
  exact (Bridge.exp_le_of n Ψ.sizePlus h2' hS).trans hle

end TropicalSpanningTrees.A

#print axioms TropicalSpanningTrees.A.Bridge.eval_toCirc
#print axioms TropicalSpanningTrees.A.Bridge.value_toCirc
#print axioms TropicalSpanningTrees.A.Bridge.sizePlus_toCirc
#print axioms TropicalSpanningTrees.A.Circ.two_le_sizePlus
#print axioms TropicalSpanningTrees.A.Bridge.exp_le_of
#print axioms TropicalSpanningTrees.A.stc_main_theorem

/-- Main theorem of paper A, as stated in `SpanningTree.lean` (model of that file). -/
theorem TropicalSpanningTrees.Model.main_theorem {n : ℕ} (hn : 4 ≤ n) (Φ : TropicalSpanningTrees.Model.STC (TropicalSpanningTrees.Model.Edge n))
    (h : TropicalSpanningTrees.Model.PassesTests Φ) : Real.exp ((n : ℝ) / 2048) ≤ (Φ.sizePlus : ℝ) :=
  TropicalSpanningTrees.A.stc_main_theorem hn Φ h

#print axioms TropicalSpanningTrees.Model.main_theorem
