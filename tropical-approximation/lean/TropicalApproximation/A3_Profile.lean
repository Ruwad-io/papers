/-
# Article A, partie A3 — lemmes stables (`sec:as-stable`, `sec:as-all`)

* `lem:as-profile` (a)–(d) : `TropicalApproximation.as_profile_a`, `as_profile_b_edge`, `as_profile_b_tri`,
  `as_profile_b_node`, `as_profile_c`, `as_profile_d_sum`, `as_profile_d_node` ;
* `lem:as-chain` : `TropicalApproximation.as_chain_max`, `as_chain_smul`, `as_chain_add`, `as_chain_source` ;
* `lem:as-triangle` : `TropicalApproximation.as_triangle` ;
* `lem:as-exact` (a), (b) : `TropicalApproximation.as_exact_a`, `as_exact_a0`, `as_exact_b` ;
* `lem:as-P` : `TropicalApproximation.as_P`, `as_P_test` ;
* `lem:as-paths` : `TropicalApproximation.as_paths`.

Écarts (à lire) :
* Le graphe `K_n` n'apparaît pas : les arêtes forment un type fini quelconque `I`, et un « triangle » est un
  ensemble `C = {e_ab, e_bc, e_ca}` de trois arêtes distinctes.  Les tests (i), (ii) sont
  `Φ(𝟙_{e}) ≤ 1` pour toute arête et `Φ(𝟙_C) ≤ 2` pour le triangle considéré.  Les énoncés de l'article
  s'obtiennent en prenant `I` = arêtes de `K_n` ; dans (d) le chemin `T` ne sert qu'à nommer `u = u_T` et
  `ς_e = 1 - u_e`, et nous énonçons le résultat pour tout `u ∈ A_out` (c'est plus général).
* `lem:as-exact` est énoncé pour un circuit scalaire quelconque (le facteur `α` d'un nœud est quelconque) ;
  l'article le demande pour un circuit sans porte scalaire (où `α = 1`) : c'est un cas particulier.
* Les antichaînes sont des coupes `Cut D` (voir `A3_Basic`).
-/
import TropicalApproximation.A3_Basic

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TropicalApproximation

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Outils sur les sommes de listes -/

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun t => f t - g t)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun t => f t + g t)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem list_sum_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ t ∈ l, f t ≤ g t) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun t ht => h t (by simp [ht]))

theorem list_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ t ∈ l, 0 ≤ f t) :
    0 ≤ (l.map f).sum := by
  simpa using list_sum_le l (fun _ => 0) f h

theorem lin_wsum (F : Finset I) (l : List (Gate I × ℝ × (I → ℝ))) :
    lin F (wsum l) = (l.map (fun t => t.2.1 * lin F t.2.2)).sum := by
  induction l with
  | nil => simp [wsum]
  | cons t l ih =>
      simp only [wsum, List.map_cons, List.sum_cons, map_add, map_smul, smul_eq_mul] at ih ⊢
      rw [ih]

theorem wsum_apply (e : I) (l : List (Gate I × ℝ × (I → ℝ))) :
    wsum l e = (l.map (fun t => t.2.1 * t.2.2 e)).sum := by
  have := lin_wsum {e} l
  simpa [lin_apply] using this

theorem wsumChoice_map (l : List (Gate I × ℝ × (I → ℝ))) (f : Gate I × ℝ × (I → ℝ) → (I → ℝ)) :
    wsumChoice l (l.map f) = (l.map (fun t => t.2.1 • f t)).sum := by
  induction l with
  | nil => simp [wsumChoice]
  | cons t l ih =>
      simp only [wsumChoice, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih]

theorem admissible_map (l : List (Gate I × ℝ × (I → ℝ))) (f : Gate I × ℝ × (I → ℝ) → (I → ℝ))
    (h : ∀ t ∈ l, f t ∈ A t.1) : Admissible l (l.map f) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons t l ih =>
      exact List.Forall₂.cons (h t (by simp)) (ih fun s hs => h s (by simp [hs]))

theorem Cut.items_pos {g : Gate I} {x : I → ℝ} {D : Der g x} (c : Cut D) :
    ∀ t ∈ c.items, 0 < t.2.1 := fun t ht => (c.items_node t ht).pos

theorem Cut.items_mem {g : Gate I} {x : I → ℝ} {D : Der g x} (c : Cut D) :
    ∀ t ∈ c.items, t.2.2 ∈ A t.1 := fun t ht => (c.items_node t ht).mem

/-! ## `lem:as-profile` -/

section Profile

variable {out : Gate I} {u : I → ℝ} {D : Der out u}

/-- Forme renforcée de (a) : `∑ α_ν M_ν(F) + y(F) ≤ Φ(𝟙_F)` avec le `y` de `lem:as-subst`. -/
theorem as_profile_core (c : Cut D) (F : Finset I) :
    ∃ y : I → ℝ, 0 ≤ y ∧ u = wsum c.items + y ∧
      (c.items.map (fun t => t.2.1 * M t.1 F)).sum + lin F y ≤ out.eval (ind F) := by
  obtain ⟨y, hy, hu, hsub⟩ := simul_subst c
  refine ⟨y, hy, hu, ?_⟩
  choose xF hxF hxFe using fun t : Gate I × ℝ × (I → ℝ) => exists_M t.1 F
  have hadm := admissible_map c.items (fun t => xF t) (fun t _ => hxF t)
  have hmem := hsub _ hadm
  have hle := lin_le_eval hmem F
  rw [wsumChoice_map, map_add, map_list_sum, List.map_map] at hle
  convert hle using 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp [hxFe t]

/-- **`lem:as-profile` (a).**  `∑_{ν ∈ 𝒜} α_ν (M_ν(F) - x_ν(F)) ≤ Φ(𝟙_F) - u(F)`. -/
theorem as_profile_a (c : Cut D) (F : Finset I) :
    (c.items.map (fun t => t.2.1 * (M t.1 F - lin F t.2.2))).sum ≤ out.eval (ind F) - lin F u := by
  obtain ⟨y, hy, hu, h⟩ := as_profile_core c F
  have hlu : lin F u = (c.items.map (fun t => t.2.1 * lin F t.2.2)).sum + lin F y := by
    have := congrArg (lin F) hu; rw [map_add, lin_wsum] at this; exact this
  have : (c.items.map (fun t => t.2.1 * (M t.1 F - lin F t.2.2))).sum =
      (c.items.map (fun t => t.2.1 * M t.1 F)).sum - (c.items.map (fun t => t.2.1 * lin F t.2.2)).sum := by
    rw [← list_sum_map_sub]; congr 1; apply List.map_congr_left; intro t _; ring
  rw [this, hlu]; linarith

/-- `∑ α_ν M_ν(F) ≤ Φ(𝟙_F)` (car `y ≥ 0`). -/
theorem as_profile_sumM (c : Cut D) (F : Finset I) :
    (c.items.map (fun t => t.2.1 * M t.1 F)).sum ≤ out.eval (ind F) := by
  obtain ⟨y, hy, hu, h⟩ := as_profile_core c F
  have : 0 ≤ lin F y := by rw [lin_apply]; exact sum_nonneg fun e _ => hy e
  linarith

/-- **`lem:as-profile` (b), arêtes.**  Sous (i), `∑_{ν ∈ 𝒜} q^ν_e ≤ 1`. -/
theorem as_profile_b_edge (hi : ∀ e : I, out.eval (ind {e}) ≤ 1) (c : Cut D) (e : I) :
    (c.items.map (fun t => t.2.1 * p t.1 e)).sum ≤ 1 := by
  have := as_profile_sumM c {e}
  simp only [← p_eq_M] at this
  exact this.trans (hi e)

/-- **`lem:as-profile` (b), triangles.**  Sous (ii) pour `C`, `∑_{ν ∈ 𝒜} α_ν μ^{g_ν}(C) ≤ 2`. -/
theorem as_profile_b_tri (C : Finset I) (hii : out.eval (ind C) ≤ 2) (c : Cut D) :
    (c.items.map (fun t => t.2.1 * M t.1 C)).sum ≤ 2 :=
  (as_profile_sumM c C).trans hii

/-- **`lem:as-profile` (b), « en particulier ».**  Pour tout nœud `ν` : `z^ν ≤ q^ν ≤ 𝟙`. -/
theorem as_profile_b_node (hi : ∀ e : I, out.eval (ind {e}) ≤ 1) {g : Gate I} {x : I → ℝ} {α : ℝ}
    (h : D.NodeF g x α) (e : I) : α * x e ≤ α * p g e ∧ α * p g e ≤ 1 := by
  refine ⟨mul_le_mul_of_nonneg_left (le_p h.mem e) h.pos.le, ?_⟩
  obtain ⟨c, hc⟩ := h.cut
  have := as_profile_b_edge hi c e
  simpa [hc] using this

/-- **`lem:as-profile` (c).**  Sous (i), `∑_{ν ∈ 𝒜} (q^ν_e - z^ν_e) ≤ ς_e = 1 - u_e`. -/
theorem as_profile_c (hi : ∀ e : I, out.eval (ind {e}) ≤ 1) (c : Cut D) (e : I) :
    (c.items.map (fun t => t.2.1 * p t.1 e - t.2.1 * t.2.2 e)).sum ≤ 1 - u e := by
  have := as_profile_a c {e}
  simp only [← p_eq_M, lin_apply, sum_singleton] at this
  have h2 := hi e
  calc (c.items.map (fun t => t.2.1 * p t.1 e - t.2.1 * t.2.2 e)).sum
      = (c.items.map (fun t => t.2.1 * (p t.1 e - t.2.2 e))).sum := by
        congr 1; apply List.map_congr_left; intro t _; ring
    _ ≤ out.eval (ind {e}) - u e := this
    _ ≤ 1 - u e := by linarith

/-- Le défaut `d^g(a,b,c) = p^g_{ab} + p^g_{bc} - μ^g(C)`, `C = {ab, bc, ca}`. -/
noncomputable def defect (g : Gate I) (eab ebc eca : I) : ℝ :=
  p g eab + p g ebc - M g {eab, ebc, eca}

/-- Les deux quantités `D⁺_ν`, `D⁻_ν` de la preuve de (d), et `|d| ≤ D⁺ + D⁻`, `|d| ≤ max`. -/
theorem defect_bound {g : Gate I} {x : I → ℝ} (hx : x ∈ A g) {eab ebc eca : I}
    (h1 : eab ≠ ebc) (h2 : eab ≠ eca) (h3 : ebc ≠ eca) :
    let Dp := (p g eab - x eab) + (p g ebc - x ebc)
    let Dm := (M g {eab, ebc, eca} - lin {eab, ebc, eca} x) + x eca
    0 ≤ Dp ∧ 0 ≤ Dm ∧ defect g eab ebc eca = Dp - Dm := by
  intro Dp Dm
  have hC : lin {eab, ebc, eca} x = x eab + x ebc + x eca := by
    rw [lin_apply, sum_insert (by simp [h1, h2]), sum_insert (by simp [h3]), sum_singleton]; ring
  refine ⟨add_nonneg (by linarith [le_p hx eab]) (by linarith [le_p hx ebc]),
    add_nonneg (by linarith [le_M hx {eab, ebc, eca}]) (A_nonneg g x hx eca), ?_⟩
  simp only [defect, Dp, Dm, hC]; ring

/-- **`lem:as-profile` (d), somme.**  Sous (i) et (ii) pour `C = {ab, bc, ca}` :
`∑_{ν ∈ 𝒜} α_ν |d^{g_ν}(a,b,c)| ≤ 2 (ς_ab + ς_bc)`. -/
theorem as_profile_d_sum (hi : ∀ e : I, out.eval (ind {e}) ≤ 1) {eab ebc eca : I}
    (h1 : eab ≠ ebc) (h2 : eab ≠ eca) (h3 : ebc ≠ eca)
    (hii : out.eval (ind {eab, ebc, eca}) ≤ 2) (c : Cut D) :
    (c.items.map (fun t => t.2.1 * |defect t.1 eab ebc eca|)).sum ≤
      2 * ((1 - u eab) + (1 - u ebc)) := by
  set C : Finset I := {eab, ebc, eca}
  obtain ⟨y, hy, hu, -⟩ := as_profile_core c C
  -- D⁺ : (c) en ab et bc
  have hcab := as_profile_c hi c eab
  have hcbc := as_profile_c hi c ebc
  -- D⁻ : (a) en C et y ≥ 0 en ca
  have haC := as_profile_a c C
  have huac : (c.items.map (fun t => t.2.1 * t.2.2 eca)).sum ≤ u eca := by
    have h0 : 0 ≤ y eca := hy eca
    have := congrFun hu eca; rw [Pi.add_apply, wsum_apply] at this; linarith
  have huC : lin C u = u eab + u ebc + u eca := by
    rw [lin_apply, sum_insert (by simp [h1, h2]), sum_insert (by simp [h3]), sum_singleton]; ring
  have key : ∀ t ∈ c.items, t.2.1 * |defect t.1 eab ebc eca| ≤
      (t.2.1 * p t.1 eab - t.2.1 * t.2.2 eab) + (t.2.1 * p t.1 ebc - t.2.1 * t.2.2 ebc) +
      t.2.1 * (M t.1 C - lin C t.2.2) + t.2.1 * t.2.2 eca := by
    intro t ht
    obtain ⟨hp, hm, hd⟩ := defect_bound (c.items_mem t ht) h1 h2 h3
    have hα := c.items_pos t ht
    have : |defect t.1 eab ebc eca| ≤ ((p t.1 eab - t.2.2 eab) + (p t.1 ebc - t.2.2 ebc)) +
        ((M t.1 C - lin C t.2.2) + t.2.2 eca) := by
      rw [hd, abs_le]; constructor <;> linarith
    nlinarith
  have hsum := list_sum_le _ _ _ key
  simp only [list_sum_map_add] at hsum
  linarith

/-- **`lem:as-profile` (d), un seul nœud.**  `α_ν |d^{g_ν}(a,b,c)| ≤ ς_ab + ς_bc`. -/
theorem as_profile_d_node (hi : ∀ e : I, out.eval (ind {e}) ≤ 1) {eab ebc eca : I}
    (h1 : eab ≠ ebc) (h2 : eab ≠ eca) (h3 : ebc ≠ eca)
    (hii : out.eval (ind {eab, ebc, eca}) ≤ 2) {g : Gate I} {x : I → ℝ} {α : ℝ}
    (hν : D.NodeF g x α) :
    α * |defect g eab ebc eca| ≤ (1 - u eab) + (1 - u ebc) := by
  set C : Finset I := {eab, ebc, eca}
  obtain ⟨c, hc⟩ := hν.cut
  obtain ⟨y, hy, hu, -⟩ := as_profile_core c C
  have hcab := as_profile_c hi c eab
  have hcbc := as_profile_c hi c ebc
  have haC := as_profile_a c C
  simp only [hc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcab hcbc haC
  have huac : α * x eca ≤ u eca := by
    have h0 : 0 ≤ y eca := hy eca
    have := congrFun hu eca; simp [wsum, hc] at this; linarith
  have huC : lin C u = u eab + u ebc + u eca := by
    rw [lin_apply, sum_insert (by simp [h1, h2]), sum_insert (by simp [h3]), sum_singleton]; ring
  obtain ⟨hp, hm, hd⟩ := defect_bound hν.mem h1 h2 h3
  have hα := hν.pos
  have hP : α * ((p g eab - x eab) + (p g ebc - x ebc)) ≤ (1 - u eab) + (1 - u ebc) := by
    nlinarith
  have hM : α * ((M g C - lin C x) + x eca) ≤ (1 - u eab) + (1 - u ebc) := by
    nlinarith
  rw [hd]
  rcases abs_cases ((p g eab - x eab + (p g ebc - x ebc)) -
      (M g {eab, ebc, eca} - (lin {eab, ebc, eca}) x + x eca)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith

end Profile

/-! ## `lem:as-chain` -/

/-- **`lem:as-chain`, porte `max`.**  L'enfant `ν'` d'un nœud `ν` de porte `max a b` a le même facteur et le
même vecteur : `z^{ν'} = z^ν` et `q^{ν'} ≤ q^ν`. -/
theorem as_chain_max (α : ℝ) (hα : 0 ≤ α) (a b : Gate I) (x : I → ℝ) :
    (α • x = α • x) ∧ (∀ e, α * p a e ≤ α * p (.max a b) e) ∧ (∀ e, α * p b e ≤ α * p (.max a b) e) :=
  ⟨rfl, fun e => mul_le_mul_of_nonneg_left (p_max_left a b e) hα,
    fun e => mul_le_mul_of_nonneg_left (p_max_right a b e) hα⟩

/-- **`lem:as-chain`, porte scalaire `λ·a`.**  L'enfant a le facteur `α λ` et le vecteur `x'` avec
`x = λ x'` : `z` et `q` sont inchangés. -/
theorem as_chain_smul (α c : ℝ) (hc : 0 < c) (a : Gate I) (x' : I → ℝ) :
    ((α * c) • x' = α • (c • x')) ∧ (∀ e, (α * c) * p a e = α * p (.smul c hc a) e) :=
  ⟨by rw [smul_smul], fun e => by rw [p_smul]; ring⟩

/-- **`lem:as-chain`, porte `+`.**  Les enfants ont le facteur `α` : `z^ν = z^{ν'} + z^{ν''}` et
`q^ν = q^{ν'} + q^{ν''}`. -/
theorem as_chain_add (α : ℝ) (a b : Gate I) (x' x'' : I → ℝ) :
    (α • (x' + x'') = α • x' + α • x'') ∧ (∀ e, α * p (.add a b) e = α * p a e + α * p b e) :=
  ⟨smul_add _ _ _, fun e => by rw [p_add]; ring⟩

/-- La **source** `κ(τ)` d'un nœud (vu comme nœud du haut) de facteur `α` : on suit les enfants uniques
à travers les nœuds `max` et scalaires jusqu'au premier nœud `+` ou d'entrée.  Résultat : (porte, facteur,
vecteur) de `κ(τ)`. -/
noncomputable def Der.src : {g : Gate I} → {x : I → ℝ} → Der g x → ℝ → Gate I × ℝ × (I → ℝ)
  | _, _, .var i, α => (.var i, α, Pi.single i 1)
  | _, _, .zero, α => (.zero, α, 0)
  | _, _, Der.add (a := a) (b := b) (x := x) (y := y) _ _, α => (.add a b, α, x + y)
  | _, _, .maxL _ D, α => D.src α
  | _, _, .maxR _ D, α => D.src α
  | _, _, .smul c _ D, α => D.src (α * c)

/-- **`lem:as-chain`, conséquence.**  `z^{κ(τ)} = z^τ` et `q^{κ(τ)} ≤ q^τ`. -/
theorem as_chain_source {g : Gate I} {x : I → ℝ} (D : Der g x) (α : ℝ) (hα : 0 ≤ α) :
    (D.src α).2.1 • (D.src α).2.2 = α • x ∧ 0 ≤ (D.src α).2.1 ∧
      ∀ e, (D.src α).2.1 * p (D.src α).1 e ≤ α * p g e := by
  induction D generalizing α with
  | var i => exact ⟨rfl, hα, fun e => le_rfl⟩
  | zero => exact ⟨rfl, hα, fun e => le_rfl⟩
  | add D E _ _ => exact ⟨rfl, hα, fun e => le_rfl⟩
  | maxL b D ih =>
      obtain ⟨h1, h2, h3⟩ := ih α hα
      exact ⟨h1, h2, fun e => (h3 e).trans (mul_le_mul_of_nonneg_left (p_max_left _ b e) hα)⟩
  | maxR a D ih =>
      obtain ⟨h1, h2, h3⟩ := ih α hα
      exact ⟨h1, h2, fun e => (h3 e).trans (mul_le_mul_of_nonneg_left (p_max_right a _ e) hα)⟩
  | smul c hc D ih =>
      obtain ⟨h1, h2, h3⟩ := ih (α * c) (mul_nonneg hα hc.le)
      refine ⟨by simp only [Der.src]; rw [h1, smul_smul], h2, fun e => ?_⟩
      simp only [Der.src]
      refine (h3 e).trans (le_of_eq ?_)
      rw [p_smul]; ring

/-! ## `lem:as-triangle` -/

/-- **`lem:as-triangle`.**  `C` fini, `v : I → ℝ`, `μ ∈ ℝ`, `d_f = v(C ∖ {f}) - μ`.  Alors pour
`f, f' ∈ C`, `v_f - v_{f'} ≤ 2 max_{f ∈ C} |d_f|` (donc `max_C v - min_C v ≤ 2 max |d_f|`).  L'article
l'énonce pour `|C| = 3` ; la preuve vaut pour tout `C`. -/
theorem as_triangle (C : Finset I) (v : I → ℝ) (μ : ℝ) {f f' : I} (hf : f ∈ C) (hf' : f' ∈ C) :
    v f - v f' ≤ 2 * C.sup' (⟨f, hf⟩ : C.Nonempty) (fun g => |∑ e ∈ C.erase g, v e - μ|) := by
  have key : ∀ g ∈ C, v g = ∑ e ∈ C, v e - μ - (∑ e ∈ C.erase g, v e - μ) := by
    intro g hg; rw [← add_sum_erase C v hg]; ring
  have h1 := le_sup' (fun g => |∑ e ∈ C.erase g, v e - μ|) hf
  have h2 := le_sup' (fun g => |∑ e ∈ C.erase g, v e - μ|) hf'
  rw [key f hf, key f' hf']
  have := abs_le.1 (le_refl |∑ e ∈ C.erase f, v e - μ|)
  have := abs_le.1 (le_refl |∑ e ∈ C.erase f', v e - μ|)
  linarith [neg_abs_le (∑ e ∈ C.erase f, v e - μ), le_abs_self (∑ e ∈ C.erase f', v e - μ)]

/-! ## `lem:as-exact` -/

/-- Substitution en un seul nœud (cas d'une antichaîne à un élément de `lem:as-subst`). -/
theorem subst_node {out : Gate I} {u : I → ℝ} {D : Der out u} {g : Gate I} {x : I → ℝ} {α : ℝ}
    (h : D.NodeF g x α) :
    ∃ y : I → ℝ, 0 ≤ y ∧ u = α • x + y ∧ ∀ x' ∈ A g, α • x' + y ∈ A out := by
  obtain ⟨c, hc⟩ := h.cut
  obtain ⟨y, hy, hu, hs⟩ := simul_subst c
  refine ⟨y, hy, by rw [hu]; simp [wsum, hc], fun x' hx' => ?_⟩
  have := hs [x'] (by rw [hc]; exact List.Forall₂.cons hx' List.Forall₂.nil)
  simpa [wsumChoice, hc] using this

/-- **`lem:as-exact` (a), première moitié.**  Si `ξ ∈ A_{o}`, `ν` est un nœud (porte `g`, vecteur `x`) d'une
dérivation de `ξ`, et l'arête `e` est propre (`ς_e = p_o(e) - ξ_e = 0`), alors `x_e = p^g_e`. -/
theorem as_exact_a {o : Gate I} {ξ : I → ℝ} {D : Der o ξ} {g : Gate I} {x : I → ℝ} {α : ℝ}
    (h : D.NodeF g x α) {e : I} (hclean : p o e = ξ e) : x e = p g e := by
  obtain ⟨y, hy, hu, hs⟩ := subst_node h
  apply le_antisymm (le_p h.mem e)
  obtain ⟨x', hx', hx'e⟩ := exists_p g e
  have h1 := le_p (hs x' hx') e
  have h2 := congrFun hu e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [← hx'e]
  have hα := h.pos
  nlinarith

/-- **`lem:as-exact` (a), seconde moitié.**  `x_e = 0` si `ξ_e = 0`. -/
theorem as_exact_a0 {o : Gate I} {ξ : I → ℝ} {D : Der o ξ} {g : Gate I} {x : I → ℝ} {α : ℝ}
    (h : D.NodeF g x α) {e : I} (h0 : ξ e = 0) : x e = 0 := by
  obtain ⟨y, hy, hu, hs⟩ := subst_node h
  have h2 := congrFun hu e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  have hx : 0 ≤ x e := A_nonneg g x h.mem e
  have hy' : 0 ≤ y e := hy e
  have hα := h.pos
  have : α * x e = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hα.ne'
  · exact h'

/-- **`lem:as-exact` (b).**  Si le triple `a,b,c` est propre (`ς_ab = ς_bc = 0`, `ξ_ac = 0`,
`β(a,b,c) = μ_o(C) - ξ(C) = 0`), alors `d^g(a,b,c) = 0`. -/
theorem as_exact_b {o : Gate I} {ξ : I → ℝ} {D : Der o ξ} {g : Gate I} {x : I → ℝ} {α : ℝ}
    (h : D.NodeF g x α) {eab ebc eca : I} (h1 : eab ≠ ebc) (h2 : eab ≠ eca) (h3 : ebc ≠ eca)
    (cab : p o eab = ξ eab) (cbc : p o ebc = ξ ebc) (cac : ξ eca = 0)
    (cβ : M o {eab, ebc, eca} = lin {eab, ebc, eca} ξ) : defect g eab ebc eca = 0 := by
  set C : Finset I := {eab, ebc, eca}
  obtain ⟨y, hy, hu, hs⟩ := subst_node h
  have hα := h.pos
  have hxC : lin C x = M g C := by
    apply le_antisymm (le_M h.mem C)
    obtain ⟨x', hx', hx'e⟩ := exists_M g C
    have h1 := le_M (hs x' hx') C
    have h2 := congrArg (lin C) hu
    simp only [map_add, map_smul, smul_eq_mul] at h1 h2
    rw [← hx'e]
    nlinarith
  have hC : lin C x = x eab + x ebc + x eca := by
    rw [lin_apply, sum_insert (by simp [h1, h2]), sum_insert (by simp [h3]), sum_singleton]; ring
  simp only [defect]
  rw [← as_exact_a h cab, ← as_exact_a h cbc, ← hxC, hC, as_exact_a0 h cac]; ring

/-! ## `lem:as-P` (les pertes s'additionnent exactement) -/

/-- Liste des pertes `loss_τ = q^τ - q^{κ(τ)}` des nœuds du haut d'une dérivation.  Appel
`lossList D α top` : `D` est le sous-arbre issu d'un nœud du haut `τ` (ou un nœud traversé en descendant
vers sa source), `α` le facteur courant, `top = q^τ`.  Arrivé à la source `κ` (nœud `+` ou feuille) on émet
`top - q^κ` ; à un nœud `+` ses deux enfants sont de nouveaux nœuds du haut. -/
noncomputable def lossList : {g : Gate I} → {x : I → ℝ} → Der g x → ℝ → (I → ℝ) → List (I → ℝ)
  | _, _, .var i, α, top => [top - α • p (.var i)]
  | _, _, .zero, α, top => [top - α • p .zero]
  | _, _, Der.add (a := a) (b := b) D E, α, top =>
      [top - α • p (.add a b)] ++ lossList D α (α • p a) ++ lossList E α (α • p b)
  | _, _, .maxL _ D, α, top => lossList D α top
  | _, _, .maxR _ D, α, top => lossList D α top
  | _, _, .smul c _ D, α, top => lossList D (α * c) top

theorem p_leaf_var (i : I) : p (.var i : Gate I) = Pi.single i 1 := by
  funext e; apply le_antisymm
  · obtain ⟨x, hx, h⟩ := exists_p (.var i : Gate I) e
    rw [← h]; simp only [A, mem_singleton] at hx; rw [hx]
  · exact le_p (by simp [A]) e

theorem p_leaf_zero : p (.zero : Gate I) = 0 := by
  funext e; apply le_antisymm
  · obtain ⟨x, hx, h⟩ := exists_p (.zero : Gate I) e
    rw [← h]; simp only [A, mem_singleton] at hx; rw [hx]
  · exact le_p (by simp [A]) e

theorem lossList_sum {g : Gate I} {x : I → ℝ} (D : Der g x) (α : ℝ) (top : I → ℝ) :
    (lossList D α top).sum = top - α • x := by
  induction D generalizing α top with
  | var i => simp [lossList, p_leaf_var]
  | zero => simp [lossList, p_leaf_zero]
  | @add a b x y D E ihD ihE =>
      simp only [lossList, List.sum_append, List.sum_cons, List.sum_nil, add_zero, ihD, ihE]
      have : p (.add a b) = p a + p b := funext fun e => p_add a b e
      rw [this, smul_add, smul_add]; abel
  | maxL b D ih => simp only [lossList, ih]
  | maxR a D ih => simp only [lossList, ih]
  | smul c hc D ih => simp only [lossList, ih, smul_smul]

/-- **`lem:as-P`.**  `∑_{τ nœud du haut} loss_τ = p^{out} - u`. -/
theorem as_P {out : Gate I} {u : I → ℝ} (D : Der out u) :
    (lossList D 1 (p out)).sum = p out - u := by
  simp [lossList_sum]

/-- Chaque perte est `≥ 0` (par `lem:as-chain`). -/
theorem lossList_nonneg {g : Gate I} {x : I → ℝ} (D : Der g x) (α : ℝ) (hα : 0 ≤ α) (top : I → ℝ)
    (htop : α • p g ≤ top) : ∀ l ∈ lossList D α top, 0 ≤ l := by
  induction D generalizing α top with
  | var i => intro l hl; simp [lossList] at hl; subst hl; exact sub_nonneg.2 htop
  | zero => intro l hl; simp [lossList] at hl; subst hl; exact sub_nonneg.2 htop
  | @add a b x y D E ihD ihE =>
      intro l hl
      simp only [lossList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with (hl | hl) | hl
      · subst hl; exact sub_nonneg.2 htop
      · exact ihD α hα _ le_rfl l hl
      · exact ihE α hα _ le_rfl l hl
  | maxL b D ih =>
      exact ih α hα top (le_trans (fun e => mul_le_mul_of_nonneg_left (p_max_left _ b e) hα) htop)
  | maxR a D ih =>
      exact ih α hα top (le_trans (fun e => mul_le_mul_of_nonneg_left (p_max_right a _ e) hα) htop)
  | smul c hc D ih =>
      refine ih (α * c) (mul_nonneg hα hc.le) top (le_trans (fun e => le_of_eq ?_) htop)
      simp [p_smul]; ring

/-- **`lem:as-P`, « en particulier ».**  Sous (i), pour tout ensemble d'arêtes `T`,
`∑_τ loss_τ(T) ≤ ς(T) = ∑_{e ∈ T} (1 - u_e)`. -/
theorem as_P_test {out : Gate I} {u : I → ℝ} (D : Der out u)
    (hi : ∀ e : I, out.eval (ind {e}) ≤ 1) (T : Finset I) :
    ((lossList D 1 (p out)).map (lin T)).sum ≤ ∑ e ∈ T, (1 - u e) := by
  rw [← map_list_sum, as_P, lin_apply]
  apply sum_le_sum; intro e _
  have : p out e ≤ 1 := by rw [p_eq_M, ← eval_ind]; exact hi e
  simp; linarith

/-! ## `lem:as-paths` -/

/-- `Good γ g β` : le long de tout chemin d'une entrée-variable à `g`, le produit des étiquettes scalaires,
multiplié par `β`, est `≥ γ`.  `Good γ out 1` est l'hypothèse de `thm:as-gap`. -/
def Good (γ : ℝ) : Gate I → ℝ → Prop
  | .var _, β => γ ≤ β
  | .zero, _ => True
  | .max a b, β => Good γ a β ∧ Good γ b β
  | .add a b, β => Good γ a β ∧ Good γ b β
  | .smul c _ a, β => Good γ a (β * c)

theorem good_coord (γ : ℝ) (hγ : 0 < γ) : ∀ (g : Gate I) (β : ℝ), Good γ g β →
    ∀ x ∈ A g, ∀ e, x e ≠ 0 → γ ≤ β * x e
  | .var i, β, h, x, hx, e, he => by
      simp only [A, mem_singleton] at hx; subst hx
      by_cases hei : e = i
      · subst hei; simpa [Good] using h
      · simp [hei] at he
  | .zero, β, h, x, hx, e, he => by simp only [A, mem_singleton] at hx; subst hx; simp at he
  | .max a b, β, h, x, hx, e, he => by
      simp only [A, mem_union] at hx
      rcases hx with hx | hx
      · exact good_coord γ hγ a β h.1 x hx e he
      · exact good_coord γ hγ b β h.2 x hx e he
  | .add a b, β, h, x, hx, e, he => by
      simp only [A, mem_image₂] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have hy0 : 0 ≤ y e := A_nonneg a y hy e
      have hz0 : 0 ≤ z e := A_nonneg b z hz e
      by_cases hye : y e = 0
      · have hz' : z e ≠ 0 := by simpa [hye] using he
        have := good_coord γ hγ b β h.2 z hz e hz'
        have hβ : 0 ≤ β := by
          by_contra hn; push Not at hn; nlinarith [lt_of_le_of_ne hz0 (Ne.symm hz')]
        simp only [Pi.add_apply]; nlinarith
      · have := good_coord γ hγ a β h.1 y hy e hye
        have hβ : 0 ≤ β := by
          by_contra hn; push Not at hn; nlinarith [lt_of_le_of_ne hy0 (Ne.symm hye)]
        simp only [Pi.add_apply]; nlinarith
  | .smul c hc a, β, h, x, hx, e, he => by
      simp only [A, mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hye : y e ≠ 0 := by simp at he; exact he.2
      have := good_coord γ hγ a (β * c) h y hy e hye
      simp only [Pi.smul_apply, smul_eq_mul]; linarith [show β * c * y e = β * (c * y e) by ring]

theorem good_node (γ : ℝ) {out : Gate I} {u : I → ℝ} {D : Der out u} {g : Gate I} {x : I → ℝ} {α : ℝ}
    (h : D.NodeF g x α) : ∀ β, Good γ out β → Good γ g (β * α) := by
  induction h with
  | root D => intro β hβ; simpa using hβ
  | maxL _ ih => intro β hβ; exact ih β hβ.1
  | maxR _ ih => intro β hβ; exact ih β hβ.2
  | addL _ ih => intro β hβ; exact ih β hβ.1
  | addR _ ih => intro β hβ; exact ih β hβ.2
  | @smul c hc a x0 D g' x' α _ ih =>
      intro β hβ
      have := ih (β * c) hβ
      simpa [mul_assoc] using this

/-- **`lem:as-paths`.**  Sous (i), si le long de tout chemin d'une entrée-variable à la sortie le produit
des étiquettes scalaires est `≥ γ > 0`, alors tout nœud `ν` de toute dérivation de tout `u ∈ A_out` a
`q^ν_e ∈ {0} ∪ [γ, 1]`. -/
theorem as_paths (γ : ℝ) (hγ : 0 < γ) {out : Gate I} (hgood : Good γ out 1)
    (hi : ∀ e : I, out.eval (ind {e}) ≤ 1) {u : I → ℝ} {D : Der out u} {g : Gate I} {x : I → ℝ}
    {α : ℝ} (h : D.NodeF g x α) (e : I) :
    α * p g e = 0 ∨ (γ ≤ α * p g e ∧ α * p g e ≤ 1) := by
  have hle := (as_profile_b_node hi h e).2
  by_cases hp : p g e = 0
  · left; simp [hp]
  · right
    refine ⟨?_, hle⟩
    obtain ⟨x', hx', hx'e⟩ := exists_p g e
    have hg := good_node γ h 1 hgood
    rw [one_mul] at hg
    rw [← hx'e]
    exact good_coord γ hγ g α hg x' hx' e (by rw [hx'e]; exact hp)

end TropicalApproximation

#print axioms TropicalApproximation.as_profile_a
#print axioms TropicalApproximation.as_profile_b_node
#print axioms TropicalApproximation.as_profile_c
#print axioms TropicalApproximation.as_profile_d_node
#print axioms TropicalApproximation.as_chain_source
#print axioms TropicalApproximation.as_triangle
#print axioms TropicalApproximation.as_exact_a
#print axioms TropicalApproximation.as_exact_b
#print axioms TropicalApproximation.as_P
#print axioms TropicalApproximation.as_P_test
#print axioms TropicalApproximation.as_paths
