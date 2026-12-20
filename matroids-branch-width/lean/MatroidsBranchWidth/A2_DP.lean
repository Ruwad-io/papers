/-
# Article A, partie A2 — `thm:bw-upper` (programme dynamique sur une décomposition en branches)

Énoncé de l'article : `𝔽` corps à `q` éléments, `𝓜` matroïde sur `E`, `|E| = m ≥ 2`, représentable sur `𝔽`,
de largeur de branche `≤ k`.  Alors `f_𝓜` (poids maximal d'une base) est calculée sur `ℝ^E_{≥0}` par un
circuit tropical sans porte scalaire, sans autre constante que `0`, avec au plus `(m-1) σ_q(k-1)²` portes
d'addition (`σ_q(j)` = nombre de sous-espaces de `𝔽^j`).  La seconde inégalité
`(m-1) σ_q(k-1)² ≤ 64 (m-1) q^{(k-1)²/2}` est `lem:galois` (fichier `A2_Galois`).

Formalisation : `MatroidsBranchWidth.bw_upper`.
* Le matroïde est donné par sa représentation `v : E → W` (`W` de dimension finie sur `K` fini).
* Circuit : `Circ` (fichier `A2_Circ`), programme en ligne droite avec partage, portes `w_e`, `0`, `max`, `+`.
* Décomposition en branches : un arbre binaire **enraciné** `t` dont les feuilles sont étiquetées
  bijectivement par `E` (`t.Valid`, `t.elems = univ`), de largeur `≤ k` : pour tout sous-arbre propre,
  `λ(A_t) = dim ∂A_t + 1 ≤ k` (`WidthLe`, cf. `eq:boundary`).  C'est la forme obtenue dans la preuve de
  l'article en subdivisant une arête d'une décomposition (arbre cubique non enraciné) ; l'équivalence entre
  les deux présentations n'est pas formalisée.
* `σ(j) = Nat.card (Submodule K (Fin j → K))`.
-/
import MatroidsBranchWidth.A2_Glue
import MatroidsBranchWidth.A2_Circ

open Finset Submodule

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace MatroidsBranchWidth

/-- Arbre binaire enraciné, feuilles étiquetées. -/
inductive BTree (E : Type) : Type
  | leaf (e : E)
  | node (l r : BTree E)

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
variable {E : Type} [Fintype E] [DecidableEq E] (v : E → W)

def BTree.elems : BTree E → Finset E
  | .leaf e => {e}
  | .node l r => l.elems ∪ r.elems

def BTree.Valid : BTree E → Prop
  | .leaf _ => True
  | .node l r => Disjoint l.elems r.elems ∧ l.Valid ∧ r.Valid

def BTree.internal : BTree E → ℕ
  | .leaf _ => 0
  | .node l r => l.internal + r.internal + 1

theorem BTree.internal_add_one : ∀ t : BTree E, t.Valid → t.internal + 1 = t.elems.card
  | .leaf e, _ => by simp [BTree.internal, BTree.elems]
  | .node l r, h => by
      simp only [BTree.internal, BTree.elems]
      rw [card_union_of_disjoint h.1, ← l.internal_add_one h.2.1, ← r.internal_add_one h.2.2]
      ring

/-- Largeur `≤ k` : `λ(A_t) = dim ∂A_t + 1 ≤ k` pour tout sous-arbre propre `t`. -/
def WidthLe (k : ℕ) : BTree E → Prop
  | .leaf _ => True
  | .node l r => Module.finrank K (bd (K := K) v ↑l.elems) + 1 ≤ k ∧
      Module.finrank K (bd (K := K) v ↑r.elems) + 1 ≤ k ∧ WidthLe k l ∧ WidthLe k r

/-! ## États et valeurs -/

/-- Parties indépendantes de `A`. -/
noncomputable def indepSets (A : Finset E) : Finset (Finset E) := by
  classical exact A.powerset.filter (fun I => LinearIndepOn K v (I : Set E))

/-- L'état `π_t(I) = ⟨I⟩ ∩ ∂A_t`. -/
def state (A I : Finset E) : Submodule K W := sp (K := K) v ↑I ⊓ bd v ↑A

/-- `𝒰_t`. -/
noncomputable def states (A : Finset E) : Finset (Submodule K W) := by
  classical exact (indepSets (K := K) v A).image (state v A)

/-- Parties indépendantes d'état `U`. -/
noncomputable def SU (A : Finset E) (U : Submodule K W) : Finset (Finset E) := by
  classical exact (indepSets (K := K) v A).filter (fun I => state v A I = U)

/-- `w(I)`. -/
def wt (w : E → ℝ) (I : Finset E) : ℝ := ∑ e ∈ I, w e

/-- `D_t(U)(w) = max {w(I) : I ⊆ A_t indépendant, π_t(I) = U}`. -/
noncomputable def Dval (A : Finset E) (U : Submodule K W) (w : E → ℝ) : ℝ :=
  if h : (SU v A U).Nonempty then (SU v A U).sup' h (wt w) else 0

theorem mem_indepSets {A I : Finset E} :
    I ∈ indepSets (K := K) v A ↔ I ⊆ A ∧ LinearIndepOn K v (I : Set E) := by
  classical
  simp [indepSets]

theorem mem_SU {A I : Finset E} {U : Submodule K W} :
    I ∈ SU v A U ↔ (I ⊆ A ∧ LinearIndepOn K v (I : Set E)) ∧ state v A I = U := by
  classical
  simp only [SU, mem_filter, mem_indepSets]

theorem mem_states {A : Finset E} {U : Submodule K W} :
    U ∈ states (K := K) v A ↔ ∃ I, (I ⊆ A ∧ LinearIndepOn K v (I : Set E)) ∧ state v A I = U := by
  classical
  simp only [states, mem_image, mem_indepSets]

theorem SU_nonempty {A : Finset E} {U : Submodule K W} (h : U ∈ states (K := K) v A) :
    (SU v A U).Nonempty := by
  obtain ⟨I, hI, hU⟩ := (mem_states v).1 h
  exact ⟨I, (mem_SU v).2 ⟨hI, hU⟩⟩

theorem Dval_ge {A I : Finset E} {U : Submodule K W} (hI : I ∈ SU v A U) (w : E → ℝ) :
    wt w I ≤ Dval v A U w := by
  rw [Dval, dif_pos ⟨I, hI⟩]
  exact le_sup' (wt w) hI

theorem Dval_eq {A : Finset E} {U : Submodule K W} (h : U ∈ states (K := K) v A) (w : E → ℝ) :
    ∃ I ∈ SU v A U, Dval v A U w = wt w I := by
  rw [Dval, dif_pos (SU_nonempty v h)]
  obtain ⟨I, hI, he⟩ := exists_mem_eq_sup' (SU_nonempty v h) (wt w)
  exact ⟨I, hI, he⟩

/-! ## Le pas de recollement -/

section Node

variable {l r : Finset E} (hlr : Disjoint l r)
include hlr

/-- Paires d'états compatibles. -/
noncomputable def pairs (l r : Finset E) : Finset (Submodule K W × Submodule K W) := by
  classical exact ((states (K := K) v l) ×ˢ (states v r)).filter (fun p => p.1 ⊓ p.2 = ⊥)

/-- Paires compatibles d'image `U`. -/
noncomputable def pairsU (l r : Finset E) (U : Submodule K W) :
    Finset (Submodule K W × Submodule K W) := by
  classical exact (pairs (K := K) v l r).filter (fun p => (p.1 ⊔ p.2) ⊓ bd v ↑(l ∪ r) = U)

omit hlr in
theorem mem_pairsU {U : Submodule K W} {p : Submodule K W × Submodule K W} :
    p ∈ pairsU v l r U ↔ ((p.1 ∈ states (K := K) v l ∧ p.2 ∈ states v r) ∧ p.1 ⊓ p.2 = ⊥) ∧
      (p.1 ⊔ p.2) ⊓ bd v ↑(l ∪ r) = U := by
  classical
  simp only [pairsU, pairs, mem_filter, mem_product]

omit hlr in
theorem sp_union_fin (I₁ I₂ : Finset E) :
    sp (K := K) v ↑(I₁ ∪ I₂) = sp (K := K) v ↑I₁ ⊔ sp v ↑I₂ := by
  rw [coe_union, sp_union]

/-- Recollement : deux parties compatibles donnent une partie de `l ∪ r`. -/
theorem node_compose {I₁ I₂ : Finset E} {U : Submodule K W}
    (h₁ : I₁ ⊆ l ∧ LinearIndepOn K v (I₁ : Set E)) (h₂ : I₂ ⊆ r ∧ LinearIndepOn K v (I₂ : Set E))
    (hc : state (K := K) v l I₁ ⊓ state v r I₂ = ⊥)
    (hU : (state (K := K) v l I₁ ⊔ state v r I₂) ⊓ bd v ↑(l ∪ r) = U) :
    I₁ ∪ I₂ ∈ SU v (l ∪ r) U := by
  have hdisj : Disjoint (l : Set E) (r : Set E) := by simpa using hlr
  refine (mem_SU v).2 ⟨⟨union_subset_union h₁.1 h₂.1, ?_⟩, ?_⟩
  · rw [coe_union]
    exact (glue_a_indep v hdisj (by simpa using h₁.1) (by simpa using h₂.1) h₁.2 h₂.2).2 hc
  · rw [← hU, state, sp_union_fin, coe_union]
    exact glue_b v hdisj (by simpa using h₁.1) (by simpa using h₂.1)

/-- Décomposition : une partie de `l ∪ r` se coupe en deux parties compatibles. -/
theorem node_decompose {I : Finset E} {U : Submodule K W} (hI : I ∈ SU v (l ∪ r) U) :
    let I₁ := I.filter (· ∈ l)
    let I₂ := I.filter (· ∈ r)
    (I₁ ⊆ l ∧ LinearIndepOn K v (I₁ : Set E)) ∧ (I₂ ⊆ r ∧ LinearIndepOn K v (I₂ : Set E)) ∧
      state (K := K) v l I₁ ⊓ state v r I₂ = ⊥ ∧
      (state (K := K) v l I₁ ⊔ state v r I₂) ⊓ bd v ↑(l ∪ r) = U ∧
      I = I₁ ∪ I₂ ∧ Disjoint I₁ I₂ := by
  intro I₁ I₂
  obtain ⟨⟨hIs, hIi⟩, hU⟩ := (mem_SU v).1 hI
  have hdisj : Disjoint (l : Set E) (r : Set E) := by simpa using hlr
  have hsplit : I = I₁ ∪ I₂ := by
    ext e; simp only [I₁, I₂, mem_union, mem_filter]
    constructor
    · intro he
      rcases mem_union.1 (hIs he) with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have h₁s : I₁ ⊆ l := fun e he => (mem_filter.1 he).2
  have h₂s : I₂ ⊆ r := fun e he => (mem_filter.1 he).2
  have h₁i : LinearIndepOn K v (I₁ : Set E) := hIi.mono (by intro e he; exact (mem_filter.1 he).1)
  have h₂i : LinearIndepOn K v (I₂ : Set E) := hIi.mono (by intro e he; exact (mem_filter.1 he).1)
  have hu : LinearIndepOn K v ((I₁ : Set E) ∪ I₂) := by
    rw [← coe_union, ← hsplit]; exact hIi
  refine ⟨⟨h₁s, h₁i⟩, ⟨h₂s, h₂i⟩, ?_, ?_, hsplit, hlr.mono h₁s h₂s⟩
  · exact (glue_a_indep v hdisj (by simpa using h₁s) (by simpa using h₂s) h₁i h₂i).1 hu
  · rw [← hU]
    conv_rhs => rw [hsplit]
    simp only [state]
    rw [sp_union_fin, coe_union]
    exact (glue_b v hdisj (by simpa using h₁s) (by simpa using h₂s)).symm

/-- **Récurrence du programme dynamique** (preuve de `thm:bw-upper`, « Other nodes ») :
`D_t(U) = max {D_{t₁}(U₁) + D_{t₂}(U₂) : U₁ ∩ U₂ = 0, (U₁ + U₂) ∩ ∂A_t = U}`. -/
theorem node_le {U : Submodule K W} (w : E → ℝ) {p : Submodule K W × Submodule K W}
    (hp : p ∈ pairsU v l r U) : Dval v l p.1 w + Dval v r p.2 w ≤ Dval v (l ∪ r) U w := by
  obtain ⟨⟨⟨h1, h2⟩, hc⟩, hU⟩ := (mem_pairsU v).1 hp
  obtain ⟨I₁, hI₁, e₁⟩ := Dval_eq v h1 w
  obtain ⟨I₂, hI₂, e₂⟩ := Dval_eq v h2 w
  obtain ⟨hI₁a, hs₁⟩ := (mem_SU v).1 hI₁
  obtain ⟨hI₂a, hs₂⟩ := (mem_SU v).1 hI₂
  have hmem := node_compose (U := U) v hlr hI₁a hI₂a (by rw [hs₁, hs₂]; exact hc)
    (by rw [hs₁, hs₂]; exact hU)
  have := Dval_ge v hmem w
  rw [wt, sum_union (hlr.mono hI₁a.1 hI₂a.1)] at this
  rw [e₁, e₂]; exact this

theorem node_exists {U : Submodule K W} (hU : U ∈ states (K := K) v (l ∪ r)) (w : E → ℝ) :
    ∃ p ∈ pairsU v l r U, Dval v (l ∪ r) U w = Dval v l p.1 w + Dval v r p.2 w := by
  obtain ⟨I, hI, he⟩ := Dval_eq v hU w
  obtain ⟨h₁, h₂, hc, hU', hsplit, hd⟩ := node_decompose v hlr hI
  set I₁ := I.filter (· ∈ l)
  set I₂ := I.filter (· ∈ r)
  have hm₁ : state v l I₁ ∈ states (K := K) v l := (mem_states v).2 ⟨I₁, h₁, rfl⟩
  have hm₂ : state v r I₂ ∈ states (K := K) v r := (mem_states v).2 ⟨I₂, h₂, rfl⟩
  have hp : (state v l I₁, state v r I₂) ∈ pairsU v l r U :=
    (mem_pairsU v).2 ⟨⟨⟨hm₁, hm₂⟩, hc⟩, hU'⟩
  refine ⟨_, hp, le_antisymm ?_ (node_le v hlr w hp)⟩
  rw [he, hsplit, wt, sum_union hd]
  exact add_le_add (Dval_ge v ((mem_SU v).2 ⟨h₁, rfl⟩) w) (Dval_ge v ((mem_SU v).2 ⟨h₂, rfl⟩) w)

/-- Somme des valeurs d'une paire. -/
noncomputable def pairFn (l r : Finset E) (p : Submodule K W × Submodule K W) : Fn E :=
  fun w => Dval v l p.1 w + Dval v r p.2 w

theorem node_lmax {U : Submodule K W} (hU : U ∈ states (K := K) v (l ∪ r)) :
    Dval v (l ∪ r) U = lmax ((pairsU v l r U).toList.map (pairFn v l r)) := by
  have hne : (pairsU v l r U).toList.map (pairFn v l r) ≠ [] := by
    obtain ⟨p, hp, -⟩ := node_exists v hlr hU 0
    simp only [ne_eq, List.map_eq_nil_iff, toList_eq_nil]
    exact ne_empty_of_mem hp
  funext w
  obtain ⟨h1, f, hf, he⟩ := lmax_spec _ hne w
  apply le_antisymm
  · obtain ⟨p, hp, hpe⟩ := node_exists v hlr hU w
    rw [hpe]
    exact h1 (pairFn v l r p) (List.mem_map.2 ⟨p, mem_toList.2 hp, rfl⟩)
  · rw [he]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    exact node_le v hlr w (mem_toList.1 hp)

end Node

/-! ## Les feuilles -/

theorem leaf_cases (e : E) {U : Submodule K W} (hU : U ∈ states (K := K) v {e}) :
    Dval v {e} U = (fun _ => 0) ∨ Dval v {e} U = (fun w => w e) ∨
      Dval v {e} U = (fun w => Max.max ((fun _ : E → ℝ => (0 : ℝ)) w) ((fun w : E → ℝ => w e) w)) := by
  have hsub : ∀ I ∈ SU v {e} U, I = ∅ ∨ I = {e} := by
    intro I hI
    exact subset_singleton_iff.1 ((mem_SU v).1 hI).1.1
  have hne := SU_nonempty v hU
  by_cases h0 : ∅ ∈ SU v {e} U <;> by_cases h1 : {e} ∈ SU v {e} U
  · right; right
    have hS : SU v {e} U = {∅, {e}} := by
      ext I; constructor
      · intro hI; rcases hsub I hI with rfl | rfl <;> simp
      · intro hI; simp only [mem_insert, mem_singleton] at hI; rcases hI with rfl | rfl <;> assumption
    funext w; rw [Dval, dif_pos hne]; simp only [hS]
    rw [sup'_insert]
    · simp [wt, max_comm]
    · exact singleton_nonempty _
  · left
    have hS : SU v {e} U = {∅} := by
      ext I; constructor
      · intro hI; rcases hsub I hI with rfl | rfl
        · simp
        · exact absurd hI h1
      · intro hI; rw [mem_singleton] at hI; rw [hI]; exact h0
    funext w; rw [Dval, dif_pos hne]; simp only [hS]; simp [wt]
  · right; left
    have hS : SU v {e} U = {{e}} := by
      ext I; constructor
      · intro hI; rcases hsub I hI with rfl | rfl
        · exact absurd hI h0
        · simp
      · intro hI; rw [mem_singleton] at hI; rw [hI]; exact h1
    funext w; rw [Dval, dif_pos hne]; simp only [hS]; simp [wt]
  · exfalso
    obtain ⟨I, hI⟩ := hne
    rcases hsub I hI with rfl | rfl
    · exact h0 hI
    · exact h1 hI

/-! ## Le programme dynamique -/

/-- Coût du programme : `∑_{nœuds internes} |𝒰_{t₁}| |𝒰_{t₂}|`. -/
noncomputable def cost : BTree E → ℕ
  | .leaf _ => 0
  | .node l r => cost l + cost r + (states (K := K) v l.elems).card * (states (K := K) v r.elems).card

theorem dp : ∀ t : BTree E, t.Valid →
    ∃ s fs, Circ s fs ∧ s ≤ cost (K := K) v t ∧ ∀ U ∈ states (K := K) v t.elems, Dval v t.elems U ∈ fs
  | .leaf e, _ => by
      refine ⟨0, _, Circ.max (Circ.var e (Circ.zero Circ.nil)) (f := fun _ => 0) (g := fun w => w e)
        (by simp) (by simp), le_rfl, ?_⟩
      intro U hU
      rcases leaf_cases v e hU with h | h | h <;> rw [BTree.elems] at * <;> rw [h] <;> simp
  | .node l r, ⟨hd, hl, hr⟩ => by
      classical
      obtain ⟨s₁, fs₁, c₁, hs₁, m₁⟩ := dp l hl
      obtain ⟨s₂, fs₂, c₂, hs₂, m₂⟩ := dp r hr
      have c₁₂ := c₁.append c₂
      set P := (pairs (K := K) v l.elems r.elems).toList.map
        (fun p => (Dval v l.elems p.1, Dval v r.elems p.2))
      have hP : ∀ p ∈ P, p.1 ∈ fs₂ ++ fs₁ ∧ p.2 ∈ fs₂ ++ fs₁ := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have hq' : q ∈ pairs (K := K) v l.elems r.elems := mem_toList.1 hq
        simp only [pairs, mem_filter, mem_product] at hq'
        exact ⟨List.mem_append_right _ (m₁ _ hq'.1.1), List.mem_append_left _ (m₂ _ hq'.1.2)⟩
      obtain ⟨fs₃, c₃, m₃, -⟩ := c₁₂.addPairs P hP
      set Ls := (states (K := K) v (l.elems ∪ r.elems)).toList.map
        (fun U => (pairsU v l.elems r.elems U).toList.map (pairFn v l.elems r.elems))
      have hLs : ∀ L ∈ Ls, L ≠ [] ∧ ∀ f ∈ L, f ∈ fs₃ := by
        intro L hL
        obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hL
        have hU' := mem_toList.1 hU
        refine ⟨?_, ?_⟩
        · obtain ⟨p, hp, -⟩ := node_exists v hd hU' 0
          simp only [ne_eq, List.map_eq_nil_iff, toList_eq_nil]
          exact ne_empty_of_mem hp
        · intro f hf
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
          have hp' := mem_toList.1 hp
          have hpp : p ∈ pairs (K := K) v l.elems r.elems := by
            simp only [pairsU, mem_filter] at hp'; exact hp'.1
          exact m₃ (Dval v l.elems p.1, Dval v r.elems p.2)
            (List.mem_map.2 ⟨p, mem_toList.2 hpp, rfl⟩)
      obtain ⟨fs₄, c₄, m₄, -⟩ := c₃.addLmaxs Ls hLs
      refine ⟨_, fs₄, c₄, ?_, ?_⟩
      · simp only [cost, P, List.length_map, length_toList]
        have : (pairs (K := K) v l.elems r.elems).card ≤
            (states (K := K) v l.elems).card * (states (K := K) v r.elems).card := by
          simp only [pairs]
          exact (card_filter_le _ _).trans (card_product _ _).le
        omega
      · intro U hU
        simp only [BTree.elems] at hU ⊢
        rw [node_lmax v hd hU]
        exact m₄ _ (List.mem_map.2 ⟨U, mem_toList.2 hU, rfl⟩)

/-! ## Nombre d'états -/

/-- `σ(j)` : nombre de sous-espaces de `K^j`. -/
noncomputable def σ (K : Type) [Field K] (j : ℕ) : ℕ := Nat.card (Submodule K (Fin j → K))

/-- Prolongement par zéro `K^d → K^j`, `d ≤ j`. -/
def extZero {d j : ℕ} (h : d ≤ j) : (Fin d → K) →ₗ[K] (Fin j → K) where
  toFun x i := if hi : i.val < d then x ⟨i.val, hi⟩ else 0
  map_add' x y := by funext i; by_cases hi : i.val < d <;> simp [hi]
  map_smul' c x := by funext i; by_cases hi : i.val < d <;> simp [hi]

theorem extZero_injective {d j : ℕ} (h : d ≤ j) : Function.Injective (extZero (K := K) h) := by
  intro x y hxy
  funext i
  have := congrFun hxy ⟨i.val, by omega⟩
  simpa [extZero, i.isLt] using this

theorem card_states_le [Fintype K] [FiniteDimensional K W] (A : Finset E) (j : ℕ)
    (hA : Module.finrank K (bd (K := K) v ↑A) ≤ j) : (states (K := K) v A).card ≤ σ K j := by
  classical
  set P := bd (K := K) v ↑A
  set d := Module.finrank K P
  have hstate : ∀ U ∈ states (K := K) v A, U ≤ P := by
    intro U hU
    obtain ⟨I, -, rfl⟩ := (mem_states v).1 hU
    exact inf_le_right
  let e : P ≃ₗ[K] (Fin d → K) := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let φ : P →ₗ[K] (Fin j → K) := (extZero (K := K) hA).comp e.toLinearMap
  have hφ : Function.Injective φ := (extZero_injective hA).comp e.injective
  let F : states (K := K) v A → Submodule K (Fin j → K) := fun U => (U.1.comap P.subtype).map φ
  have hF : Function.Injective F := by
    intro U V hUV
    have h1 := map_injective_of_injective hφ hUV
    apply Subtype.ext
    have hU := hstate U.1 U.2
    have hV := hstate V.1 V.2
    have h2 := congrArg (Submodule.map P.subtype) h1
    simp only [map_comap_subtype, inf_eq_right.2 hU, inf_eq_right.2 hV] at h2
    exact h2
  have := Nat.card_le_card_of_injective F hF
  simpa [σ, Nat.card_eq_fintype_card] using this

/-- Borne sur le coût : `(nombre de nœuds internes) · σ(k-1)²`. -/
theorem cost_le [Fintype K] [FiniteDimensional K W] (k : ℕ) :
    ∀ t : BTree E, WidthLe (K := K) v k t → cost (K := K) v t ≤ t.internal * σ K (k - 1) ^ 2
  | .leaf _, _ => by simp [cost, BTree.internal]
  | .node l r, ⟨h1, h2, hl, hr⟩ => by
      have c1 := card_states_le (K := K) v l.elems (k - 1) (by omega)
      have c2 := card_states_le (K := K) v r.elems (k - 1) (by omega)
      have i1 := cost_le k l hl
      have i2 := cost_le k r hr
      have hp : (states (K := K) v l.elems).card * (states (K := K) v r.elems).card ≤ σ K (k - 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul c1 c2
      simp only [cost, BTree.internal, Nat.add_mul, one_mul]
      omega

/-- Les bases : parties indépendantes engendrant `⟨E⟩`. -/
noncomputable def bases : Finset (Finset E) := by
  classical exact univ.filter (fun B : Finset E => LinearIndepOn K v (B : Set E) ∧
    sp (K := K) v ↑B = sp v Set.univ)

/-- Toute partie indépendante est contenue dans une base. -/
theorem exists_basis_superset {I : Finset E} (hI : LinearIndepOn K v (I : Set E)) :
    ∃ B ∈ bases (K := K) v, I ⊆ B := by
  classical
  obtain ⟨b, -, hIb, hspan, hb⟩ := exists_linearIndepOn_extension hI (Set.subset_univ _)
  refine ⟨b.toFinset, ?_, fun e he => by simpa using hIb he⟩
  simp only [bases, mem_filter, mem_univ, true_and, Set.coe_toFinset]
  refine ⟨hb, le_antisymm (sp_mono v (Set.subset_univ _)) ?_⟩
  exact span_le.2 hspan

theorem bases_nonempty : (bases (K := K) v).Nonempty := by
  obtain ⟨B, hB, -⟩ := exists_basis_superset (K := K) v (I := ∅) (by simp [LinearIndepOn])
  exact ⟨B, hB⟩

/-- `f_𝓜(w) = max {w(B) : B base}`. -/
noncomputable def fM (w : E → ℝ) : ℝ := (bases (K := K) v).sup' (bases_nonempty v) (wt w)

theorem bd_univ : bd (K := K) v (↑(univ : Finset E)) = ⊥ := by
  simp [bd, sp]

/-- À la racine (`A = E`, `∂E = 0`), `D(0) = f_𝓜` sur `ℝ^E_{≥0}`. -/
theorem Dval_root (w : E → ℝ) (hw : 0 ≤ w) :
    (⊥ : Submodule K W) ∈ states (K := K) v univ ∧ Dval v univ (⊥ : Submodule K W) w = fM (K := K) v w := by
  have hst : ∀ I, state (K := K) v univ I = ⊥ := fun I => by
    rw [state, bd_univ]; simp
  have hmem : (⊥ : Submodule K W) ∈ states (K := K) v univ :=
    (mem_states v).2 ⟨∅, ⟨empty_subset _, by simp [LinearIndepOn]⟩, hst ∅⟩
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · obtain ⟨I, hI, he⟩ := Dval_eq v hmem w
    obtain ⟨⟨-, hIi⟩, -⟩ := (mem_SU v).1 hI
    obtain ⟨B, hB, hIB⟩ := exists_basis_superset v hIi
    rw [he]
    refine le_trans ?_ (le_sup' (wt w) hB)
    exact sum_le_sum_of_subset_of_nonneg hIB (fun e _ _ => hw e)
  · apply sup'_le
    intro B hB
    classical
    simp only [bases, mem_filter, mem_univ, true_and] at hB
    exact Dval_ge v ((mem_SU v).2 ⟨⟨subset_univ _, hB.1⟩, hst B⟩) w

/-- **`thm:bw-upper`.**  Si `t` est une décomposition en branches enracinée de largeur `≤ k` du matroïde
représenté par `v` (sur un corps fini `K`), alors un circuit tropical avec partage, sans porte scalaire et
sans autre constante que `0`, ayant au plus `(m-1) σ(k-1)²` portes `+` (`m = |E|`), calcule `f_𝓜` sur
`ℝ^E_{≥0}`. -/
theorem bw_upper [Fintype K] [FiniteDimensional K W] (t : BTree E) (hv : t.Valid)
    (hc : t.elems = univ) (k : ℕ) (hw : WidthLe (K := K) v k t) :
    ∃ s, s ≤ (Fintype.card E - 1) * σ K (k - 1) ^ 2 ∧ ∃ fs, Circ s fs ∧
      ∃ f ∈ fs, ∀ w : E → ℝ, 0 ≤ w → f w = fM (K := K) v w := by
  obtain ⟨s, fs, hcirc, hs, hm⟩ := dp (K := K) v t hv
  have hcost := cost_le v k t hw
  have hint := t.internal_add_one hv
  rw [hc, card_univ] at hint
  refine ⟨s, ?_, fs, hcirc, Dval v univ ⊥, ?_, fun w hw0 => (Dval_root v w hw0).2⟩
  · have : t.internal = Fintype.card E - 1 := by omega
    rw [← this]; exact hs.trans hcost
  · have := hm ⊥ (by rw [hc]; exact (Dval_root v 0 le_rfl).1)
    rwa [hc] at this

end MatroidsBranchWidth

#print axioms MatroidsBranchWidth.bw_upper
