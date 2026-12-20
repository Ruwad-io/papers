/-
# Article A, partie A3 (`sec:approx-scalar`) — fondations

Modèle (identique en esprit à `TropicalApproximation/A.lean`, réécrit ici pour que la partie A3 soit autonome) :
* un circuit tropical scalaire est un **arbre** (`Gate`) : variables `w_i`, constante `0`, `max` binaire,
  `+`, multiplication par un scalaire `c > 0` ;
* `A g` est l'ensemble des vecteurs de coefficients (`lem:sets`), `Der g x` une dérivation de `x ∈ A g`
  (`def:derivation`).

Écart avec l'article (à lire) : l'article travaille avec des circuits avec partage (DAG) et des portes
`max` d'arité quelconque.  Les ensembles `A_g`, les dérivations, leurs nœuds, facteurs et antichaînes ne
dépendent que du déroulement en arbre, et un `max` d'arité `k` est un peigne de `k-1` `max` binaires ;
les énoncés de ce fichier ne parlent pas de taille.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TropicalApproximation

variable {I : Type}

/-- Circuit tropical scalaire écrit comme un arbre. -/
inductive Gate (I : Type) : Type
  | var (i : I)
  | zero
  | max (a b : Gate I)
  | add (a b : Gate I)
  | smul (c : ℝ) (hc : 0 < c) (a : Gate I)

/-- Valeur d'une porte au poids `w`. -/
noncomputable def Gate.eval (w : I → ℝ) : Gate I → ℝ
  | .var i => w i
  | .zero => 0
  | .max a b => Max.max (a.eval w) (b.eval w)
  | .add a b => a.eval w + b.eval w
  | .smul c _ a => c * a.eval w

/-- Nombre de portes d'addition (dans l'arbre). -/
def Gate.adds : Gate I → ℕ
  | .var _ => 0
  | .zero => 0
  | .max a b => a.adds + b.adds
  | .add a b => a.adds + b.adds + 1
  | .smul _ _ a => a.adds

variable [Fintype I] [DecidableEq I]

/-- Ensemble des vecteurs de coefficients `A_g`. -/
noncomputable def A : Gate I → Finset (I → ℝ)
  | .var i => {Pi.single i 1}
  | .zero => {0}
  | .max a b => A a ∪ A b
  | .add a b => Finset.image₂ (· + ·) (A a) (A b)
  | .smul c _ a => (A a).image (c • ·)

theorem A_nonempty : ∀ g : Gate I, (A g).Nonempty
  | .var i => by simp [A]
  | .zero => by simp [A]
  | .max a b => by simp only [A]; exact (A_nonempty a).mono subset_union_left
  | .add a b => by simp only [A]; exact (A_nonempty a).image₂ (A_nonempty b)
  | .smul c _ a => by simp only [A]; exact (A_nonempty a).image _

theorem A_nonneg : ∀ (g : Gate I), ∀ x ∈ A g, 0 ≤ x
  | .var i, x, hx => by
      simp only [A, mem_singleton] at hx; subst hx
      intro j; by_cases h : j = i
      · subst h; simp
      · simp [h]
  | .zero, x, hx => by simp only [A, mem_singleton] at hx; subst hx; exact le_rfl
  | .max a b, x, hx => by
      simp only [A, mem_union] at hx
      rcases hx with hx | hx
      · exact A_nonneg a x hx
      · exact A_nonneg b x hx
  | .add a b, x, hx => by
      simp only [A, mem_image₂] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      exact add_nonneg (A_nonneg a y hy) (A_nonneg b z hz)
  | .smul c hc a, x, hx => by
      simp only [A, mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact smul_nonneg hc.le (A_nonneg a y hy)

/-- Le couplage `⟨x, w⟩`. -/
def dot (x w : I → ℝ) : ℝ := ∑ i, x i * w i

theorem dot_add (x y w : I → ℝ) : dot (x + y) w = dot x w + dot y w := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_smul (c : ℝ) (x w : I → ℝ) : dot (c • x) w = c * dot x w := by
  simp [dot, mul_sum, mul_assoc]

/-- `lem:sets` : `f_g(w)` est le plus grand `⟨x,w⟩`, `x ∈ A_g`. -/
theorem isGreatest_eval (w : I → ℝ) :
    ∀ g : Gate I, (∀ x ∈ A g, dot x w ≤ g.eval w) ∧ ∃ x ∈ A g, dot x w = g.eval w
  | .var i => by
      refine ⟨?_, Pi.single i 1, by simp [A], ?_⟩
      · intro x hx; simp only [A, mem_singleton] at hx; subst hx
        simp [dot, Gate.eval, Pi.single_apply]
      · simp [dot, Gate.eval, Pi.single_apply]
  | .zero => by
      refine ⟨?_, 0, by simp [A], by simp [dot, Gate.eval]⟩
      intro x hx; simp only [A, mem_singleton] at hx; subst hx; simp [dot, Gate.eval]
  | .max a b => by
      obtain ⟨ha, xa, hxa, exa⟩ := isGreatest_eval w a
      obtain ⟨hb, xb, hxb, exb⟩ := isGreatest_eval w b
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [A, mem_union] at hx
        simp only [Gate.eval]
        rcases hx with hx | hx
        · exact le_max_of_le_left (ha x hx)
        · exact le_max_of_le_right (hb x hx)
      · simp only [Gate.eval]
        rcases le_total (a.eval w) (b.eval w) with h | h
        · exact ⟨xb, by simp [A, hxb], by rw [max_eq_right h, exb]⟩
        · exact ⟨xa, by simp [A, hxa], by rw [max_eq_left h, exa]⟩
  | .add a b => by
      obtain ⟨ha, xa, hxa, exa⟩ := isGreatest_eval w a
      obtain ⟨hb, xb, hxb, exb⟩ := isGreatest_eval w b
      refine ⟨?_, xa + xb, mem_image₂_of_mem hxa hxb, by simp [Gate.eval, dot_add, exa, exb]⟩
      intro x hx
      simp only [A, mem_image₂] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      rw [dot_add, Gate.eval]
      exact add_le_add (ha y hy) (hb z hz)
  | .smul c hc a => by
      obtain ⟨ha, xa, hxa, exa⟩ := isGreatest_eval w a
      refine ⟨?_, c • xa, mem_image_of_mem _ hxa, by simp [Gate.eval, dot_smul, exa]⟩
      intro x hx
      simp only [A, mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [dot_smul, Gate.eval]
      exact mul_le_mul_of_nonneg_left (ha y hy) hc.le

/-! ## Indicatrices, profils -/

/-- Indicatrice `𝟙_F`. -/
def ind (F : Finset I) : I → ℝ := fun i => if i ∈ F then 1 else 0

/-- `x(F) = ∑_{e ∈ F} x_e`, comme forme linéaire. -/
def lin (F : Finset I) : (I → ℝ) →ₗ[ℝ] ℝ := ∑ e ∈ F, LinearMap.proj e

theorem lin_apply (F : Finset I) (x : I → ℝ) : lin F x = ∑ e ∈ F, x e := by
  simp [lin, LinearMap.sum_apply]

theorem dot_ind (x : I → ℝ) (F : Finset I) : dot x (ind F) = lin F x := by
  simp [dot, ind, mul_ite, sum_ite_mem, lin_apply]

/-- `M_g(F) = max_{x ∈ A_g} x(F)` ; pour `F = C` un triangle c'est `μ^g(C)`. -/
noncomputable def M (g : Gate I) (F : Finset I) : ℝ := (A g).sup' (A_nonempty g) (fun x => lin F x)

/-- Profil `p^g_e = max_{x ∈ A_g} x_e`. -/
noncomputable def p (g : Gate I) (e : I) : ℝ := (A g).sup' (A_nonempty g) (fun x => x e)

theorem p_eq_M (g : Gate I) (e : I) : p g e = M g {e} := by
  simp [p, M, lin_apply]

theorem le_M {g : Gate I} {x : I → ℝ} (hx : x ∈ A g) (F : Finset I) : lin F x ≤ M g F :=
  le_sup' (fun x => lin F x) hx

theorem le_p {g : Gate I} {x : I → ℝ} (hx : x ∈ A g) (e : I) : x e ≤ p g e :=
  le_sup' (fun x : I → ℝ => x e) hx

theorem exists_M (g : Gate I) (F : Finset I) : ∃ x ∈ A g, lin F x = M g F := by
  obtain ⟨x, hx, h⟩ := exists_mem_eq_sup' (A_nonempty g) (fun x => lin F x)
  exact ⟨x, hx, h.symm⟩

theorem exists_p (g : Gate I) (e : I) : ∃ x ∈ A g, x e = p g e := by
  obtain ⟨x, hx, h⟩ := exists_mem_eq_sup' (A_nonempty g) (fun x : I → ℝ => x e)
  exact ⟨x, hx, h.symm⟩

/-- `lem:sets` aux indicatrices : `Φ(𝟙_F) = max_{x ∈ A_out} x(F)`. -/
theorem eval_ind (g : Gate I) (F : Finset I) : g.eval (ind F) = M g F := by
  obtain ⟨h1, x, hx, hxe⟩ := isGreatest_eval (ind F) g
  apply le_antisymm
  · rw [← hxe, dot_ind]; exact le_M hx F
  · apply sup'_le; intro y hy; rw [← dot_ind]; exact h1 y hy

theorem lin_le_eval {g : Gate I} {x : I → ℝ} (hx : x ∈ A g) (F : Finset I) :
    lin F x ≤ g.eval (ind F) := by rw [eval_ind]; exact le_M hx F

theorem p_nonneg (g : Gate I) (e : I) : 0 ≤ p g e := by
  obtain ⟨x, hx, h⟩ := exists_p g e; rw [← h]; exact A_nonneg g x hx e

/-- Profils et opérations (utilisé dans `lem:as-chain`). -/
theorem p_max_left (a b : Gate I) (e : I) : p a e ≤ p (.max a b) e := by
  obtain ⟨x, hx, h⟩ := exists_p a e
  rw [← h]; exact le_p (by simp [A, hx]) e

theorem p_max_right (a b : Gate I) (e : I) : p b e ≤ p (.max a b) e := by
  obtain ⟨x, hx, h⟩ := exists_p b e
  rw [← h]; exact le_p (by simp [A, hx]) e

theorem p_add (a b : Gate I) (e : I) : p (.add a b) e = p a e + p b e := by
  apply le_antisymm
  · obtain ⟨x, hx, h⟩ := exists_p (.add a b) e
    rw [← h]
    simp only [A, mem_image₂] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact add_le_add (le_p hy e) (le_p hz e)
  · obtain ⟨y, hy, h1⟩ := exists_p a e
    obtain ⟨z, hz, h2⟩ := exists_p b e
    rw [← h1, ← h2]
    have : y + z ∈ A (.add a b) := mem_image₂_of_mem hy hz
    simpa using le_p this e

theorem p_smul (c : ℝ) (hc : 0 < c) (a : Gate I) (e : I) : p (.smul c hc a) e = c * p a e := by
  apply le_antisymm
  · obtain ⟨x, hx, h⟩ := exists_p (.smul c hc a) e
    rw [← h]
    simp only [A, mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using mul_le_mul_of_nonneg_left (le_p hy e) hc.le
  · obtain ⟨y, hy, h1⟩ := exists_p a e
    rw [← h1]
    have : c • y ∈ A (.smul c hc a) := mem_image_of_mem _ hy
    simpa using le_p this e

/-! ## Dérivations, nœuds, facteurs -/

/-- Une dérivation de `x ∈ A_g` (`def:derivation`). -/
inductive Der : Gate I → (I → ℝ) → Type
  | var (i : I) : Der (.var i) (Pi.single i 1)
  | zero : Der .zero 0
  | maxL {a : Gate I} (b : Gate I) {x : I → ℝ} : Der a x → Der (.max a b) x
  | maxR (a : Gate I) {b : Gate I} {x : I → ℝ} : Der b x → Der (.max a b) x
  | add {a b : Gate I} {x y : I → ℝ} : Der a x → Der b y → Der (.add a b) (x + y)
  | smul (c : ℝ) (hc : 0 < c) {a : Gate I} {x : I → ℝ} : Der a x → Der (.smul c hc a) (c • x)

theorem Der.mem {g : Gate I} {x : I → ℝ} (D : Der g x) : x ∈ A g := by
  induction D with
  | var i => simp [A]
  | zero => simp [A]
  | maxL b D ih => simp [A, ih]
  | maxR a D ih => simp [A, ih]
  | add D E ihD ihE => exact mem_image₂_of_mem ihD ihE
  | smul c hc D ih => exact mem_image_of_mem _ ih

theorem mem_A_iff_der : ∀ (g : Gate I) (x : I → ℝ), x ∈ A g ↔ Nonempty (Der g x)
  | .var i, x => by
      constructor
      · intro hx; simp only [A, mem_singleton] at hx; subst hx; exact ⟨Der.var i⟩
      · rintro ⟨D⟩; exact D.mem
  | .zero, x => by
      constructor
      · intro hx; simp only [A, mem_singleton] at hx; subst hx; exact ⟨Der.zero⟩
      · rintro ⟨D⟩; exact D.mem
  | .max a b, x => by
      constructor
      · intro hx; simp only [A, mem_union] at hx
        rcases hx with hx | hx
        · obtain ⟨D⟩ := (mem_A_iff_der a x).1 hx; exact ⟨Der.maxL b D⟩
        · obtain ⟨D⟩ := (mem_A_iff_der b x).1 hx; exact ⟨Der.maxR a D⟩
      · rintro ⟨D⟩; exact D.mem
  | .add a b, x => by
      constructor
      · intro hx; simp only [A, mem_image₂] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        obtain ⟨D⟩ := (mem_A_iff_der a y).1 hy
        obtain ⟨E⟩ := (mem_A_iff_der b z).1 hz
        exact ⟨Der.add D E⟩
      · rintro ⟨D⟩; exact D.mem
  | .smul c hc a, x => by
      constructor
      · intro hx; simp only [A, mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨D⟩ := (mem_A_iff_der a y).1 hy
        exact ⟨Der.smul c hc D⟩
      · rintro ⟨D⟩; exact D.mem

/-- `D.NodeF g' x' α` : un nœud de la dérivation `D`, de porte `g'`, de vecteur `x'`, et de **facteur**
`α` = produit des étiquettes des portes scalaires de ses ancêtres stricts (`sec:as-setting`). -/
inductive Der.NodeF : {g : Gate I} → {x : I → ℝ} → Der g x → Gate I → (I → ℝ) → ℝ → Prop
  | root {g : Gate I} {x : I → ℝ} (D : Der g x) : Der.NodeF D g x 1
  | maxL {a b : Gate I} {x : I → ℝ} {D : Der a x} {g' x' α} :
      Der.NodeF D g' x' α → Der.NodeF (Der.maxL b D) g' x' α
  | maxR {a b : Gate I} {x : I → ℝ} {D : Der b x} {g' x' α} :
      Der.NodeF D g' x' α → Der.NodeF (Der.maxR a D) g' x' α
  | addL {a b : Gate I} {x y : I → ℝ} {D : Der a x} {E : Der b y} {g' x' α} :
      Der.NodeF D g' x' α → Der.NodeF (Der.add D E) g' x' α
  | addR {a b : Gate I} {x y : I → ℝ} {D : Der a x} {E : Der b y} {g' x' α} :
      Der.NodeF E g' x' α → Der.NodeF (Der.add D E) g' x' α
  | smul {c : ℝ} {hc : 0 < c} {a : Gate I} {x : I → ℝ} {D : Der a x} {g' x' α} :
      Der.NodeF D g' x' α → Der.NodeF (Der.smul c hc D) g' x' (c * α)

theorem Der.NodeF.pos {g : Gate I} {x : I → ℝ} {D : Der g x} {g' x' α}
    (h : D.NodeF g' x' α) : 0 < α := by
  induction h with
  | root => exact one_pos
  | maxL _ ih => exact ih
  | maxR _ ih => exact ih
  | addL _ ih => exact ih
  | addR _ ih => exact ih
  | @smul c hc _ _ _ _ _ _ _ ih => exact mul_pos hc ih

theorem Der.NodeF.mem {g : Gate I} {x : I → ℝ} {D : Der g x} {g' x' α}
    (h : D.NodeF g' x' α) : x' ∈ A g' := by
  induction h with
  | root D => exact D.mem
  | maxL _ ih => exact ih
  | maxR _ ih => exact ih
  | addL _ ih => exact ih
  | addR _ ih => exact ih
  | smul _ ih => exact ih

/-! ## Antichaînes : coupes d'une dérivation

Une antichaîne d'un arbre de dérivation (ensemble de nœuds dont aucun n'est ancêtre strict d'un autre) est
codée par une **coupe** `Cut D` : en chaque nœud, ou bien on sélectionne le nœud (`here`), ou bien on ne
sélectionne rien dans le sous-arbre (`none`), ou bien on descend dans les enfants.  Toute antichaîne est
obtenue ainsi (descendre exactement le long des ancêtres de ses éléments), et les nœuds sélectionnés par une
coupe forment une antichaîne.  `Cut.items` liste les nœuds sélectionnés sous la forme
`(porte g_ν, facteur α_ν, vecteur x_ν)`. -/
inductive Cut : {g : Gate I} → {x : I → ℝ} → Der g x → Type
  | here {g : Gate I} {x : I → ℝ} (D : Der g x) : Cut D
  | none {g : Gate I} {x : I → ℝ} (D : Der g x) : Cut D
  | maxL {a b : Gate I} {x : I → ℝ} {D : Der a x} : Cut D → Cut (Der.maxL b D)
  | maxR {a b : Gate I} {x : I → ℝ} {D : Der b x} : Cut D → Cut (Der.maxR a D)
  | add {a b : Gate I} {x y : I → ℝ} {D : Der a x} {E : Der b y} : Cut D → Cut E → Cut (Der.add D E)
  | smul {c : ℝ} {hc : 0 < c} {a : Gate I} {x : I → ℝ} {D : Der a x} : Cut D → Cut (Der.smul c hc D)

/-- Les nœuds sélectionnés : `(g_ν, α_ν, x_ν)`. -/
def Cut.items : {g : Gate I} → {x : I → ℝ} → {D : Der g x} → Cut D → List (Gate I × ℝ × (I → ℝ))
  | g, x, _, .here _ => [(g, 1, x)]
  | _, _, _, .none _ => []
  | _, _, _, .maxL c => c.items
  | _, _, _, .maxR c => c.items
  | _, _, _, .add c d => c.items ++ d.items
  | _, _, _, Cut.smul (c := c) k => k.items.map (fun t => (t.1, c * t.2.1, t.2.2))

/-- Les éléments sélectionnés sont des nœuds (avec leur facteur). -/
theorem Cut.items_node {g : Gate I} {x : I → ℝ} {D : Der g x} (c : Cut D) :
    ∀ t ∈ c.items, D.NodeF t.1 t.2.2 t.2.1 := by
  induction c with
  | here D => intro t ht; simp [Cut.items] at ht; subst ht; exact Der.NodeF.root D
  | none D => intro t ht; simp [Cut.items] at ht
  | maxL c ih => intro t ht; exact Der.NodeF.maxL (ih t ht)
  | maxR c ih => intro t ht; exact Der.NodeF.maxR (ih t ht)
  | add c d ihc ihd =>
      intro t ht
      simp only [Cut.items, List.mem_append] at ht
      rcases ht with ht | ht
      · exact Der.NodeF.addL (ihc t ht)
      · exact Der.NodeF.addR (ihd t ht)
  | smul k ih =>
      intro t ht
      simp only [Cut.items, List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact Der.NodeF.smul (ih s hs)

/-- Toute famille d'un seul nœud est une antichaîne : coupe sélectionnant exactement un nœud donné. -/
theorem Der.NodeF.cut {g : Gate I} {x : I → ℝ} {D : Der g x} {g' x' α}
    (h : D.NodeF g' x' α) : ∃ c : Cut D, c.items = [(g', α, x')] := by
  induction h with
  | root D => exact ⟨Cut.here D, rfl⟩
  | maxL _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨Cut.maxL c, hc⟩
  | maxR _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨Cut.maxR c, hc⟩
  | @addL a b x y D E g' x' α _ ih =>
      obtain ⟨c, hc⟩ := ih; exact ⟨Cut.add c (Cut.none E), by simp [Cut.items, hc]⟩
  | @addR a b x y D E g' x' α _ ih =>
      obtain ⟨c, hc⟩ := ih; exact ⟨Cut.add (Cut.none D) c, by simp [Cut.items, hc]⟩
  | smul _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨Cut.smul c, by simp [Cut.items, hc]⟩

/-- Somme `∑_ν α_ν x_ν` sur une liste de nœuds. -/
def wsum (l : List (Gate I × ℝ × (I → ℝ))) : I → ℝ := (l.map (fun t => t.2.1 • t.2.2)).sum

/-- Somme `∑_ν α_ν x'_ν` pour un choix `x'_ν` (liste parallèle). -/
def wsumChoice (l : List (Gate I × ℝ × (I → ℝ))) (xs : List (I → ℝ)) : I → ℝ :=
  (List.zipWith (fun t x' => t.2.1 • x') l xs).sum

/-- Un choix admissible : `x'_ν ∈ A_{g_ν}` pour chaque nœud. -/
def Admissible (l : List (Gate I × ℝ × (I → ℝ))) (xs : List (I → ℝ)) : Prop :=
  List.Forall₂ (fun t x' => x' ∈ A t.1) l xs

theorem wsumChoice_append {l₁ l₂ : List (Gate I × ℝ × (I → ℝ))} {xs₁ xs₂ : List (I → ℝ)}
    (h : l₁.length = xs₁.length) :
    wsumChoice (l₁ ++ l₂) (xs₁ ++ xs₂) = wsumChoice l₁ xs₁ + wsumChoice l₂ xs₂ := by
  simp [wsumChoice, List.zipWith_append h]

theorem wsumChoice_map_smul (c : ℝ) (l : List (Gate I × ℝ × (I → ℝ))) (xs : List (I → ℝ)) :
    wsumChoice (l.map (fun t => (t.1, c * t.2.1, t.2.2))) xs = c • wsumChoice l xs := by
  induction l generalizing xs with
  | nil => simp [wsumChoice]
  | cons t l ih =>
      cases xs with
      | nil => simp [wsumChoice]
      | cons x xs =>
          have := ih xs
          simp only [wsumChoice, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
          rw [this, smul_add, smul_smul]

theorem wsum_map_smul (c : ℝ) (l : List (Gate I × ℝ × (I → ℝ))) :
    wsum (l.map (fun t => (t.1, c * t.2.1, t.2.2))) = c • wsum l := by
  induction l with
  | nil => simp [wsum]
  | cons t l ih =>
      simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, smul_add, smul_smul]

/-- **`lem:as-subst` (Substitution simultanée).**  Soit `D` une dérivation de `u ∈ A_g` et `c` une
antichaîne de `D`.  Il existe `y ≥ 0` avec `u = ∑_{ν} α_ν x_ν + y` et `∑_ν α_ν x'_ν + y ∈ A_g` pour
tout choix `x'_ν ∈ A_{g_ν}`. -/
theorem simul_subst {g : Gate I} {u : I → ℝ} {D : Der g u} (c : Cut D) :
    ∃ y : I → ℝ, 0 ≤ y ∧ u = wsum c.items + y ∧
      ∀ xs : List (I → ℝ), Admissible c.items xs → wsumChoice c.items xs + y ∈ A g := by
  induction c with
  | @here g x D =>
      refine ⟨0, le_rfl, by simp [wsum, Cut.items], ?_⟩
      intro xs hxs
      simp only [Admissible, Cut.items] at hxs
      obtain ⟨x', hx', rfl⟩ : ∃ x', x' ∈ A g ∧ xs = [x'] := by
        cases hxs with
        | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
      simpa [wsumChoice, Cut.items] using hx'
  | @none g x D =>
      refine ⟨x, A_nonneg g x D.mem, by simp [wsum, Cut.items], ?_⟩
      intro xs hxs
      simp only [Admissible, Cut.items] at hxs
      cases hxs
      simpa [wsumChoice, Cut.items] using D.mem
  | @maxL a b x D c ih =>
      obtain ⟨y, hy, hu, hsub⟩ := ih
      exact ⟨y, hy, hu, fun xs hxs => by
        simp only [A, mem_union]; exact Or.inl (hsub xs hxs)⟩
  | @maxR a b x D c ih =>
      obtain ⟨y, hy, hu, hsub⟩ := ih
      exact ⟨y, hy, hu, fun xs hxs => by
        simp only [A, mem_union]; exact Or.inr (hsub xs hxs)⟩
  | @add a b x x₂ D E c d ihc ihd =>
      obtain ⟨y₁, hy₁, hu₁, hs₁⟩ := ihc
      obtain ⟨y₂, hy₂, hu₂, hs₂⟩ := ihd
      refine ⟨y₁ + y₂, add_nonneg hy₁ hy₂, ?_, ?_⟩
      · have h := congrArg₂ (· + ·) hu₁ hu₂
        simp only [Cut.items, wsum, List.map_append, List.sum_append] at h ⊢
        rw [h]; abel
      · intro xs hxs
        simp only [Admissible, Cut.items] at hxs
        have hlen : c.items.length ≤ xs.length := by
          have := hxs.length_eq; simp at this; omega
        have h1 : List.Forall₂ (fun t x' => x' ∈ A t.1) c.items (xs.take c.items.length) := by
          have := List.forall₂_take c.items.length hxs
          simpa using this
        have h2 : List.Forall₂ (fun t x' => x' ∈ A t.1) d.items (xs.drop c.items.length) := by
          have := List.forall₂_drop c.items.length hxs
          simpa using this
        have hl : c.items.length = (xs.take c.items.length).length := by
          simp; omega
        have hxs' : xs = xs.take c.items.length ++ xs.drop c.items.length := (List.take_append_drop _ _).symm
        rw [hxs', Cut.items, wsumChoice_append hl]
        have : wsumChoice c.items (List.take c.items.length xs) +
            wsumChoice d.items (List.drop c.items.length xs) + (y₁ + y₂) =
            (wsumChoice c.items (List.take c.items.length xs) + y₁) +
            (wsumChoice d.items (List.drop c.items.length xs) + y₂) := by abel
        rw [this]
        exact mem_image₂_of_mem (hs₁ _ h1) (hs₂ _ h2)
  | @smul k hk a x D c ih =>
      obtain ⟨y, hy, hu, hsub⟩ := ih
      refine ⟨k • y, smul_nonneg hk.le hy, ?_, ?_⟩
      · have h := congrArg (k • ·) hu
        simp only [Cut.items]; rw [wsum_map_smul]; simpa [smul_add] using h
      · intro xs hxs
        simp only [Admissible, Cut.items, List.forall₂_map_left_iff] at hxs
        simp only [Cut.items]
        rw [wsumChoice_map_smul, ← smul_add]
        exact mem_image_of_mem _ (hsub xs hxs)

/-- La coupe formée de toutes les feuilles. -/
def Cut.leaves : {g : Gate I} → {x : I → ℝ} → (D : Der g x) → Cut D
  | _, _, .var i => .here _
  | _, _, .zero => .here _
  | _, _, .maxL _ D => .maxL (Cut.leaves D)
  | _, _, .maxR _ D => .maxR (Cut.leaves D)
  | _, _, .add D E => .add (Cut.leaves D) (Cut.leaves E)
  | _, _, .smul _ _ D => .smul (Cut.leaves D)

/-- **`lem:as-subst`, cas des feuilles** : si l'antichaîne est l'ensemble des feuilles, `y = 0`. -/
theorem simul_subst_leaves {g : Gate I} {u : I → ℝ} (D : Der g u) :
    u = wsum (Cut.leaves D).items ∧
      ∀ xs : List (I → ℝ), Admissible (Cut.leaves D).items xs →
        wsumChoice (Cut.leaves D).items xs ∈ A g := by
  induction D with
  | var i =>
      refine ⟨by simp [Cut.leaves, Cut.items, wsum], ?_⟩
      intro xs hxs
      simp only [Admissible, Cut.leaves, Cut.items] at hxs
      cases hxs with
      | cons h1 h2 => cases h2; simpa [wsumChoice, Cut.leaves, Cut.items] using h1
  | zero =>
      refine ⟨by simp [Cut.leaves, Cut.items, wsum], ?_⟩
      intro xs hxs
      simp only [Admissible, Cut.leaves, Cut.items] at hxs
      cases hxs with
      | cons h1 h2 => cases h2; simpa [wsumChoice, Cut.leaves, Cut.items] using h1
  | maxL b D ih =>
      refine ⟨ih.1, fun xs hxs => ?_⟩
      simp only [A, mem_union]; exact Or.inl (ih.2 xs hxs)
  | maxR a D ih =>
      refine ⟨ih.1, fun xs hxs => ?_⟩
      simp only [A, mem_union]; exact Or.inr (ih.2 xs hxs)
  | @add a b x y D E ihD ihE =>
      constructor
      · have h := congrArg₂ (· + ·) ihD.1 ihE.1
        simp only [Cut.leaves, Cut.items, wsum, List.map_append, List.sum_append] at h ⊢
        exact h
      · intro xs hxs
        simp only [Admissible, Cut.leaves, Cut.items] at hxs
        set l := (Cut.leaves D).items
        have hlen : l.length ≤ xs.length := by
          have := hxs.length_eq; simp at this; omega
        have h1 : List.Forall₂ (fun t x' => x' ∈ A t.1) l (xs.take l.length) := by
          have := List.forall₂_take l.length hxs
          simpa using this
        have h2 : List.Forall₂ (fun t x' => x' ∈ A t.1) (Cut.leaves E).items (xs.drop l.length) := by
          have := List.forall₂_drop l.length hxs
          simpa using this
        have hl : l.length = (xs.take l.length).length := by simp; omega
        have hxs' : xs = xs.take l.length ++ xs.drop l.length := (List.take_append_drop _ _).symm
        simp only [Cut.leaves, Cut.items]
        rw [hxs', wsumChoice_append hl]
        exact mem_image₂_of_mem (ihD.2 _ h1) (ihE.2 _ h2)
  | smul k hk D ih =>
      constructor
      · have h := congrArg (k • ·) ih.1
        simp only [Cut.leaves, Cut.items]; rw [wsum_map_smul]; simpa using h
      · intro xs hxs
        simp only [Admissible, Cut.leaves, Cut.items, List.forall₂_map_left_iff] at hxs
        simp only [Cut.leaves, Cut.items]
        rw [wsumChoice_map_smul]
        exact mem_image_of_mem _ (ih.2 xs hxs)

/-! ### Les nœuds d'une même porte forment une antichaîne

Dans le modèle en arbre : la porte d'un descendant strict d'un nœud est un sous-terme strict de la porte de
ce nœud, donc lui est différente. -/

/-- `D.Below g'` : `g'` est la porte d'un nœud **strictement** sous la racine de `D`. -/
inductive Der.Below : {g : Gate I} → {x : I → ℝ} → Der g x → Gate I → Prop
  | maxL {a b : Gate I} {x : I → ℝ} {D : Der a x} {g' α x'} :
      Der.NodeF D g' x' α → Der.Below (Der.maxL b D) g'
  | maxR {a b : Gate I} {x : I → ℝ} {D : Der b x} {g' α x'} :
      Der.NodeF D g' x' α → Der.Below (Der.maxR a D) g'
  | addL {a b : Gate I} {x y : I → ℝ} {D : Der a x} {E : Der b y} {g' α x'} :
      Der.NodeF D g' x' α → Der.Below (Der.add D E) g'
  | addR {a b : Gate I} {x y : I → ℝ} {D : Der a x} {E : Der b y} {g' α x'} :
      Der.NodeF E g' x' α → Der.Below (Der.add D E) g'
  | smul {c : ℝ} {hc : 0 < c} {a : Gate I} {x : I → ℝ} {D : Der a x} {g' α x'} :
      Der.NodeF D g' x' α → Der.Below (Der.smul c hc D) g'

theorem Der.NodeF.sizeOf_le {g : Gate I} {x : I → ℝ} {D : Der g x} {g' x' α}
    (h : D.NodeF g' x' α) : sizeOf g' ≤ sizeOf g := by
  induction h with
  | root => exact le_rfl
  | @maxL a b _ _ _ _ _ _ ih => simp only [Gate.max.sizeOf_spec]; omega
  | @maxR a b _ _ _ _ _ _ ih => simp only [Gate.max.sizeOf_spec]; omega
  | @addL a b _ _ _ _ _ _ _ _ ih => simp only [Gate.add.sizeOf_spec]; omega
  | @addR a b _ _ _ _ _ _ _ _ ih => simp only [Gate.add.sizeOf_spec]; omega
  | @smul c hc a _ _ _ _ _ _ ih => simp only [Gate.smul.sizeOf_spec]; omega

/-- **`lem:as-subst`, dernière assertion.**  Aucun descendant strict d'un nœud n'a la même porte que lui ;
donc les nœuds étiquetés par une même porte forment une antichaîne. -/
theorem Der.Below.ne {g : Gate I} {x : I → ℝ} {D : Der g x} {g'} (h : D.Below g') : g' ≠ g := by
  intro heq; subst heq
  cases h with
  | @maxL a b _ _ _ _ _ hn => have := hn.sizeOf_le; simp only [Gate.max.sizeOf_spec] at this; omega
  | @maxR a b _ _ _ _ _ hn => have := hn.sizeOf_le; simp only [Gate.max.sizeOf_spec] at this; omega
  | @addL a b _ _ _ _ _ _ _ hn => have := hn.sizeOf_le; simp only [Gate.add.sizeOf_spec] at this; omega
  | @addR a b _ _ _ _ _ _ _ hn => have := hn.sizeOf_le; simp only [Gate.add.sizeOf_spec] at this; omega
  | @smul c hc a _ _ _ _ _ hn => have := hn.sizeOf_le; simp only [Gate.smul.sizeOf_spec] at this; omega

end TropicalApproximation

#print axioms TropicalApproximation.simul_subst
#print axioms TropicalApproximation.simul_subst_leaves
#print axioms TropicalApproximation.Der.Below.ne
