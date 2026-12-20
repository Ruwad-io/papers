/-
# Article C — Sidon sets: rigidity, affine subspaces, the cubic parabola

Article C (`/mnt/project-files/dernier-tour/C/main.tex`), § Sidon sets.

Énoncés formalisés (preuves complètes, aucun trou, aucun axiome ajouté) :
* `def:sidon`         — `XorUnionCircuits.IsSidon` (le `{t₁,t₂} = {t₃,t₄}` de l'article est écrit comme une disjonction,
                         ce qui est équivalent) ;
* `lem:sidon-rigid`   — `XorUnionCircuits.sidon_rigid` (trichotomie) et `XorUnionCircuits.sidon_rigid_sum` (« Consequently … ») ;
* `lem:sidon-affine`  — `XorUnionCircuits.sidon_affine` (au plus deux éléments, via `encard ≤ 2`) ;
* `lem:parabola`      — `XorUnionCircuits.graph_sidon` (forme générale : graphe de `f` avec au plus deux solutions de
                         `f(x)+f(x+u)=c`) et `XorUnionCircuits.cubic_parabola_sidon` (`{(x, x³)}`) ;
* `thm:sidon`(a), **cas particulier des formules** (circuits `∪⊕` en arbre, sans partage) :
    - borne inférieure, forme « équivalente » de l'article : `XorUnionCircuits.formula_card_le`
      (`|S| ≤ s+1`, et `|S| ≤ s` si `|S|` impair, pour `S` contenu dans un translaté d'un Sidon) ;
    - `XorUnionCircuits.sidon_formula_lower` : une formule produisant un Sidon `T ≠ ∅` a `≥ 2⌈|T|/2⌉-1` nœuds ;
    - borne supérieure : `XorUnionCircuits.formula_upper` (tout `T` fini non vide, Sidon ou non, est produit par une
      formule d'exactement `2⌈|T|/2⌉-1` nœuds) — une formule est un circuit, donc c'est la borne
      supérieure de l'article telle quelle.
  La borne inférieure pour les circuits AVEC partage (DAG ; contextes, nœuds vivants, `lem:sidon-live`)
  n'est PAS formalisée : sur les arbres la récurrence directe suffit, l'article traite le cas général.

Écarts avec l'article :
* Au lieu de `𝔽₂^N`, `lem:sidon-rigid` est démontré dans tout groupe abélien `V` où `v + v = 0` (ce qui
  contient `𝔽₂^N`) ; `lem:sidon-affine` dans tout `ZMod 2`-module (sous-espaces affines de Mathlib).
* `lem:parabola` est énoncé pour tout corps `K` de caractéristique 2 (en particulier `𝔽_{2^m}`), l'ensemble
  vivant dans `K × K` ; l'identification `K × K ≅ 𝔽₂^{2m}` (choix d'une base) n'est qu'un isomorphisme de
  groupes additifs et ne change pas la propriété de Sidon ; elle n'est pas formalisée.
-/
import Mathlib

open Finset

namespace XorUnionCircuits

/-- **`def:sidon`.** `T` is a Sidon set if `t₁ + t₂ = t₃ + t₄` with `tᵢ ∈ T` and `t₁ ≠ t₂` implies
`{t₁, t₂} = {t₃, t₄}`. -/
def IsSidon {V : Type*} [AddCommGroup V] (T : Set V) : Prop :=
  ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ t₃ ∈ T, ∀ t₄ ∈ T, t₁ ≠ t₂ → t₁ + t₂ = t₃ + t₄ →
    (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃)

section rigid

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- The key step of `lem:sidon-rigid`: two distinct elements of `X` and two distinct elements of `Y`
have the same sum (= difference in characteristic 2). -/
theorem sidon_rigid_key (h2 : ∀ v : V, v + v = 0) {T : Set V} (hT : IsSidon T) {X Y : Finset V}
    {c : V} (hXY : ∀ a ∈ X, ∀ b ∈ Y, a + b + c ∈ T) {a a' b b' : V} (ha : a ∈ X) (ha' : a' ∈ X)
    (hb : b ∈ Y) (hb' : b' ∈ Y) (haa : a ≠ a') (hbb : b ≠ b') : a + a' = b + b' := by
  have hsum : (a + b + c) + (a' + b + c) = (a + b' + c) + (a' + b' + c) := by
    have e1 : (a + b + c) + (a' + b + c) = a + a' + (b + b) + (c + c) := by abel
    have e2 : (a + b' + c) + (a' + b' + c) = a + a' + (b' + b') + (c + c) := by abel
    rw [e1, e2, h2, h2, h2]
  have hne : a + b + c ≠ a' + b + c := by
    intro h; apply haa; simpa using h
  rcases hT _ (hXY a ha b hb) _ (hXY a' ha' b hb) _ (hXY a ha b' hb') _ (hXY a' ha' b' hb')
      hne hsum with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd (by simpa using h1) hbb
  · -- a + b = a' + b', hence a + a' = b + b'
    have h1' : a + b = a' + b' := by simpa using h1
    calc a + a' = (a + b) + a' + b := by
          rw [show (a + b) + a' + b = a + a' + (b + b) by abel, h2, add_zero]
      _ = (a' + b') + a' + b := by rw [h1']
      _ = (a' + a') + (b + b') := by abel
      _ = b + b' := by rw [h2, zero_add]

/-- **`lem:sidon-rigid` (rigidity).** Let `T` be a Sidon set, `X, Y` nonempty and `c` with
`X ⊕ Y ⊕ c ⊆ T`. Then `|X| = 1`, or `|Y| = 1`, or `X = {a, a+z}` and `Y = {b, b+z}` with `z ≠ 0`. -/
theorem sidon_rigid (h2 : ∀ v : V, v + v = 0) {T : Set V} (hT : IsSidon T) {X Y : Finset V}
    (hX : X.Nonempty) (hY : Y.Nonempty) {c : V} (hXY : ∀ a ∈ X, ∀ b ∈ Y, a + b + c ∈ T) :
    X.card = 1 ∨ Y.card = 1 ∨
      ∃ a b z : V, z ≠ 0 ∧ X = {a, a + z} ∧ Y = {b, b + z} := by
  by_cases hX1 : X.card = 1
  · exact Or.inl hX1
  by_cases hY1 : Y.card = 1
  · exact Or.inr (Or.inl hY1)
  right; right
  have hX2 : 1 < X.card := lt_of_le_of_ne (one_le_card.2 hX) (Ne.symm hX1)
  have hY2 : 1 < Y.card := lt_of_le_of_ne (one_le_card.2 hY) (Ne.symm hY1)
  obtain ⟨a, ha, a', ha', haa⟩ := one_lt_card.1 hX2
  obtain ⟨b, hb, b', hb', hbb⟩ := one_lt_card.1 hY2
  have key : ∀ {x x' y y' : V}, x ∈ X → x' ∈ X → y ∈ Y → y' ∈ Y → x ≠ x' → y ≠ y' →
      x + x' = y + y' := fun h1 h2' h3 h4 h5 h6 => sidon_rigid_key h2 hT hXY h1 h2' h3 h4 h5 h6
  -- no three elements in X
  have hX3 : X.card = 2 := by
    by_contra hne
    have : 2 < X.card := by omega
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := two_lt_card.1 this
    have e1 := key hx₁ hx₂ hb hb' h12 hbb
    have e2 := key hx₁ hx₃ hb hb' h13 hbb
    exact h23 (add_left_cancel (e1.trans e2.symm))
  have hY3 : Y.card = 2 := by
    by_contra hne
    have : 2 < Y.card := by omega
    obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩ := two_lt_card.1 this
    have e1 := key ha ha' hy₁ hy₂ haa h12
    have e2 := key ha ha' hy₁ hy₃ haa h13
    exact h23 (add_left_cancel (e1.symm.trans e2))
  have hXe : X = {a, a'} := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hX3, card_pair haa]
  have hYe : Y = {b, b'} := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hY3, card_pair hbb]
  have hk := key ha ha' hb hb' haa hbb
  refine ⟨a, b, a + a', ?_, ?_, ?_⟩
  · intro h0; apply haa
    calc a = a + (a' + a') := by rw [h2, add_zero]
      _ = (a + a') + a' := by abel
      _ = a' := by rw [h0, zero_add]
  · rw [hXe]; congr 2
    calc a' = (a + a) + a' := by rw [h2, zero_add]
      _ = a + (a + a') := by abel
  · rw [hYe, hk]; congr 2
    calc b' = (b + b) + b' := by rw [h2, zero_add]
      _ = b + (b + b') := by abel

/-- **`lem:sidon-rigid`, « Consequently » part.** Under the same hypotheses,
`X ⊕ Y = X ⊕ {y}` for every `y ∈ Y`, or `X ⊕ Y = {x} ⊕ Y` for every `x ∈ X`. -/
theorem sidon_rigid_sum (h2 : ∀ v : V, v + v = 0) {T : Set V} (hT : IsSidon T) {X Y : Finset V}
    (hX : X.Nonempty) (hY : Y.Nonempty) {c : V} (hXY : ∀ a ∈ X, ∀ b ∈ Y, a + b + c ∈ T) :
    (∀ y ∈ Y, image₂ (· + ·) X Y = image₂ (· + ·) X {y}) ∨
      (∀ x ∈ X, image₂ (· + ·) X Y = image₂ (· + ·) {x} Y) := by
  rcases sidon_rigid h2 hT hX hY hXY with hX1 | hY1 | ⟨a, b, z, -, rfl, rfl⟩
  · right; intro x hx
    obtain ⟨x₀, rfl⟩ := card_eq_one.1 hX1
    simp only [mem_singleton] at hx; subst hx; rfl
  · left; intro y hy
    obtain ⟨y₀, rfl⟩ := card_eq_one.1 hY1
    simp only [mem_singleton] at hy; subst hy; rfl
  · left; intro y₀ hy₀
    apply Subset.antisymm _ (image₂_subset_left (singleton_subset_iff.2 hy₀))
    intro t ht
    simp only [mem_image₂, mem_insert, mem_singleton] at ht hy₀ ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    by_cases hyy : y = y₀
    · exact ⟨x, hx, y₀, rfl, by rw [hyy]⟩
    · have hyz : y = y₀ + z := by
        rcases hy with rfl | rfl <;> rcases hy₀ with rfl | rfl
        · exact absurd rfl hyy
        · rw [add_assoc, h2, add_zero]
        · rfl
        · exact absurd rfl hyy
      refine ⟨x + z, ?_, y₀, rfl, by rw [hyz]; abel⟩
      rcases hx with rfl | rfl
      · exact Or.inr rfl
      · left; rw [add_assoc, h2, add_zero]

end rigid

section affine

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem zmod2_add_self (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- **`lem:sidon-affine`, core.** An affine subspace contained in a translate of a Sidon set has no
three distinct points. -/
theorem sidon_affine_three {T : Set V} (hT : IsSidon T) (S : AffineSubspace (ZMod 2) V) (c : V)
    (hS : ∀ s ∈ S, s + c ∈ T) {a b d : V} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
    a = b ∨ a = d ∨ b = d := by
  by_contra hne
  push Not at hne
  obtain ⟨hab, had, hbd⟩ := hne
  have h4 : (b -ᵥ a) +ᵥ d ∈ S := AffineSubspace.vadd_mem_of_mem_direction
    (AffineSubspace.vsub_mem_direction hb ha) hd
  have h2 := zmod2_add_self (V := V)
  have e4 : (b -ᵥ a) +ᵥ d = a + b + d := by
    rw [vsub_eq_sub, vadd_eq_add, sub_eq_add_neg]
    have : -a = a := by
      rw [neg_eq_iff_add_eq_zero, h2]
    rw [this]; abel
  rw [e4] at h4
  have hsum : (a + c) + (b + c) = (d + c) + (a + b + d + c) := by
    rw [show (d + c) + (a + b + d + c) = (a + c) + (b + c) + (d + d) by abel, h2, add_zero]
  have hne : a + c ≠ b + c := fun h => hab (add_right_cancel h)
  rcases hT _ (hS a ha) _ (hS b hb) _ (hS d hd) _ (hS _ h4) hne hsum with ⟨h, -⟩ | ⟨-, h⟩
  · exact had (add_right_cancel h)
  · -- b + c = d + c
    exact hbd (add_right_cancel h)

/-- **`lem:sidon-affine`.** An affine subspace contained in a translate of a Sidon set has at most two
elements. -/
theorem sidon_affine {T : Set V} (hT : IsSidon T) (S : AffineSubspace (ZMod 2) V) (c : V)
    (hS : ∀ s ∈ S, s + c ∈ T) : (S : Set V).encard ≤ 2 := by
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    have hsub : (S : Set V) ⊆ {a, b} := by
      intro d hd
      rcases sidon_affine_three hT S c hS ha hb hd with h | h | h
      · exact absurd h hab
      · simp [h]
      · simp [h]
    calc (S : Set V).encard ≤ ({a, b} : Set V).encard := Set.encard_le_encard hsub
      _ = 2 := Set.encard_pair hab
  · push Not at h
    have : (S : Set V).encard ≤ 1 := Set.encard_le_one_iff.2 fun a b ha hb => h a ha b hb
    exact this.trans (by norm_num)

end affine

section parabola

variable {K : Type*} [Field K] [CharP K 2]

theorem char2_add_self (x : K) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- **`lem:parabola`, general form.** The graph `{(x, f x)}` of `f : K → K` is a Sidon set of `K × K`
whenever, for every `u ≠ 0` and every `c`, the equation `f(x) + f(x+u) = c` has at most two solutions. -/
theorem graph_sidon (f : K → K)
    (hf : ∀ u : K, u ≠ 0 → ∀ c z₁ z₂ z₃ : K, f z₁ + f (z₁ + u) = c → f z₂ + f (z₂ + u) = c →
      f z₃ + f (z₃ + u) = c → z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃) :
    IsSidon {p : K × K | p.2 = f p.1} := by
  have h2 := char2_add_self (K := K)
  rintro ⟨x, fx⟩ hx ⟨y, fy⟩ hy ⟨x', fx'⟩ hx' ⟨y', fy'⟩ hy' hne hsum
  simp only [Set.mem_ofPred_eq] at hx hy hx' hy'
  subst hx hy hx' hy'
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum ⊢
  obtain ⟨hs1, hs2⟩ := hsum
  have hxy : x ≠ y := fun h => hne (by rw [h])
  set u := x + y with hu
  have hu0 : u ≠ 0 := by
    intro h; apply hxy
    calc x = x + (y + y) := by rw [h2, add_zero]
      _ = (x + y) + y := by ring
      _ = y := by rw [← hu, h, zero_add]
  have hyu : y = x + u := by rw [hu, ← add_assoc, h2, zero_add]
  have hyu' : y' = x' + u := by rw [hs1, ← add_assoc, h2, zero_add]
  have hxu : x + u ≠ x := by intro h; apply hu0; simpa using h
  -- `x`, `x + u` and `x'` are solutions of `f z + f (z + u) = c` with `c = f x + f y`
  have s1 : f x + f (x + u) = f x + f y := by rw [← hyu]
  have s2 : f (x + u) + f (x + u + u) = f x + f y := by
    rw [add_assoc, h2, add_zero, ← hyu, add_comm]
  have s3 : f x' + f (x' + u) = f x + f y := by rw [← hyu', hs2]
  rcases hf u hu0 _ x (x + u) x' s1 s2 s3 with h | h | h
  · exact absurd h.symm hxu
  · have e1 : x' = x := h.symm
    have e2 : y' = y := by rw [hyu', e1, ← hyu]
    left; rw [e1, e2]; simp
  · have e1 : x' = y := by rw [← h, ← hyu]
    have e2 : y' = x := by rw [hyu', ← h, add_assoc, h2, add_zero]
    right; rw [e1, e2]; simp

/-- The difference function of `x ↦ x³` in characteristic 2. -/
theorem cube_diff (z u : K) : z ^ 3 + (z + u) ^ 3 = u * z ^ 2 + u ^ 2 * z + u ^ 3 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination (z ^ 3 + z ^ 2 * u + z * u ^ 2) * h2

/-- For `f(x) = x³` and `u ≠ 0`, the solutions of `f(z) + f(z+u) = f(x) + f(x+u)` are `x` and `x + u`. -/
theorem cube_solutions {u : K} (hu : u ≠ 0) {x z : K}
    (h : z ^ 3 + (z + u) ^ 3 = x ^ 3 + (x + u) ^ 3) : z = x ∨ z = x + u := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hprod : u * ((z + x) * (z + x + u)) = 0 := by
    linear_combination h + (-u * z ^ 2 + u * z * x + 2 * u * x ^ 2 - u ^ 2 * z + 2 * u ^ 2 * x
      - z ^ 3 + x ^ 3) * h2
  rcases mul_eq_zero.1 hprod with h0 | h0
  · exact absurd h0 hu
  rcases mul_eq_zero.1 h0 with h0 | h0
  · left
    calc z = z + (x + x) := by rw [char2_add_self, add_zero]
      _ = (z + x) + x := by ring
      _ = x := by rw [h0, zero_add]
  · right
    calc z = (z + x + u) + (x + u) := by
          rw [show (z + x + u) + (x + u) = z + (x + x) + (u + u) by ring, char2_add_self,
            char2_add_self, add_zero, add_zero]
      _ = x + u := by rw [h0, zero_add]

/-- **`lem:parabola`.** The cubic parabola `{(x, x³) : x ∈ K}` is a Sidon set, for every field `K` of
characteristic 2 (in particular `K = 𝔽_{2^m}`). -/
theorem cubic_parabola_sidon : IsSidon {p : K × K | p.2 = p.1 ^ 3} := by
  apply graph_sidon (fun x => x ^ 3)
  intro u hu c z₁ z₂ z₃ h₁ h₂ h₃
  have a := cube_solutions hu (x := z₁) (z := z₂) (h₂.trans h₁.symm)
  have b := cube_solutions hu (x := z₁) (z := z₃) (h₃.trans h₁.symm)
  rcases a with a | a
  · exact Or.inl a.symm
  rcases b with b | b
  · exact Or.inr (Or.inl b.symm)
  · exact Or.inr (Or.inr (a.trans b.symm))

end parabola

/-! ## `thm:sidon`(a) for formulas (tree-shaped `∪⊕`-circuits) -/

section formula

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

/-- `∪⊕`-formula over `V` (`def:circuit` with fan-out one): leaves are labelled by finite sets that are
affine subspaces (possibly empty, possibly a single word); inner nodes are unions and sums. -/
inductive Formula (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] : Type _
  | leaf (L : Finset V) (hL : ∃ A : AffineSubspace (ZMod 2) V, (A : Set V) = L)
  | union (a b : Formula V)
  | sum (a b : Formula V)

/-- The set produced by a formula. -/
def Formula.produce : Formula V → Finset V
  | .leaf L _ => L
  | .union a b => a.produce ∪ b.produce
  | .sum a b => image₂ (· + ·) a.produce b.produce

/-- Size = number of nodes, leaves included. -/
def Formula.size : Formula V → ℕ
  | .leaf _ _ => 1
  | .union a b => a.size + b.size + 1
  | .sum a b => a.size + b.size + 1

omit [DecidableEq V] in
theorem Formula.size_pos : ∀ Φ : Formula V, 1 ≤ Φ.size
  | .leaf _ _ => le_rfl
  | .union _ _ => by simp [Formula.size]
  | .sum _ _ => by simp [Formula.size]

/-- Lower bound, in the « equivalently » form of `thm:sidon`(a): a formula with `s` nodes producing a set
`S` contained in a translate of a Sidon set satisfies `|S| ≤ s + 1`, and `|S| ≤ s` if `|S|` is odd. -/
theorem formula_card_le {T : Set V} (hT : IsSidon T) :
    ∀ (Φ : Formula V) (c : V), (∀ x ∈ Φ.produce, x + c ∈ T) →
      Φ.produce.card ≤ Φ.size + 1 ∧ (Odd Φ.produce.card → Φ.produce.card ≤ Φ.size)
  | .leaf L ⟨A, hA⟩, c, hc => by
      simp only [Formula.produce, Formula.size] at hc ⊢
      have hS : ∀ s ∈ A, s + c ∈ T := fun s hs => hc s (by rw [← Finset.mem_coe, ← hA]; exact hs)
      have h := sidon_affine hT A c hS
      rw [hA, Set.encard_coe_eq_coe_finsetCard] at h
      have h2 : L.card ≤ 2 := by exact_mod_cast h
      refine ⟨h2, fun hodd => ?_⟩
      rcases hodd with ⟨k, hk⟩; omega
  | .union a b, c, hc => by
      simp only [Formula.produce, Formula.size] at hc ⊢
      have ha := formula_card_le hT a c fun x hx => hc x (mem_union_left _ hx)
      have hb := formula_card_le hT b c fun x hx => hc x (mem_union_right _ hx)
      have hu := card_union_le a.produce b.produce
      refine ⟨by omega, fun hodd => ?_⟩
      by_contra hlt
      push Not at hlt
      have e1 : a.produce.card = a.size + 1 := by omega
      have e2 : b.produce.card = b.size + 1 := by omega
      have na : ¬ Odd a.produce.card := fun h => by have := ha.2 h; omega
      have nb : ¬ Odd b.produce.card := fun h => by have := hb.2 h; omega
      rw [Nat.not_odd_iff_even] at na nb
      have hev : Even (a.produce ∪ b.produce).card := by
        have : (a.produce ∪ b.produce).card = a.produce.card + b.produce.card := by omega
        rw [this]; exact na.add nb
      exact (Nat.not_even_iff_odd.2 hodd) hev
  | .sum a b, c, hc => by
      simp only [Formula.produce, Formula.size] at hc ⊢
      have h2 : ∀ v : V, v + v = 0 := zmod2_add_self
      have hsa := Formula.size_pos a
      have hsb := Formula.size_pos b
      by_cases hA : a.produce.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty] at hA; simp [hA]
      by_cases hB : b.produce.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty] at hB; simp [hB]
      have hXY : ∀ x ∈ a.produce, ∀ y ∈ b.produce, x + y + c ∈ T :=
        fun x hx y hy => hc _ (mem_image₂_of_mem hx hy)
      rcases sidon_rigid_sum h2 hT hA hB hXY with h | h
      · obtain ⟨y, hy⟩ := hB
        rw [h y hy, image₂_singleton_right]
        have ih := formula_card_le hT a (y + c) fun x hx => by rw [← add_assoc]; exact hXY x hx y hy
        have hcard := card_image_le (s := a.produce) (f := fun x => x + y)
        refine ⟨by omega, fun hodd => ?_⟩
        omega
      · obtain ⟨x, hx⟩ := hA
        rw [h x hx, image₂_singleton_left]
        have ih := formula_card_le hT b (x + c) fun y hy => by
          rw [show y + (x + c) = x + y + c by abel]; exact hXY x hx y hy
        have hcard := card_image_le (s := b.produce) (f := fun y => x + y)
        refine ⟨by omega, fun hodd => ?_⟩
        omega

/-- **`thm:sidon`(a), lower bound, for formulas.** A `∪⊕`-formula producing a nonempty Sidon set `T` has at
least `2⌈|T|/2⌉ - 1` nodes. -/
theorem sidon_formula_lower {T : Finset V} (hT : IsSidon (T : Set V)) (Φ : Formula V)
    (hΦ : Φ.produce = T) : 2 * ((T.card + 1) / 2) - 1 ≤ Φ.size := by
  have h := formula_card_le hT Φ 0 (fun x hx => by rw [add_zero, hΦ] at *; exact hx)
  rw [hΦ] at h
  obtain ⟨h1, h2⟩ := h
  rcases Nat.even_or_odd T.card with he | ho
  · obtain ⟨k, hk⟩ := he; omega
  · have := h2 ho; obtain ⟨k, hk⟩ := ho; omega

/-- A set of at most two words is an affine subspace over `𝔽₂`. -/
theorem pair_affine (a b : V) : ∃ A : AffineSubspace (ZMod 2) V, (A : Set V) = (({a, b} : Finset V) : Set V) := by
  refine ⟨AffineSubspace.mk' a (Submodule.span (ZMod 2) {b - a}), ?_⟩
  ext p
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
    coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht⟩
    rcases (show t = 0 ∨ t = 1 by clear ht; revert t; decide) with rfl | rfl
    · left; rw [zero_smul] at ht; exact (sub_eq_zero.1 ht.symm)
    · right; rw [one_smul] at ht; exact (sub_left_inj.1 ht.symm)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- **`thm:sidon`(a), upper bound.** Every nonempty finite set `T` (Sidon or not) is produced by a
`∪⊕`-formula with exactly `2⌈|T|/2⌉ - 1` nodes (unions of leaves with two words). -/
theorem formula_upper : ∀ (m : ℕ) (T : Finset V), T.card = m → T.Nonempty →
    ∃ Φ : Formula V, Φ.produce = T ∧ Φ.size = 2 * ((T.card + 1) / 2) - 1
  | m, T, _hm, hT => by
    by_cases h3 : T.card ≤ 2
    · -- a single leaf
      obtain ⟨a, ha⟩ := hT
      have : ∃ b, T = {a, b} := by
        by_cases h1 : T.card = 1
        · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
          exact ⟨a, by simp at ha; subst ha; simp⟩
        · have h2 : T.card = 2 := by have := card_pos.2 ⟨a, ha⟩; omega
          obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
          simp at ha
          rcases ha with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, pair_comm _ _⟩
      obtain ⟨b, hb⟩ := this
      refine ⟨.leaf T (hb ▸ pair_affine a b), rfl, ?_⟩
      simp only [Formula.size]
      have := card_pos.2 ⟨a, ha⟩
      omega
    · push Not at h3
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < T.card)
      set T' := T \ {a, b} with hT'
      have hsub : ({a, b} : Finset V) ⊆ T := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hcard : T'.card = T.card - 2 := by
        rw [hT', card_sdiff_of_subset hsub, card_pair hab]
      have hne : T'.Nonempty := by rw [← card_pos]; omega
      obtain ⟨Φ', hΦ', hs'⟩ := formula_upper (T.card - 2) T' hcard hne
      refine ⟨.union (.leaf {a, b} (pair_affine a b)) Φ', ?_, ?_⟩
      · simp only [Formula.produce, hΦ', hT']
        exact union_sdiff_of_subset hsub
      · simp only [Formula.size, hs', hcard]
        omega
  termination_by m _ _ _ => m
  decreasing_by omega

end formula

end XorUnionCircuits

#print axioms XorUnionCircuits.sidon_rigid
#print axioms XorUnionCircuits.sidon_rigid_sum
#print axioms XorUnionCircuits.sidon_affine
#print axioms XorUnionCircuits.graph_sidon
#print axioms XorUnionCircuits.cubic_parabola_sidon
#print axioms XorUnionCircuits.formula_card_le
#print axioms XorUnionCircuits.sidon_formula_lower
#print axioms XorUnionCircuits.formula_upper
