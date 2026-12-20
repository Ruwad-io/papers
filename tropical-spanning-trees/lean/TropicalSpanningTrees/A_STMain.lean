/-
# Article A1 — proof of `thm:main` (complete graphs `K_n`) and of `lem:epsKn`

Ground set: the edges `Edge n` of `K_n`; bases: the Hamiltonian paths `T_σ` (`pathE σ`, the path
`σ(0), σ(1), …, σ(n-1)`); circuits: the triangles `edgesIn S`, `|S| = 3`.  Probability space:
`Equiv.Perm (Fin n)` with the uniform weights `1/n!` (every Hamiltonian path is `T_σ` for exactly
two `σ`, so this is the uniform distribution on paths; only the weights `1/n!` on arrangements
are used).
-/
import TropicalSpanningTrees.A_STCor
import TropicalSpanningTrees.A_STKn
import TropicalSpanningTrees.A_STNum

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace TropicalSpanningTrees.A

/-! ### `s ≥ 1`: a circuit without addition gates -/

namespace Circ

variable {I : Type} [Fintype I] [DecidableEq I]

theorem ind_nonneg (F : Finset I) (i : I) : 0 ≤ ind F i := by
  unfold ind; split_ifs <;> norm_num

/-- Without addition gates, `f_k(𝟙_B) ≤ max_{e ∈ B} f_k(𝟙_{e})`. -/
theorem eval_ind_le_of_noAdd (Φ : Circ I) (h0 : Φ.sizePlus = 0) (B : Finset I) (hB : B.Nonempty) :
    ∀ k : Fin Φ.size, Φ.eval (ind B) k ≤ B.sup' hB (fun e => Φ.eval (ind {e}) k) := by
  have hadd : ∀ k : Fin Φ.size, ∀ a b : Fin k, Φ.kind k ≠ .add a b := by
    intro k a b hk
    have := Φ.mem_addGates hk
    unfold sizePlus at h0; rw [card_eq_zero] at h0; rw [h0] at this; simp at this
  intro k
  induction' hv : k.val using Nat.strong_induction_on with v ih generalizing k
  obtain ⟨e0, he0⟩ := hB
  cases hk : Φ.kind k with
  | var i =>
    rw [Φ.eval_var _ hk]
    by_cases hi : i ∈ B
    · refine le_sup'_of_le _ hi ?_
      rw [Φ.eval_var _ hk]; simp [ind, hi]
    · refine le_sup'_of_le _ he0 ?_
      rw [Φ.eval_var _ hk]; simp only [ind, hi, if_false]; exact ind_nonneg _ _
  | zero =>
    rw [Φ.eval_zero _ hk]
    exact le_sup'_of_le _ he0 (by rw [Φ.eval_zero _ hk])
  | max s hs =>
    rw [Φ.eval_max _ hk]
    refine sup'_le _ _ fun a ha => ?_
    refine (ih (Φ.lift a).val (by rw [← hv]; exact Φ.lift_lt a) (Φ.lift a) rfl).trans ?_
    refine sup'_le _ _ fun e he => le_sup'_of_le _ he ?_
    rw [Φ.eval_max _ hk]
    exact le_sup' (fun a => Φ.eval (ind {e}) (Φ.lift a)) ha
  | add a b => exact absurd hk (hadd k a b)
  | smul c hc a =>
    rw [Φ.eval_smul _ hk]
    have ih' := ih (Φ.lift a).val (by rw [← hv]; exact Φ.lift_lt a) (Φ.lift a) rfl
    obtain ⟨e, he, hmax⟩ := exists_mem_eq_sup' ⟨e0, he0⟩ (fun e => Φ.eval (ind {e}) (Φ.lift a))
    rw [hmax] at ih'
    refine le_sup'_of_le _ he ?_
    rw [Φ.eval_smul _ hk]
    exact mul_le_mul_of_nonneg_left ih' hc.le

/-- `size₊(Φ) ≥ 1` as soon as `Φ(𝟙_{e}) ≤ 1` for all `e` and `Φ(𝟙_B) > 1` for some nonempty `B`
(first lines of the proof of `thm:main`). -/
theorem one_le_sizePlus (Φ : Circ I) (h1 : ∀ e, Φ.value (ind {e}) ≤ 1) (B : Finset I)
    (hBne : B.Nonempty) (hB : 1 < Φ.value (ind B)) : 1 ≤ Φ.sizePlus := by
  by_contra h
  push Not at h
  have h0 : Φ.sizePlus = 0 := by omega
  have := Φ.eval_ind_le_of_noAdd h0 B hBne Φ.out
  have h2 : B.sup' hBne (fun e => Φ.eval (ind {e}) Φ.out) ≤ 1 := sup'_le _ _ fun e _ => h1 e
  unfold value at hB h1
  linarith

/-! ### Derivations (`def:derivation`) and `lem:subst` with derivation trees -/

/-- **`def:derivation`.**  A derivation of `x ∈ A_k`: a finite rooted tree whose root is labelled
`(k, x)`; an input gate is a leaf, a `max` gate has one child labelled by one of its inputs and the
same vector, a scalar gate `c · h` has one child `(h, c⁻¹ x)`, a `+` gate `h + h'` has two children
`(h, x')`, `(h', x'')` with `x' + x'' = x`. -/
inductive Deriv (Φ : Circ I) : Fin Φ.size → (I → ℝ) → Type
  | var {k : Fin Φ.size} {i : I} (h : Φ.kind k = .var i) : Deriv Φ k (Pi.single i 1)
  | zero {k : Fin Φ.size} (h : Φ.kind k = .zero) : Deriv Φ k 0
  | max {k : Fin Φ.size} {s : Finset (Fin k)} {hs : s.Nonempty} (h : Φ.kind k = .max s hs)
      (a : Fin k) (ha : a ∈ s) {x : I → ℝ} (d : Deriv Φ (Φ.lift a) x) : Deriv Φ k x
  | smul {k : Fin Φ.size} {c : ℝ} {hc : 0 < c} {a : Fin k} (h : Φ.kind k = .smul c hc a)
      {x : I → ℝ} (d : Deriv Φ (Φ.lift a) x) : Deriv Φ k (c • x)
  | add {k : Fin Φ.size} {a b : Fin k} (h : Φ.kind k = .add a b) {x₁ x₂ : I → ℝ}
      (d₁ : Deriv Φ (Φ.lift a) x₁) (d₂ : Deriv Φ (Φ.lift b) x₂) : Deriv Φ k (x₁ + x₂)

/-- `Node d g x`: some node of the derivation `d` is labelled `(g, x)`. -/
inductive Node (Φ : Circ I) : {k : Fin Φ.size} → {x : I → ℝ} → Deriv Φ k x →
    Fin Φ.size → (I → ℝ) → Prop
  | root {k : Fin Φ.size} {x : I → ℝ} (d : Deriv Φ k x) : Node Φ d k x
  | max {k : Fin Φ.size} {s : Finset (Fin k)} {hs : s.Nonempty} (h : Φ.kind k = .max s hs)
      (a : Fin k) (ha : a ∈ s) {x : I → ℝ} (d : Deriv Φ (Φ.lift a) x) {g : Fin Φ.size} {y : I → ℝ}
      (hn : Node Φ d g y) : Node Φ (Deriv.max h a ha d) g y
  | smul {k : Fin Φ.size} {c : ℝ} {hc : 0 < c} {a : Fin k} (h : Φ.kind k = .smul c hc a)
      {x : I → ℝ} (d : Deriv Φ (Φ.lift a) x) {g : Fin Φ.size} {y : I → ℝ}
      (hn : Node Φ d g y) : Node Φ (Deriv.smul h d) g y
  | addl {k : Fin Φ.size} {a b : Fin k} (h : Φ.kind k = .add a b) {x₁ x₂ : I → ℝ}
      (d₁ : Deriv Φ (Φ.lift a) x₁) (d₂ : Deriv Φ (Φ.lift b) x₂) {g : Fin Φ.size} {y : I → ℝ}
      (hn : Node Φ d₁ g y) : Node Φ (Deriv.add h d₁ d₂) g y
  | addr {k : Fin Φ.size} {a b : Fin k} (h : Φ.kind k = .add a b) {x₁ x₂ : I → ℝ}
      (d₁ : Deriv Φ (Φ.lift a) x₁) (d₂ : Deriv Φ (Φ.lift b) x₂) {g : Fin Φ.size} {y : I → ℝ}
      (hn : Node Φ d₂ g y) : Node Φ (Deriv.add h d₁ d₂) g y

/-- The label of the root of a derivation lies in `A_k`. -/
theorem Deriv.mem {Φ : Circ I} : ∀ {k : Fin Φ.size} {x : I → ℝ}, Deriv Φ k x → x ∈ Φ.A k
  | _, _, .var h => by rw [Φ.A_var h]; exact mem_singleton_self _
  | _, _, .zero h => by rw [Φ.A_zero h]; exact mem_singleton_self _
  | _, _, .max h a ha d => by rw [Φ.A_max h]; exact mem_biUnion.2 ⟨a, ha, d.mem⟩
  | _, _, .smul h d => by rw [Φ.A_smul h]; exact mem_image_of_mem _ d.mem
  | _, _, .add h d₁ d₂ => by rw [Φ.A_add h]; exact mem_image₂_of_mem d₁.mem d₂.mem

/-- Every `x ∈ A_k` has a derivation. -/
theorem exists_deriv (Φ : Circ I) (k : Fin Φ.size) : ∀ x ∈ Φ.A k, Nonempty (Deriv Φ k x) := by
  induction' hv : k.val using Nat.strong_induction_on with v ih generalizing k
  intro x hx
  have ih' : ∀ a : Fin k, ∀ y ∈ Φ.A (Φ.lift a), Nonempty (Deriv Φ (Φ.lift a) y) :=
    fun a => ih _ (by rw [← hv]; exact Φ.lift_lt a) _ rfl
  cases hk : Φ.kind k with
  | var i =>
    rw [Φ.A_var hk, mem_singleton] at hx; subst hx; exact ⟨.var hk⟩
  | zero => rw [Φ.A_zero hk, mem_singleton] at hx; subst hx; exact ⟨.zero hk⟩
  | max s hs =>
    rw [Φ.A_max hk, mem_biUnion] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨d⟩ := ih' a x hxa
    exact ⟨.max hk a ha d⟩
  | add a b =>
    rw [Φ.A_add hk, mem_image₂] at hx
    obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := hx
    obtain ⟨d₁⟩ := ih' a x₁ h₁
    obtain ⟨d₂⟩ := ih' b x₂ h₂
    exact ⟨.add hk d₁ d₂⟩
  | smul c hc a =>
    rw [Φ.A_smul hk, mem_image] at hx
    obtain ⟨x₀, h₀, rfl⟩ := hx
    obtain ⟨d⟩ := ih' a x₀ h₀
    exact ⟨.smul hk d⟩

/-- `lem:subst`, relative form: for a node `(g, x)` of a derivation `d` of `x₀ ∈ A_k` there are
`α > 0` and `y ≥ 0` with `x₀ = α x + y` and `α x' + y ∈ A_k` for every `x' ∈ A_g`. -/
theorem subst_rel {Φ : Circ I} {k : Fin Φ.size} {x₀ : I → ℝ} {d : Deriv Φ k x₀} {g : Fin Φ.size}
    {x : I → ℝ} (hn : Node Φ d g x) :
    ∃ α : ℝ, 0 < α ∧ ∃ y : I → ℝ, 0 ≤ y ∧ x₀ = α • x + y ∧
      ∀ x' ∈ Φ.A g, α • x' + y ∈ Φ.A k := by
  induction hn with
  | root d => exact ⟨1, one_pos, 0, le_rfl, by simp, fun x' hx' => by simpa using hx'⟩
  | max h a ha d hn ih =>
    obtain ⟨α, hα, y, hy, hx, hA⟩ := ih
    refine ⟨α, hα, y, hy, hx, fun x' hx' => ?_⟩
    rw [Φ.A_max h]; exact mem_biUnion.2 ⟨a, ha, hA x' hx'⟩
  | @smul k c hc a h x d g y' hn ih =>
    obtain ⟨α, hα, y, hy, hx, hA⟩ := ih
    refine ⟨c * α, mul_pos hc hα, c • y, smul_nonneg hc.le hy, ?_, fun x' hx' => ?_⟩
    · rw [hx, smul_add, smul_smul]
    · rw [Φ.A_smul h]
      have := mem_image_of_mem (fun z => c • z) (hA x' hx')
      simpa [smul_add, smul_smul] using this
  | @addl k a b h x₁ x₂ d₁ d₂ g y' hn ih =>
    obtain ⟨α, hα, y, hy, hx, hA⟩ := ih
    have h2 := Φ.A_nonneg _ x₂ d₂.mem
    refine ⟨α, hα, y + x₂, add_nonneg hy h2, by rw [hx, add_assoc], fun x' hx' => ?_⟩
    rw [Φ.A_add h, ← add_assoc]; exact mem_image₂_of_mem (hA x' hx') d₂.mem
  | @addr k a b h x₁ x₂ d₁ d₂ g y' hn ih =>
    obtain ⟨α, hα, y, hy, hx, hA⟩ := ih
    have h1 := Φ.A_nonneg _ x₁ d₁.mem
    refine ⟨α, hα, y + x₁, add_nonneg hy h1, by rw [hx]; abel, fun x' hx' => ?_⟩
    rw [Φ.A_add h, show α • x' + (y + x₁) = x₁ + (α • x' + y) by abel]
    exact mem_image₂_of_mem d₁.mem (hA x' hx')

/-- **`lem:subst`.**  Let `𝔇` be a derivation of `u ∈ A_out` and `ν` a node of `𝔇`, labelled
`(g, x)`.  There are `α > 0` and `y ≥ 0` with `u = α x + y` and `α x' + y ∈ A_out` for every
`x' ∈ A_g`.  (In particular the node label satisfies `Good u g x`.) -/
theorem subst {Φ : Circ I} {u : I → ℝ} (d : Deriv Φ Φ.out u) {g : Fin Φ.size} {x : I → ℝ}
    (hn : Node Φ d g x) :
    ∃ α : ℝ, 0 < α ∧ ∃ y : I → ℝ, 0 ≤ y ∧ u = α • x + y ∧
      ∀ x' ∈ Φ.A g, α • x' + y ∈ Φ.A Φ.out :=
  subst_rel hn

/-- **`lem:circuit`.**  If `(C, f)` is not forbidden for the profile `(p, μ)`, i.e.
`p(C ∖ {f}) = μ(C)`, then `p_f = p(C) - μ(C)`. -/
theorem lem_circuit (p : I → ℝ) (μ : Finset I → ℝ) {C : Finset I} {f : I} (hf : f ∈ C)
    (h : ∑ e ∈ C.erase f, p e = μ C) : p f = ∑ e ∈ C, p e - μ C := by
  rw [← h, ← sum_erase_add C p hf]; ring

/-- **`lem:circuit`**, second sentence: if `C` contains an element with `p > 0` and an element with
`p = 0`, some pair `(C, f)`, `f ∈ C`, is forbidden. -/
theorem lem_circuit' (p : I → ℝ) (μ : Finset I → ℝ) {C : Finset I} {e₁ e₂ : I} (h₁ : e₁ ∈ C)
    (h₂ : e₂ ∈ C) (hp₁ : 0 < p e₁) (hp₂ : p e₂ = 0) : ∃ f ∈ C, ∑ e ∈ C.erase f, p e ≠ μ C := by
  by_contra hc
  push Not at hc
  have a := lem_circuit p μ h₁ (hc e₁ h₁)
  have b := lem_circuit p μ h₂ (hc e₂ h₂)
  linarith

end Circ

/-! ### Hamiltonian paths and triangles of `K_n` -/

variable {n : ℕ}

theorem pne {i : ℕ} (h : i + 1 < n) :
    (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, h⟩ := by simp [Fin.ext_iff]

/-- The edge `σ(i)σ(i+1)` of the path `T_σ`. -/
def pedge (σ : Equiv.Perm (Fin n)) {i : ℕ} (h : i + 1 < n) : Edge n :=
  edge (σ.injective.ne (pne h))

/-- The Hamiltonian path `T_σ = σ(0) σ(1) … σ(n-1)` as a set of edges. -/
def pathE (σ : Equiv.Perm (Fin n)) : Finset (Edge n) :=
  univ.image (fun i : Fin (n - 1) => pedge σ (i := i.val) (by have := i.2; omega))

theorem pedge_mem (σ : Equiv.Perm (Fin n)) {i : ℕ} (h : i + 1 < n) : pedge σ h ∈ pathE σ :=
  mem_image.2 ⟨⟨i, by omega⟩, mem_univ _, rfl⟩

theorem card_pathE (σ : Equiv.Perm (Fin n)) : (pathE σ).card = n - 1 := by
  unfold pathE
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  simp only [pedge, edge_inj] at hij
  rcases hij with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have := σ.injective h1; simp [Fin.ext_iff] at this; exact Fin.ext this
  · have a := σ.injective h1; have b := σ.injective h2
    simp [Fin.ext_iff] at a b; omega

theorem pathE_nonempty (σ : Equiv.Perm (Fin n)) (hn : 2 ≤ n) : (pathE σ).Nonempty :=
  ⟨_, pedge_mem σ (i := 0) (by omega)⟩

theorem mem_edgesIn_three {a b c : Fin n} (e : Edge n) :
    e ∈ edgesIn {a, b, c} ↔ ∀ v ∈ e.1, v = a ∨ v = b ∨ v = c := by
  simp [edgesIn]

theorem edgesIn_three {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    edgesIn {a, b, c} = {edge hab, edge hbc, edge hac} := by
  ext ⟨z, hz⟩
  rw [mem_edgesIn_three]
  induction z using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa using hz
    simp only [Sym2.mem_iff, mem_insert, mem_singleton, edge, Subtype.mk.injEq, Sym2.eq_iff]
    constructor
    · intro h
      have hx := h x (Or.inl rfl)
      have hy := h y (Or.inr rfl)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
    · rintro (h | h | h) v hv <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with rfl | rfl <;>
        simp

theorem card_edgesIn_three {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (edgesIn {a, b, c}).card = 3 := by
  rw [edgesIn_three hab hbc hac]
  have h1 : edge hab ≠ edge hbc := by rw [Ne, edge_inj]; tauto
  have h2 : edge hab ≠ edge hac := by rw [Ne, edge_inj]; tauto
  have h3 : edge hbc ≠ edge hac := by rw [Ne, edge_inj]; tauto
  rw [card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem (by simp [h3]),
    card_singleton]

/-- The triangles of `K_n` (as edge sets). -/
def triangles (n : ℕ) : Finset (Finset (Edge n)) := (powersetCard 3 univ).image edgesIn

theorem card_of_mem_triangles {Q : Finset (Edge n)} (hQ : Q ∈ triangles n) : Q.card = 3 := by
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hQ
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hS).2
  exact card_edgesIn_three hab hbc hac

/-- If `T_σ` is admissible for `(p, μ)`, no triple `(σ(i), σ(i+1), σ(i+2))` is forbidden. -/
theorem not_forb_of_admissible (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) (σ : Equiv.Perm (Fin n))
    (hadm : Circ.Admissible p μ (triangles n) (pathE σ)) {i : ℕ} (h : i + 2 < n) :
    ¬ Forb p μ (σ ⟨i, by omega⟩) (σ ⟨i + 1, by omega⟩) (σ ⟨i + 2, h⟩) := by
  set a := σ ⟨i, by omega⟩
  set b := σ ⟨i + 1, by omega⟩
  set c := σ ⟨i + 2, h⟩
  have hab : a ≠ b := σ.injective.ne (by simp [Fin.ext_iff])
  have hbc : b ≠ c := σ.injective.ne (by simp [Fin.ext_iff])
  have hac : a ≠ c := σ.injective.ne (by simp [Fin.ext_iff])
  rintro ⟨-, -, -, hF⟩
  apply hF
  have hQ : edgesIn {a, b, c} ∈ triangles n := by
    refine mem_image.2 ⟨{a, b, c}, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, rfl⟩
    rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
      card_singleton]
  have hf : edge hac ∈ edgesIn {a, b, c} := by rw [edgesIn_three hab hbc hac]; simp
  have h1 : edge hab ≠ edge hbc := by rw [Ne, edge_inj]; tauto
  have h2 : edge hab ≠ edge hac := by rw [Ne, edge_inj]; tauto
  have h3 : edge hbc ≠ edge hac := by rw [Ne, edge_inj]; tauto
  have herase : (edgesIn {a, b, c}).erase (edge hac) = {edge hab, edge hbc} := by
    rw [edgesIn_three hab hbc hac]
    ext e; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne
    · rintro (h | h)
      · exact ⟨h ▸ h2, Or.inl h⟩
      · exact ⟨h ▸ h3, Or.inr (Or.inl h)⟩
  have hsub : (edgesIn {a, b, c}).erase (edge hac) ⊆ pathE σ := by
    rw [herase]
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact pedge_mem σ (i := i) (by omega)
    · exact pedge_mem σ (i := i + 1) h
  have := hadm _ hQ _ hf hsub
  rw [herase, sum_pair h1] at this
  simp only [pv, dif_neg hab, dif_neg hbc]
  exact this

/-- The set of forbidden ordered triples, as maps `Fin 3 → Fin n`. -/
noncomputable def forbSet (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) : Finset (Fin 3 → Fin n) := by
  classical exact univ.filter (fun t => Forb p μ (t 0) (t 1) (t 2))

theorem mem_forbSet (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) (t : Fin 3 → Fin n) :
    t ∈ forbSet p μ ↔ Forb p μ (t 0) (t 1) (t 2) := by
  classical
  unfold forbSet; simp

/-- `(Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n`. -/
def triEquiv : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n where
  toFun t := (t 0, t 1, t 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

theorem card_forbSet (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) :
    (forbSet p μ).card = nForb p μ := by
  classical
  have : (forbSet p μ).card = ∑ t : Fin 3 → Fin n, ifb (Forb p μ (t 0) (t 1) (t 2)) := by
    unfold forbSet ifb; rw [card_filter]
  rw [this, nForb, S3, ← Fintype.sum_equiv triEquiv.symm (fun x : Fin n × Fin n × Fin n =>
      ifb (Forb p μ x.1 x.2.1 x.2.2)) _ (fun x => rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

/-! ### `lem:epsKn` -/

/-- The uniform weights on arrangements. -/
noncomputable def unif (n : ℕ) : Equiv.Perm (Fin n) → ℝ := fun _ => 1 / n.factorial

theorem unif_nonneg (σ : Equiv.Perm (Fin n)) : 0 ≤ unif n σ := by unfold unif; positivity

theorem prob_unif_le (S : Equiv.Perm (Fin n) → Prop) (T : Equiv.Perm (Fin n) → Prop)
    [DecidablePred T] (h : ∀ σ, S σ → T σ) :
    Circ.prob (unif n) S ≤ ((univ.filter T).card : ℝ) / n.factorial := by
  classical
  unfold Circ.prob unif
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (fun σ hσ => by
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢; exact h σ hσ)

theorem prob_unif_univ : Circ.prob (unif n) (fun _ => True) = 1 := by
  classical
  unfold Circ.prob unif
  rw [sum_const, nsmul_eq_mul]
  have h0 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  simp [Fintype.card_perm, h0]

/-- **`lem:epsKn`, bound for `εA`.**  For `n ≥ 54`, every profile `(p, μ)` on `K_n` whose density
`ρ = |{e : p_e > 0}| / C(n,2)` lies in `[1/3, 2/3]` satisfies
`P[T_σ admissible for (p, μ)] ≤ 10 n^{1/4} (8/9)^{n/3}`. -/
theorem epsKn_A (hn : 54 ≤ n) (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ)
    (h1 : Fintype.card (Edge n) ≤ 3 * (univ.filter (fun e => 0 < p e)).card)
    (h2 : 3 * (univ.filter (fun e => 0 < p e)).card ≤ 2 * Fintype.card (Edge n)) :
    Circ.prob (unif n) (fun σ => Circ.Admissible p μ (triangles n) (pathE σ)) ≤
      10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3) := by
  have hL : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  set F := forbSet p μ
  refine (prob_unif_le _ (fun σ => ∀ j : Fin (n / 3), blk hL σ j ∉ F) ?_).trans ?_
  · intro σ hadm j hmem
    rw [mem_forbSet] at hmem
    have hj := j.2
    refine not_forb_of_admissible p μ σ hadm (i := 3 * j.val) (by omega) ?_
    convert hmem using 2 <;> simp [blk, pos]
  have hFinj : ∀ t ∈ F, Function.Injective t := by
    intro t ht
    obtain ⟨h01, h12, h02, -⟩ := (mem_forbSet p μ t).1 ht
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have hf : (1 / 9 : ℝ) * n.descFactorial 3 ≤ F.card := by
    rw [card_forbSet, descFactorial_three n (by omega)]
    have hd := (density p μ (by omega)).2
    have hM : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
    have hρ1 : 1 / 3 ≤ rho p := by
      unfold rho; rw [le_div_iff₀ hM, ← card_edge]
      have : ((Fintype.card (Edge n) : ℕ) : ℝ) ≤ ((3 * (univ.filter (fun e => 0 < p e)).card : ℕ) : ℝ) :=
        by exact_mod_cast h1
      push_cast at this; linarith
    have hρ2 : rho p ≤ 2 / 3 := by
      unfold rho; rw [div_le_iff₀ hM, ← card_edge]
      have : ((3 * (univ.filter (fun e => 0 < p e)).card : ℕ) : ℝ) ≤ ((2 * Fintype.card (Edge n) : ℕ) : ℝ) :=
        by exact_mod_cast h2
      push_cast at this; linarith
    have hnR : (54 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) ≤ n * (n - 1) * (n - 2) := by
      apply mul_nonneg (mul_nonneg _ _) _ <;> linarith
    have : 1 / 9 ≤ rho p * (1 - rho p) / 2 := by nlinarith
    calc 1 / 9 * ((n : ℝ) * (n - 1) * (n - 2)) ≤ rho p * (1 - rho p) / 2 * (n * (n - 1) * (n - 2)) :=
          mul_le_mul_of_nonneg_right this hpos
      _ ≤ nForb p μ := hd
  have hE := corE1 n F hFinj (1 / 9) hf
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac]
  refine hE.trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ hfac.le
  exact epsA_num n hn betaE1 betaE1_le_one (fun k hk => betaE1_ge hk)

/-- **`lem:epsKn`, bound for `εB`.**  For `n ≥ 4` and every set `F` of fewer than `2/3 C(n,2)`
edges, `P[T_σ ⊆ F] ≤ 9 n^{1/4} (2/3)^{n/2}`. -/
theorem epsKn_B (hn : 4 ≤ n) (F : Finset (Edge n)) (hF : 3 * F.card < 2 * Fintype.card (Edge n)) :
    Circ.prob (unif n) (fun σ => pathE σ ⊆ F) ≤
      9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) := by
  have hL : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hm : 2 ≤ n / 2 := by omega
  set G0 : Finset (Sym2 (Fin n)) := F.image Subtype.val
  refine (prob_unif_le _ (fun σ => ∀ j : Fin (n / 2), s(blk hL σ j 0, blk hL σ j 1) ∈ G0) ?_).trans ?_
  · intro σ hsub j
    have hj := j.2
    have hmem := hsub (pedge_mem σ (i := 2 * j.val) (by omega))
    refine mem_image.2 ⟨_, hmem, ?_⟩
    simp [pedge, edge, blk, pos]
  have hE := corE2 n (n / 2) hm hL G0
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac]
  refine hE.trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ hfac.le
  apply epsB_num n hn (G0.card : ℝ) (Nat.cast_nonneg _)
  have hG : G0.card ≤ F.card := card_image_le
  rw [card_edge] at hF
  have hc : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have : ((3 * F.card : ℕ) : ℝ) ≤ ((2 * n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hF.le
  push_cast at this
  have : (G0.card : ℝ) ≤ F.card := by exact_mod_cast hG
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-! ### `thm:main` -/

/-- The tests (i), (ii), (iv) of `thm:main` are the reduced tests `(eq:tests3)` for `K_n`. -/
theorem reducedTests_Kn (Φ : Circ (Edge n))
    (h1 : ∀ e, Φ.value (Circ.ind {e}) ≤ 1)
    (h2 : ∀ S : Finset (Fin n), S.card = 3 → Φ.value (Circ.ind (edgesIn S)) ≤ 2)
    (h4 : ∀ σ : Equiv.Perm (Fin n), (n : ℝ) - 1 ≤ Φ.value (Circ.ind (pathE σ))) (hn : 1 ≤ n) :
    Φ.ReducedTests (univ.image pathE) (triangles n) (n - 1) where
  card_basis B hB := by
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hB; exact card_pathE σ
  single := h1
  circuit Q hQ := by
    rw [card_of_mem_triangles hQ]
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hQ
    have := h2 S (mem_powersetCard.1 hS).2
    norm_num; linarith
  basis B hB := by
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hB
    rw [Nat.cast_sub hn]; simpa using h4 σ

theorem four_le_card_edge (hn : 4 ≤ n) : 4 ≤ Fintype.card (Edge n) := by
  rw [card_edge]
  have := Nat.choose_le_choose 2 hn
  simp [Nat.choose] at this ⊢; omega

/-- **`thm:main`** (in the strong form of `thm:three`: hypothesis (iii) is not needed).
Let `n ≥ 4` and let `Φ` be a scalar tropical circuit over the edge variables of `K_n` with
(i) `Φ(𝟙_{e}) ≤ 1` for every edge `e`, (ii) `Φ(𝟙_{E(S)}) ≤ 2` for every 3-set `S`, and
(iv) `Φ(𝟙_T) ≥ n - 1` for every Hamiltonian path `T` (`T = T_σ` for an arrangement `σ`).
Then `size₊(Φ) ≥ S(n) = (9/8)^{n/3} / (80 n^{1/4})`. -/
theorem thm_main (n : ℕ) (hn : 4 ≤ n) (Φ : Circ (Edge n))
    (h1 : ∀ e, Φ.value (Circ.ind {e}) ≤ 1)
    (h2 : ∀ S : Finset (Fin n), S.card = 3 → Φ.value (Circ.ind (edgesIn S)) ≤ 2)
    (h4 : ∀ σ : Equiv.Perm (Fin n), (n : ℝ) - 1 ≤ Φ.value (Circ.ind (pathE σ))) :
    Sn n ≤ Φ.sizePlus := by
  have hT := reducedTests_Kn Φ h1 h2 h4 (by omega)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hS : Sn n ≤ 1
  · have : 1 ≤ Φ.sizePlus :=
      Φ.one_le_sizePlus h1 (pathE 1) (pathE_nonempty 1 (by omega)) (by linarith [h4 1])
    exact hS.trans (by exact_mod_cast this)
  push Not at hS
  have hn144 : 144 ≤ n := by
    by_contra h
    exact absurd (Sn_le_one (n := n) (by omega) (by omega)) (not_le.2 hS)
  by_contra hs
  push Not at hs
  have hc := Circ.criterion (four_le_card_edge hn) (unif n) unif_nonneg pathE
    (10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3))
    (9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2))
    (fun p μ _ ha hb => epsKn_A (by omega) p μ (by convert ha) (by convert hb))
    (fun F hF => epsKn_B hn F hF) Φ (univ.image pathE) hT
  have hP : Circ.prob (unif n) (fun σ => pathE σ ∈ univ.image pathE) = 1 := by
    have : (fun σ : Equiv.Perm (Fin n) => pathE σ ∈ univ.image pathE) = fun _ => True := by
      funext σ; simp
    rw [this]; exact prob_unif_univ
  rw [hP, card_edge] at hc
  have := main_num n hn144 Φ.sizePlus hS hs
  linarith

/-- `thm:main` exactly as stated in the article (with the redundant hypothesis (iii)). -/
theorem thm_main_article (n : ℕ) (hn : 4 ≤ n) (Φ : Circ (Edge n))
    (h1 : ∀ e, Φ.value (Circ.ind {e}) ≤ 1)
    (h2 : ∀ S : Finset (Fin n), S.card = 3 → Φ.value (Circ.ind (edgesIn S)) ≤ 2)
    (_h3 : Φ.value (Circ.ind univ) ≤ (n : ℝ) - 1)
    (h4 : ∀ σ : Equiv.Perm (Fin n), (n : ℝ) - 1 ≤ Φ.value (Circ.ind (pathE σ))) :
    Sn n ≤ Φ.sizePlus :=
  thm_main n hn Φ h1 h2 h4

/-- The reduced tests for a subfamily `{T_σ : σ ∈ G}` of Hamiltonian paths. -/
theorem reducedTests_Kn_sub (Φ : Circ (Edge n)) (G : Finset (Equiv.Perm (Fin n)))
    (h1 : ∀ e, Φ.value (Circ.ind {e}) ≤ 1)
    (h2 : ∀ S : Finset (Fin n), S.card = 3 → Φ.value (Circ.ind (edgesIn S)) ≤ 2)
    (h4 : ∀ σ ∈ G, (n : ℝ) - 1 ≤ Φ.value (Circ.ind (pathE σ))) (hn : 1 ≤ n) :
    Φ.ReducedTests (G.image pathE) (triangles n) (n - 1) where
  card_basis B hB := by
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hB; exact card_pathE σ
  single := h1
  circuit Q hQ := by
    rw [card_of_mem_triangles hQ]
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hQ
    have := h2 S (mem_powersetCard.1 hS).2
    norm_num; linarith
  basis B hB := by
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hB
    rw [Nat.cast_sub hn]; simpa using h4 σ hσ

/-- **`cor:partial`** (with `thm:three`(b): hypothesis (iii) is not needed).  Let `n ≥ 4`,
`0 < δ ≤ 1`, and let `Φ` satisfy (i), (ii) of `thm:main` and `Φ(𝟙_{T_σ}) ≥ n - 1` for at least
`δ · n!` arrangements `σ` (equivalently, for at least `δ · n!/2` Hamiltonian paths, each path being
`T_σ` for exactly two `σ`).  Then `size₊(Φ) ≥ δ S(n)`. -/
theorem cor_partial (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (Φ : Circ (Edge n))
    (h1 : ∀ e, Φ.value (Circ.ind {e}) ≤ 1)
    (h2 : ∀ S : Finset (Fin n), S.card = 3 → Φ.value (Circ.ind (edgesIn S)) ≤ 2)
    (h4 : δ * n.factorial ≤
      ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (n : ℝ) - 1 ≤ Φ.value (Circ.ind (pathE σ)))).card : ℝ)) :
    δ * Sn n ≤ Φ.sizePlus := by
  classical
  set G := univ.filter (fun σ : Equiv.Perm (Fin n) => (n : ℝ) - 1 ≤ Φ.value (Circ.ind (pathE σ)))
  have hG : ∀ σ ∈ G, (n : ℝ) - 1 ≤ Φ.value (Circ.ind (pathE σ)) := fun σ hσ => (mem_filter.1 hσ).2
  have hT := reducedTests_Kn_sub Φ G h1 h2 hG (by omega)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hGne : G.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; rw [h, card_empty, Nat.cast_zero] at h4
    have := mul_pos hδ0 hfac; linarith
  have hs1 : 1 ≤ Φ.sizePlus := by
    obtain ⟨σ, hσ⟩ := hGne
    exact Φ.one_le_sizePlus h1 (pathE σ) (pathE_nonempty σ (by omega)) (by linarith [hG σ hσ])
  by_cases hS : δ * Sn n ≤ 1
  · exact hS.trans (by exact_mod_cast hs1)
  push Not at hS
  have hS1 : 1 < Sn n := by
    have : 0 ≤ Sn n := by unfold Sn; positivity
    nlinarith
  have hn144 : 144 ≤ n := by
    by_contra h
    exact absurd (Sn_le_one (n := n) (by omega) (by omega)) (not_le.2 hS1)
  by_contra hs
  push Not at hs
  have hc := Circ.criterion (four_le_card_edge hn) (unif n) unif_nonneg pathE
    (10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3))
    (9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2))
    (fun p μ _ ha hb => epsKn_A (by omega) p μ (by convert ha) (by convert hb))
    (fun F hF => epsKn_B hn F hF) Φ (G.image pathE) hT
  have hP : δ ≤ Circ.prob (unif n) (fun σ => pathE σ ∈ G.image pathE) := by
    unfold Circ.prob unif
    rw [sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ hfac]
    refine h4.trans ?_
    exact_mod_cast card_le_card (fun σ hσ => by
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      exact mem_image_of_mem _ hσ)
  rw [card_edge] at hc
  have := partial_num n hn144 Φ.sizePlus δ hδ1 hS hs
  linarith

end TropicalSpanningTrees.A

#print axioms TropicalSpanningTrees.A.Circ.subst
#print axioms TropicalSpanningTrees.A.Circ.exists_deriv
#print axioms TropicalSpanningTrees.A.Circ.lem_circuit'
#print axioms TropicalSpanningTrees.A.Circ.one_le_sizePlus
#print axioms TropicalSpanningTrees.A.epsKn_A
#print axioms TropicalSpanningTrees.A.epsKn_B
#print axioms TropicalSpanningTrees.A.thm_main
#print axioms TropicalSpanningTrees.A.thm_main_article
#print axioms TropicalSpanningTrees.A.cor_partial
