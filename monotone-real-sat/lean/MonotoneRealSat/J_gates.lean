import Mathlib

/-!
# Article J — systèmes de portes booléennes et coût des circuits (outil pour `lem:template`)

Un *système de portes* sur un type de variables `V` : chaque variable est libre, forcée à `0`, ou
définie comme `o(x, y)` (XOR, ou ET de deux littéraux) à partir de variables de rang inférieur.
C'est exactement la forme des gabarits de l'article (§2, « anchors and gates ») : tout modèle est
déterminé par ses variables libres (`GSys.unique`), et toute valeur des variables libres se prolonge
(`GSys.ext`).

`Comp f S` : la fonction booléenne `f : (ι → Bool) → κ → Bool` est calculée par un système de portes
dont les variables libres sont exactement les entrées `ι` et qui a au plus `S` portes. Calcul :
projections (coût 0), composition et juxtaposition (coûts additionnés), applications
`𝔽₂`-linéaires (coût `|κ|(|ι|+1)`).
-/

namespace MonotoneRealSat

open Finset

/-- Binary operations: `xor`, and `and p q : (a, b) ↦ [a = p] ∧ [b = q]` (an AND of two literals). -/
inductive BOp | xor | and (p q : Bool)

/-- Value of a binary operation. -/
def BOp.eval : BOp → Bool → Bool → Bool
  | .xor, a, b => Bool.xor a b
  | .and p q, a, b => (a == p) && (b == q)

/-- Definition of a variable: free, forced to `0`, or a gate `o(x, y)` (`x = y` is allowed). -/
inductive GDef (V : Type*) | free | zero | bin (o : BOp) (x y : V)

/-- Transport of a definition along a map of variables. -/
def GDef.map {V W : Type*} (e : V → W) : GDef V → GDef W
  | .free => .free
  | .zero => .zero
  | .bin o x y => .bin o (e x) (e y)

/-- A system of gates on the variables `V`, with a rank function making it acyclic. -/
structure GSys (V : Type*) where
  gate : V → GDef V
  rank : V → ℕ
  wf : ∀ v o x y, gate v = .bin o x y → rank x < rank v ∧ rank y < rank v

/-- The constraint attached to the variable `v` holds under `z`. -/
def GDef.Holds {V : Type*} (z : V → Bool) (v : V) : GDef V → Prop
  | .free => True
  | .zero => z v = false
  | .bin o x y => z v = o.eval (z x) (z y)

lemma GDef.holds_map {V W : Type*} (e : V → W) (z : W → Bool) (v : V) (D : GDef V) :
    (D.map e).Holds z (e v) ↔ D.Holds (z ∘ e) v := by
  cases D <;> simp [GDef.map, GDef.Holds]

lemma GDef.map_ne_free {V W : Type*} (e : V → W) (D : GDef V) (h : D ≠ .free) :
    D.map e ≠ .free := by
  cases D <;> simp_all [GDef.map]

/-- `z` satisfies every constraint of the system. -/
def GSys.Cons {V : Type*} (S : GSys V) (z : V → Bool) : Prop := ∀ v, (S.gate v).Holds z v

/-- Every consistent assignment is determined by its free variables. -/
theorem GSys.unique {V : Type*} (S : GSys V) {z z' : V → Bool} (hz : S.Cons z) (hz' : S.Cons z')
    (hf : ∀ v, S.gate v = .free → z v = z' v) : z = z' := by
  funext v
  induction h : S.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have hv := hz v; have hv' := hz' v
    cases hg : S.gate v with
    | free => exact hf v hg
    | zero => rw [hg] at hv hv'; simp only [GDef.Holds] at hv hv'; rw [hv, hv']
    | bin o x y =>
      rw [hg] at hv hv'; simp only [GDef.Holds] at hv hv'
      obtain ⟨h1, h2⟩ := S.wf v o x y hg
      rw [hv, hv', ih _ (h ▸ h1) x rfl, ih _ (h ▸ h2) y rfl]

/-- Propagation: the consistent extension of the values `x` of the free variables. -/
noncomputable def GSys.ext {V : Type*} (S : GSys V) (x : V → Bool) (v : V) : Bool :=
  match h : S.gate v with
  | .free => x v
  | .zero => false
  | .bin o a b =>
      have := S.wf v o a b h
      o.eval (S.ext x a) (S.ext x b)
termination_by S.rank v
decreasing_by
  · exact this.1
  · exact this.2

lemma GSys.ext_eq {V : Type*} (S : GSys V) (x : V → Bool) (v : V) :
    S.ext x v = match S.gate v with
      | .free => x v
      | .zero => false
      | .bin o a b => o.eval (S.ext x a) (S.ext x b) := by
  rw [GSys.ext]; split <;> simp_all

theorem GSys.ext_cons {V : Type*} (S : GSys V) (x : V → Bool) : S.Cons (S.ext x) := by
  intro v
  have := S.ext_eq x v
  cases hg : S.gate v <;> simp_all [GDef.Holds]

theorem GSys.ext_free {V : Type*} (S : GSys V) (x : V → Bool) (v : V) (h : S.gate v = .free) :
    S.ext x v = x v := by
  rw [S.ext_eq, h]

/-! ### Implementations and cost -/

/-- An implementation of `f` by a gate system whose free variables are exactly the inputs `ι`. -/
structure Impl (ι κ : Type) (f : (ι → Bool) → κ → Bool) where
  G : Type
  fG : Fintype G
  sys : GSys (ι ⊕ G)
  out : κ → ι ⊕ G
  hin : ∀ i, sys.gate (.inl i) = .free
  hg : ∀ g, sys.gate (.inr g) ≠ .free
  correct : ∀ z, sys.Cons z → ∀ k, z (out k) = f (z ∘ .inl) k

/-- `f` is computed with at most `S` gates. -/
def Comp {ι κ : Type} (f : (ι → Bool) → κ → Bool) (S : ℕ) : Prop :=
  ∃ I : Impl ι κ f, @Fintype.card I.G I.fG ≤ S

lemma comp_congr {ι κ : Type} {f g : (ι → Bool) → κ → Bool} {S S' : ℕ} (h : Comp f S)
    (hfg : ∀ x k, f x k = g x k) (hS : S ≤ S') : Comp g S' := by
  obtain ⟨I, hI⟩ := h
  refine ⟨⟨I.G, I.fG, I.sys, I.out, I.hin, I.hg, fun z hz k => (I.correct z hz k).trans (hfg _ k)⟩, hI.trans hS⟩

/-- Projections cost nothing. -/
theorem comp_proj {ι κ : Type} (π : κ → ι) : Comp (fun x k => x (π k)) 0 := by
  refine ⟨⟨Empty, inferInstance, ⟨fun _ => .free, fun _ => 0, by intro v o x y h; cases h⟩, fun k => .inl (π k), fun _ => rfl, fun g => g.elim, fun z _ k => rfl⟩, by simp⟩

/-- One binary gate. -/
theorem comp_gate {ι : Type} (o : BOp) (a b : ι) :
    Comp (fun x (_ : Unit) => o.eval (x a) (x b)) 1 := by
  refine ⟨⟨Unit, inferInstance, ⟨fun v => Sum.elim (fun _ => .free) (fun _ => .bin o (.inl a) (.inl b)) v,
             fun v => Sum.elim (fun _ => 0) (fun _ => 1) v,
             by
               intro v o' x y h
               rcases v with v | v
               · simp at h
               · simp only [Sum.elim_inr, GDef.bin.injEq] at h
                 obtain ⟨-, rfl, rfl⟩ := h; simp⟩, fun _ => .inr (), fun _ => rfl, fun _ => by simp, fun z hz k => by have := hz (.inr ()); simpa [GDef.Holds] using this⟩, by simp⟩

/-- One gate forced to `0`. -/
theorem comp_zero {ι : Type} : Comp (fun (_ : ι → Bool) (_ : Unit) => false) 1 := by
  refine ⟨⟨Unit, inferInstance, ⟨fun v => Sum.elim (fun _ => .free) (fun _ => .zero) v,
             fun _ => 0,
             by
               intro v o' x y h
               rcases v with v | v <;> simp at h⟩, fun _ => .inr (), fun _ => rfl, fun _ => by simp, fun z hz k => by have := hz (.inr ()); simpa [GDef.Holds] using this⟩, by simp⟩

/-- Composition: the costs add up. -/
theorem comp_comp {ι κ μ : Type} [Fintype ι] [Fintype κ] {f : (ι → Bool) → κ → Bool}
    {g : (κ → Bool) → μ → Bool} {S₁ S₂ : ℕ} (hf : Comp f S₁) (hg : Comp g S₂) :
    Comp (fun x => g (f x)) (S₁ + S₂) := by
  classical
  obtain ⟨I₁, h₁⟩ := hf
  obtain ⟨I₂, h₂⟩ := hg
  let _ := I₁.fG; let _ := I₂.fG
  let e₁ : ι ⊕ I₁.G → ι ⊕ (I₁.G ⊕ I₂.G) := Sum.map id Sum.inl
  let e₂ : κ ⊕ I₂.G → ι ⊕ (I₁.G ⊕ I₂.G) := Sum.elim (fun k => e₁ (I₁.out k)) (fun g => .inr (.inr g))
  let R : ℕ := (univ : Finset (ι ⊕ I₁.G)).sup I₁.sys.rank + 1
  have hR : ∀ v, I₁.sys.rank v < R := fun v => Nat.lt_succ_of_le (le_sup (mem_univ v))
  let gate : ι ⊕ (I₁.G ⊕ I₂.G) → GDef (ι ⊕ (I₁.G ⊕ I₂.G)) := fun w => match w with
    | .inl _ => .free
    | .inr (.inl g) => (I₁.sys.gate (.inr g)).map e₁
    | .inr (.inr g) => (I₂.sys.gate (.inr g)).map e₂
  let rank : ι ⊕ (I₁.G ⊕ I₂.G) → ℕ := fun w => match w with
    | .inl i => I₁.sys.rank (.inl i)
    | .inr (.inl g) => I₁.sys.rank (.inr g)
    | .inr (.inr g) => R + I₂.sys.rank (.inr g)
  have hr₁ : ∀ v, rank (e₁ v) = I₁.sys.rank v := by intro v; rcases v with v | v <;> rfl
  have hr₂ : ∀ v g, I₂.sys.rank v < I₂.sys.rank (.inr g) → rank (e₂ v) < R + I₂.sys.rank (.inr g) := by
    intro v g h; rcases v with k | g'
    · show rank (e₁ (I₁.out k)) < _
      rw [hr₁]; have := hR (I₁.out k); omega
    · show R + I₂.sys.rank (.inr g') < _
      omega
  have wf : ∀ v o x y, gate v = .bin o x y → rank x < rank v ∧ rank y < rank v := by
    intro w o x y h
    rcases w with i | g | g
    · simp [gate] at h
    · simp only [gate] at h
      cases hd : I₁.sys.gate (.inr g) with
      | free => rw [hd] at h; simp [GDef.map] at h
      | zero => rw [hd] at h; simp [GDef.map] at h
      | bin o' a b =>
        rw [hd] at h; simp only [GDef.map, GDef.bin.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := I₁.sys.wf _ _ _ _ hd
        rw [hr₁, hr₁]; exact this
    · simp only [gate] at h
      cases hd : I₂.sys.gate (.inr g) with
      | free => rw [hd] at h; simp [GDef.map] at h
      | zero => rw [hd] at h; simp [GDef.map] at h
      | bin o' a b =>
        rw [hd] at h; simp only [GDef.map, GDef.bin.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := I₂.sys.wf _ _ _ _ hd
        exact ⟨hr₂ _ _ this.1, hr₂ _ _ this.2⟩
  have hcons : ∀ z, GSys.Cons ⟨gate, rank, wf⟩ z → I₁.sys.Cons (z ∘ e₁) ∧ I₂.sys.Cons (z ∘ e₂) := by
    intro z hz
    constructor
    · intro v; rcases v with i | g
      · rw [I₁.hin]; trivial
      · have := hz (.inr (.inl g))
        exact (GDef.holds_map e₁ z (.inr g) _).1 this
    · intro v; rcases v with k | g
      · rw [I₂.hin]; trivial
      · have := hz (.inr (.inr g))
        exact (GDef.holds_map e₂ z (.inr g) _).1 this
  refine ⟨⟨I₁.G ⊕ I₂.G, inferInstance, ⟨gate, rank, wf⟩, fun m => e₂ (I₂.out m), fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro w; rcases w with g | g
    · exact GDef.map_ne_free _ _ (I₁.hg g)
    · exact GDef.map_ne_free _ _ (I₂.hg g)
  · intro z hz m
    obtain ⟨c₁, c₂⟩ := hcons z hz
    have h2 := I₂.correct _ c₂ m
    have hcomp : (z ∘ e₂) ∘ Sum.inl = f (z ∘ Sum.inl) := funext fun k => I₁.correct _ c₁ k
    simp only [Function.comp_apply] at h2
    rw [h2, hcomp]
  · simp only [Fintype.card_sum]; omega

/-- Juxtaposition of a finite family of maps on the same inputs: the costs add up. -/
theorem comp_pi {ι J : Type} [Fintype J] {κ : J → Type} (f : ∀ j, (ι → Bool) → κ j → Bool)
    (S : J → ℕ) (hf : ∀ j, Comp (f j) (S j)) :
    Comp (fun x (p : Σ j, κ j) => f p.1 x p.2) (∑ j, S j) := by
  classical
  choose I hI using hf
  let _ : ∀ j, Fintype (I j).G := fun j => (I j).fG
  let e : ∀ j, ι ⊕ (I j).G → ι ⊕ (Σ j, (I j).G) := fun j => Sum.map id (fun g => ⟨j, g⟩)
  let gate : ι ⊕ (Σ j, (I j).G) → GDef (ι ⊕ (Σ j, (I j).G)) := fun w => match w with
    | .inl _ => .free
    | .inr ⟨j, g⟩ => ((I j).sys.gate (.inr g)).map (e j)
  let rank : ι ⊕ (Σ j, (I j).G) → ℕ := fun w => match w with
    | .inl _ => 0
    | .inr ⟨j, g⟩ => (I j).sys.rank (.inr g)
  have hr : ∀ j v g, (I j).sys.rank v < (I j).sys.rank (.inr g) →
      rank (e j v) < (I j).sys.rank (.inr g) := by
    intro j v g h; rcases v with i | g'
    · show 0 < _; omega
    · exact h
  have wf : ∀ v o x y, gate v = .bin o x y → rank x < rank v ∧ rank y < rank v := by
    intro w o x y h
    rcases w with i | ⟨j, g⟩
    · simp [gate] at h
    · simp only [gate] at h
      cases hd : (I j).sys.gate (.inr g) with
      | free => rw [hd] at h; simp [GDef.map] at h
      | zero => rw [hd] at h; simp [GDef.map] at h
      | bin o' a b =>
        rw [hd] at h; simp only [GDef.map, GDef.bin.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := (I j).sys.wf _ _ _ _ hd
        exact ⟨hr j _ _ this.1, hr j _ _ this.2⟩
  have hcons : ∀ z, GSys.Cons ⟨gate, rank, wf⟩ z → ∀ j, (I j).sys.Cons (z ∘ e j) := by
    intro z hz j v; rcases v with i | g
    · rw [(I j).hin]; trivial
    · have := hz (.inr ⟨j, g⟩)
      exact (GDef.holds_map (e j) z (.inr g) _).1 this
  refine ⟨⟨Σ j, (I j).G, inferInstance, ⟨gate, rank, wf⟩, fun p => e p.1 ((I p.1).out p.2), fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro w; rcases w with ⟨j, g⟩
    exact GDef.map_ne_free _ _ ((I j).hg g)
  · intro z hz p
    exact (I p.1).correct _ (hcons z hz p.1) p.2
  · simp only [Fintype.card_sigma]; exact sum_le_sum fun j _ => hI j

/-- Reindexing the outputs. -/
theorem comp_reindex {ι κ κ' : Type} {f : (ι → Bool) → κ → Bool} {S : ℕ} (hf : Comp f S)
    (e : κ' → κ) : Comp (fun x k' => f x (e k')) S := by
  obtain ⟨I, hI⟩ := hf
  exact ⟨⟨I.G, I.fG, I.sys, fun k' => I.out (e k'), I.hin, I.hg, fun z hz k' => I.correct z hz (e k')⟩, hI⟩

/-- Two maps side by side. -/
theorem comp_pair {ι κ₁ κ₂ : Type} {f₁ : (ι → Bool) → κ₁ → Bool} {f₂ : (ι → Bool) → κ₂ → Bool}
    {S₁ S₂ : ℕ} (h₁ : Comp f₁ S₁) (h₂ : Comp f₂ S₂) :
    Comp (fun x => Sum.elim (f₁ x) (f₂ x)) (S₁ + S₂) := by
  classical
  let κ : Bool → Type := fun b => if b then κ₁ else κ₂
  have key := comp_pi (κ := κ) (fun b => match b with
      | true => fun x k => f₁ x (cast (by simp [κ]) k)
      | false => fun x k => f₂ x (cast (by simp [κ]) k))
    (fun b => if b then S₁ else S₂) (by
      intro b; cases b
      · exact comp_reindex h₂ _
      · exact comp_reindex h₁ _)
  have := comp_reindex key (fun k : κ₁ ⊕ κ₂ => Sum.elim (fun k₁ => (⟨true, cast (by simp [κ]) k₁⟩ :
      Σ b, κ b)) (fun k₂ => ⟨false, cast (by simp [κ]) k₂⟩) k)
  refine comp_congr this ?_ (by simp)
  intro x k; rcases k with k | k <;> simp

/-! ### Linear maps over `𝔽₂` -/

/-- `Bool → ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `ZMod 2 → Bool`. -/
def zb (z : ZMod 2) : Bool := decide (z = 1)

@[simp] lemma toZ_zb (z : ZMod 2) : toZ (zb z) = z := by
  fin_cases z <;> rfl

@[simp] lemma zb_toZ (b : Bool) : zb (toZ b) = b := by cases b <;> decide

lemma zb_add (a b : ZMod 2) : zb (a + b) = Bool.xor (zb a) (zb b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- An `𝔽₂`-sum of inputs over a nonempty set costs `|T| - 1` XOR gates. -/
theorem comp_xorsum {ι : Type} [Fintype ι] (T : Finset ι) (hT : T.Nonempty) :
    Comp (fun x (_ : Unit) => zb (∑ i ∈ T, toZ (x i))) (T.card - 1) := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine comp_congr (comp_proj (fun _ : Unit => a)) ?_ (by simp)
    intro x _; simp
  | cons a T ha hT ih =>
    have hp := comp_pair (comp_proj (ι := ι) (fun _ : Unit => a)) ih
    have hg := comp_gate (ι := Unit ⊕ Unit) .xor (.inl ()) (.inr ())
    have hc := comp_comp hp hg
    refine comp_congr hc ?_ ?_
    · intro x _; simp only [BOp.eval, Sum.elim_inl, Sum.elim_inr]
      rw [sum_cons, zb_add, zb_toZ]
    · rw [card_cons]; have := hT.card_pos; omega

/-- An `𝔽₂`-linear map with `|κ|` outputs and `|ι|` inputs costs at most `|κ|(|ι| + 1)`. -/
theorem comp_linear {ι κ : Type} [Fintype ι] [Fintype κ] (f : (ι → Bool) → κ → Bool)
    (A : κ → ι → ZMod 2) (hf : ∀ x k, toZ (f x k) = ∑ i, A k i * toZ (x i)) :
    Comp f (Fintype.card κ * (Fintype.card ι + 1)) := by
  classical
  have hk : ∀ k : κ, Comp (fun x (_ : Unit) => f x k) (Fintype.card ι + 1) := by
    intro k
    set T := univ.filter (fun i => A k i ≠ 0)
    have hfT : ∀ x, f x k = zb (∑ i ∈ T, toZ (x i)) := by
      intro x
      rw [← zb_toZ (f x k), hf x k, sum_filter]
      congr 1; apply sum_congr rfl; intro i _
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have := this (A k i)
      rcases this with h | h <;> simp [h]
    rcases T.eq_empty_or_nonempty with he | hne
    · refine comp_congr comp_zero ?_ (by omega)
      intro x _; rw [hfT, he]; simp [zb]
    · refine comp_congr (comp_xorsum T hne) (fun x _ => (hfT x).symm) ?_
      have : T.card ≤ Fintype.card ι := card_le_univ T
      omega
  have := comp_pi (κ := fun _ : κ => Unit) (fun k x _ => f x k) _ hk
  refine comp_congr (comp_reindex this (fun k => ⟨k, ()⟩)) (fun x k => rfl) ?_
  simp

end MonotoneRealSat
