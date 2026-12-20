import MonotoneRealSat.J_fft
import MonotoneRealSat.J_closure
import MonotoneRealSat.J_sat

/-!
# Article J — `lem:template` : le gabarit 3-CNF du graphe de Reed–Solomon

Gabarit (§2) : clauses fixes `F` et une clause optionnelle `O(a,b)` par point `(a,b) ∈ K × K`.
Le motif de suppression `proj F O X` (`X ⊆ K × K` : points supprimés) supprime toute clause hors
gabarit, garde `F`, et supprime `O(p)` exactement quand `p ∈ X` : c'est la projection monotone.

Construction (preuve de `lem:template`) : variables libres = bits des coefficients de `P`
(`deg P < h`) ; portes XOR de la transformée additive (`eval_all`) donnant les bits de `P(a)` ;
découpage des `d = 3e` bits en trois groupes de `e` bits, arbres de préfixes de portes ET (au plus
`2^{e+1}` portes par groupe et par `a`) ; clause optionnelle `O(a,b) = ¬U ∨ ¬V ∨ ¬W` sur les trois
feuilles ; trois ancres forcées à `0` ; variables de remplissage forcées à `0`.
Résultat (`template`) : pour tout `n ≥ 3 + 3eh + S_fft + 3q·2^{e+1}`, un gabarit sur exactement `n`
variables dont le nombre de modèles pour le motif `X` est `#{P : Γ(P) ⊆ X}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace MonotoneRealSat

open Finset

noncomputable section

/-! ### Clauses from constraints on three distinct variables -/

section clauses

variable {n : ℕ}

/-- The strict clause `⋁_i [z_{w_i} = p_i]` on three distinct variables. -/
def mkC (w : Fin 3 → Fin n) (hw : Function.Injective w) (p : Fin 3 → Bool) : Clause3 n :=
  ⟨⟨univ.image w, by rw [card_image_of_injective _ hw]; simp⟩,
    fun v => p (Function.invFun w v.1)⟩

lemma sat_mkC (z : Fin n → Bool) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (p : Fin 3 → Bool) : Sat z (mkC w hw p) ↔ ∃ i, z (w i) = p i := by
  constructor
  · rintro ⟨⟨v, hv⟩, h⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    refine ⟨i, ?_⟩
    simpa [mkC, Function.leftInverse_invFun hw i] using h
  · rintro ⟨i, h⟩
    exact ⟨⟨w i, mem_image_of_mem _ (mem_univ _)⟩,
      by simpa [mkC, Function.leftInverse_invFun hw i] using h⟩

lemma vars_mkC (w : Fin 3 → Fin n) (hw : Function.Injective w) (p : Fin 3 → Bool) :
    (mkC w hw p).1.1 = univ.image w := rfl

/-- The clauses of a constraint `R` on the variables `w`: one clause per forbidden assignment. -/
def consCl (w : Fin 3 → Fin n) (hw : Function.Injective w) (R : (Fin 3 → Bool) → Prop)
    [DecidablePred R] : Finset (Clause3 n) :=
  (univ.filter (fun β => ¬ R β)).image (fun β => mkC w hw (fun i => !β i))

lemma sat_consCl (z : Fin n → Bool) (w : Fin 3 → Fin n) (hw : Function.Injective w)
    (R : (Fin 3 → Bool) → Prop) [DecidablePred R] :
    (∀ C ∈ consCl w hw R, Sat z C) ↔ R (z ∘ w) := by
  constructor
  · intro h; by_contra hR
    have := h _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hR⟩))
    rw [sat_mkC] at this
    obtain ⟨i, hi⟩ := this
    simp at hi
  · intro hR C hC
    obtain ⟨β, hβ, rfl⟩ := mem_image.mp hC
    rw [sat_mkC]; by_contra hne; push_neg at hne
    have : z ∘ w = β := funext fun i => by
      have := hne i; cases h1 : z (w i) <;> cases h2 : β i <;> simp_all
    exact (mem_filter.mp hβ).2 (this ▸ hR)

lemma vars_consCl (w : Fin 3 → Fin n) (hw : Function.Injective w) (R : (Fin 3 → Bool) → Prop)
    [DecidablePred R] : ∀ C ∈ consCl w hw R, C.1.1 = univ.image w := by
  intro C hC
  obtain ⟨β, -, rfl⟩ := mem_image.mp hC
  rfl

lemma inj3 {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- Patterns as sets of deleted clauses. -/
def toPat (D : Finset (Clause3 n)) : Clause3 n → Bool := fun C => decide (C ∈ D)

open Classical in
/-- The monotone projection of a template (`F` fixed, `O` optional): `X ⊆ E` deleted optional
packets give the deleted set of clauses. -/
def proj {E : Type} (F : Finset (Clause3 n)) (O : E → Clause3 n) (X : Finset E) :
    Finset (Clause3 n) :=
  univ.filter (fun C => C ∉ F ∧ ∀ p, O p = C → p ∈ X)

open Classical in
lemma isModel_proj {E : Type} (F : Finset (Clause3 n)) (O : E → Clause3 n) (X : Finset E)
    (z : Fin n → Bool) :
    IsModel (toPat (proj F O X)) z ↔ (∀ C ∈ F, Sat z C) ∧ ∀ p, p ∉ X → Sat z (O p) := by
  simp only [IsModel, toPat, proj, decide_eq_false_iff_not, mem_filter, mem_univ, true_and,
    not_and, not_forall]
  constructor
  · intro h
    exact ⟨fun C hC => h C (fun h' => absurd hC h'),
      fun p hp => h (O p) (fun _ => ⟨p, rfl, hp⟩)⟩
  · rintro ⟨h1, h2⟩ C hC
    by_cases hF : C ∈ F
    · exact h1 C hF
    · obtain ⟨p, rfl, hp⟩ := hC hF; exact h2 p hp

open Classical in
lemma proj_mono {E : Type} (F : Finset (Clause3 n)) (O : E → Clause3 n) :
    Monotone (proj F O) := by
  intro X Y hXY C
  simp only [proj, mem_filter, mem_univ, true_and]
  exact fun ⟨h1, h2⟩ => ⟨h1, fun p hp => hXY (h2 p hp)⟩

end clauses

/-! ### The template -/

section template

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
  {e : ℕ} (bs : Module.Basis (Fin (3 * e)) (ZMod 2) K) {h : ℕ}

/-- `P ↦ (P(a))_a` on coefficient vectors. -/
def Ev (h : ℕ) (c : Fin h → K) (a : K) : K := ∑ i : Fin h, c i * a ^ (i : ℕ)

/-- Value indicators: `(a, group, prefix of length ℓ+1 with its values)`. -/
abbrev Ind (K : Type) (e : ℕ) := K × Fin 3 × (Σ ℓ : Fin e, (Fin (ℓ + 1) → Bool))

/-- The `i`-th bit of the group `g` (`d = 3e` bits split into three groups of `e`). -/
def bitIdx (g : Fin 3) (i : Fin e) : Fin (3 * e) := finProdFinEquiv (g, i)

variable (I : Impl (Fin h × Fin (3 * e)) (K × Fin (3 * e)) (fun x => encV bs (Ev h (decV bs x))))
  (np : ℕ)

/-- Variables other than the anchors: inputs and XOR gates of the transform, indicators, padding. -/
abbrev TV := ((Fin h × Fin (3 * e)) ⊕ I.G) ⊕ (Ind K e ⊕ Fin np)

/-- A bound on the ranks of the transform. -/
def RI : ℕ := letI := I.fG; (univ : Finset ((Fin h × Fin (3 * e)) ⊕ I.G)).sup I.sys.rank + 1

lemma rank_lt_RI (v : (Fin h × Fin (3 * e)) ⊕ I.G) : I.sys.rank v < RI bs I := by
  letI := I.fG
  exact Nat.lt_succ_of_le (le_sup (f := I.sys.rank) (mem_univ v))

/-- The variable carrying the bit `i` of the group `g` of `P(a)`. -/
def bitVar (a : K) (g : Fin 3) (i : Fin e) : TV bs I np := .inl (I.out (a, bitIdx g i))

/-- Prefix trees of AND gates. -/
def indGate (a : K) (g : Fin 3) : (Σ ℓ : Fin e, (Fin (ℓ + 1) → Bool)) → GDef (TV bs I np)
  | ⟨⟨0, h0⟩, p⟩ => .bin (.and (p 0) (p 0)) (bitVar bs I np a g ⟨0, h0⟩) (bitVar bs I np a g ⟨0, h0⟩)
  | ⟨⟨m + 1, hm⟩, p⟩ => .bin (.and true (p (Fin.last _)))
      (.inr (.inl (a, g, ⟨⟨m, by omega⟩, fun i => p i.castSucc⟩))) (bitVar bs I np a g ⟨m + 1, hm⟩)

/-- Gates of the template. -/
def tgate : TV bs I np → GDef (TV bs I np)
  | .inl v => (I.sys.gate v).map Sum.inl
  | .inr (.inl (a, g, s)) => indGate bs I np a g s
  | .inr (.inr _) => .zero

/-- Ranks. -/
def trank : TV bs I np → ℕ
  | .inl v => I.sys.rank v
  | .inr (.inl (_, _, s)) => RI bs I + s.1
  | .inr (.inr _) => 0

lemma twf : ∀ v o x y, tgate bs I np v = .bin o x y →
    trank bs I np x < trank bs I np v ∧ trank bs I np y < trank bs I np v := by
  intro v o x y hv
  rcases v with v | ⟨a, g, ⟨⟨_ | m, hm⟩, p⟩⟩ | q
  · simp only [tgate] at hv
    cases hd : I.sys.gate v with
    | free => rw [hd] at hv; simp [GDef.map] at hv
    | zero => rw [hd] at hv; simp [GDef.map] at hv
    | bin o' a' b' =>
      rw [hd] at hv; simp only [GDef.map, GDef.bin.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact I.sys.wf _ _ _ _ hd
  · simp only [tgate, indGate, GDef.bin.injEq] at hv
    obtain ⟨-, rfl, rfl⟩ := hv
    have := rank_lt_RI bs I (I.out (a, bitIdx g ⟨0, hm⟩))
    simp only [trank, bitVar]; omega
  · simp only [tgate, indGate, GDef.bin.injEq] at hv
    obtain ⟨-, rfl, rfl⟩ := hv
    have := rank_lt_RI bs I (I.out (a, bitIdx g ⟨m + 1, hm⟩))
    simp only [trank, bitVar]; omega
  · simp [tgate] at hv

/-- The gate system of the template. -/
def tsys : GSys (TV bs I np) := ⟨tgate bs I np, trank bs I np, twf bs I np⟩

lemma tgate_free (v : TV bs I np) (hv : tgate bs I np v = .free) : ∃ p, v = .inl (.inl p) := by
  rcases v with (p | g) | ⟨a, g, ⟨⟨_ | m, hm⟩, p⟩⟩ | q
  · exact ⟨p, rfl⟩
  · exfalso; simp only [tgate] at hv
    exact GDef.map_ne_free _ _ (I.hg g) hv
  · simp [tgate, indGate] at hv
  · simp [tgate, indGate] at hv
  · simp [tgate] at hv

lemma tgate_ind_y (t : Ind K e) (o : BOp) (x y : TV bs I np)
    (hv : tgate bs I np (.inr (.inl t)) = .bin o x y) : ∃ q, y = .inl q := by
  obtain ⟨a, g, ⟨⟨_ | m, hm⟩, p⟩⟩ := t
  · simp only [tgate, indGate, GDef.bin.injEq] at hv
    exact ⟨_, hv.2.2.symm⟩
  · simp only [tgate, indGate, GDef.bin.injEq] at hv
    exact ⟨_, hv.2.2.symm⟩

section semantics

variable {bs I np}

lemma cons_inner {zV : TV bs I np → Bool} (hz : (tsys bs I np).Cons zV) :
    I.sys.Cons (zV ∘ Sum.inl) := by
  intro v
  have := hz (.inl v)
  simp only [tsys, tgate] at this
  exact (GDef.holds_map _ _ _ _).1 this

lemma cons_bits {zV : TV bs I np → Bool} (hz : (tsys bs I np).Cons zV) (a : K) (g : Fin 3)
    (i : Fin e) : zV (bitVar bs I np a g i) =
      enc bs (Ev h (decV bs (fun p => zV (.inl (.inl p)))) a) (bitIdx g i) :=
  I.correct _ (cons_inner hz) (a, bitIdx g i)

lemma cons_ind {zV : TV bs I np → Bool} (hz : (tsys bs I np).Cons zV) (a : K) (g : Fin 3) :
    ∀ m (hm : m < e) (p : Fin (m + 1) → Bool),
      zV (.inr (.inl (a, g, ⟨⟨m, hm⟩, p⟩))) =
        decide (∀ i : Fin (m + 1), zV (bitVar bs I np a g ⟨i, by omega⟩) = p i) := by
  intro m
  induction m with
  | zero =>
    intro hm p
    have := hz (.inr (.inl (a, g, ⟨⟨0, hm⟩, p⟩)))
    simp only [tsys, tgate, indGate, GDef.Holds, BOp.eval] at this
    rw [this]; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_self, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro hh i
      have hi : i = 0 := Fin.ext (by have := i.2; simp)
      subst hi; exact hh
    · intro hh; exact hh 0
  | succ m ih =>
    intro hm p
    have := hz (.inr (.inl (a, g, ⟨⟨m + 1, hm⟩, p⟩)))
    simp only [tsys, tgate, indGate, GDef.Holds, BOp.eval] at this
    rw [this, ih (by omega)]; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [Fin.forall_fin_succ' (P := fun i : Fin (m + 1 + 1) =>
      zV (bitVar bs I np a g ⟨i, by omega⟩) = p i)]
    rfl

end semantics

/-! #### Clauses -/

variable {n : ℕ} (E : Fin 3 ⊕ TV bs I np ≃ Fin n)

lemma Einj {a b : Fin 3 ⊕ TV bs I np} (hab : a ≠ b) : E a ≠ E b := fun h => hab (E.injective h)

/-- The anchors `a₀, a₁, a₂` are forced to `0`. -/
def anchorCl : Finset (Clause3 n) :=
  consCl ![E (.inl 0), E (.inl 1), E (.inl 2)]
    (inj3 (Einj bs I np E (by simp)) (Einj bs I np E (by simp)) (Einj bs I np E (by simp)))
    (fun b => b 0 = false ∧ b 1 = false ∧ b 2 = false)

lemma ne_of_rank {v x : TV bs I np} (h : trank bs I np x < trank bs I np v) :
    (Sum.inr v : Fin 3 ⊕ TV bs I np) ≠ .inr x := by
  intro e'; simp only [Sum.inr.injEq] at e'; subst e'; omega

open Classical in
/-- The clauses of the definition of the variable `v`. -/
def gateCl (v : TV bs I np) : Finset (Clause3 n) :=
  match hv : tgate bs I np v with
  | .free => ∅
  | .zero => consCl ![E (.inr v), E (.inl 0), E (.inl 1)]
      (inj3 (Einj bs I np E (by simp)) (Einj bs I np E (by simp)) (Einj bs I np E (by simp)))
      (fun b => b 0 = false ∨ b 1 = true ∨ b 2 = true)
  | .bin o x y =>
      if hxy : x = y then
        consCl ![E (.inr v), E (.inr x), E (.inl 0)]
          (inj3 (Einj bs I np E (ne_of_rank bs I np (twf bs I np v o x y hv).1))
            (Einj bs I np E (by simp)) (Einj bs I np E (by simp)))
          (fun b => b 2 = true ∨ b 0 = o.eval (b 1) (b 1))
      else
        consCl ![E (.inr v), E (.inr x), E (.inr y)]
          (inj3 (Einj bs I np E (ne_of_rank bs I np (twf bs I np v o x y hv).1))
            (Einj bs I np E (ne_of_rank bs I np (twf bs I np v o x y hv).2))
            (Einj bs I np E (by simpa using hxy)))
          (fun b => b 0 = o.eval (b 1) (b 2))

/-- The fixed clauses. -/
def fixedCl : Finset (Clause3 n) :=
  letI := I.fG; anchorCl bs I np E ∪ univ.biUnion (gateCl bs I np E)

lemma gateCl_sat (z : Fin n → Bool) (ha0 : z (E (.inl 0)) = false) (ha1 : z (E (.inl 1)) = false)
    (v : TV bs I np) :
    (∀ C ∈ gateCl bs I np E v, Sat z C) ↔ (tgate bs I np v).Holds (fun w => z (E (.inr w))) v := by
  unfold gateCl
  split
  · rename_i hv; rw [hv]; simp [GDef.Holds]
  · rename_i hv; rw [hv, sat_consCl]; simp [GDef.Holds, ha0, ha1]
  · rename_i o x y hv
    conv_rhs => rw [hv]
    by_cases hxy : x = y
    · rw [dif_pos hxy, sat_consCl]; subst hxy; simp [GDef.Holds, ha0]
    · rw [dif_neg hxy, sat_consCl]; simp [GDef.Holds]

lemma fixedCl_sat (z : Fin n → Bool) :
    (∀ C ∈ fixedCl bs I np E, Sat z C) ↔
      (z (E (.inl 0)) = false ∧ z (E (.inl 1)) = false ∧ z (E (.inl 2)) = false) ∧
        (tsys bs I np).Cons (fun w => z (E (.inr w))) := by
  have hA : (∀ C ∈ anchorCl bs I np E, Sat z C) ↔
      (z (E (.inl 0)) = false ∧ z (E (.inl 1)) = false ∧ z (E (.inl 2)) = false) := by
    rw [anchorCl, sat_consCl]; simp
  simp only [fixedCl, mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · intro hz
    have ha := hA.1 (fun C hC => hz C (Or.inl hC))
    refine ⟨ha, fun v => ?_⟩
    exact (gateCl_sat bs I np E z ha.1 ha.2.1 v).1 (fun C hC => hz C (Or.inr ⟨v, hC⟩))
  · rintro ⟨ha, hc⟩ C hC
    rcases hC with hC | ⟨v, hC⟩
    · exact hA.2 ha C hC
    · exact (gateCl_sat bs I np E z ha.1 ha.2.1 v).2 (hc v) C hC

/-! #### Optional clauses -/

/-- The leaf of the prefix tree of the group `g` of `P(a)` for the value `b`. -/
def leafVar (he : 0 < e) (a : K) (g : Fin 3) (b : K) : TV bs I np :=
  .inr (.inl (a, g, ⟨⟨e - 1, by omega⟩, fun i => enc bs b (bitIdx g ⟨i, by omega⟩)⟩))

lemma leafVar_g_inj (he : 0 < e) (a b : K) : Function.Injective (fun g => leafVar bs I np he a g b) := by
  intro g g' hg
  simp only [leafVar, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hg
  exact hg.2.1

lemma optInj (he : 0 < e) (p : K × K) :
    Function.Injective (fun g => E (.inr (leafVar bs I np he p.1 g p.2))) := by
  intro g g' hg
  have := E.injective hg
  simp only [Sum.inr.injEq] at this
  exact leafVar_g_inj bs I np he p.1 p.2 this

/-- The optional clause `O(a,b) = ¬U_{a,b₁} ∨ ¬V_{a,b₂} ∨ ¬W_{a,b₃}`, violated iff `P(a) = b`. -/
def optCl (he : 0 < e) (p : K × K) : Clause3 n :=
  mkC (fun g => E (.inr (leafVar bs I np he p.1 g p.2))) (optInj bs I np E he p) (fun _ => false)

lemma enc_inj (x y : K) (hxy : enc bs x = enc bs y) : x = y := by
  rw [← dec_enc bs x, ← dec_enc bs y, hxy]

lemma bits_ext (he : 0 < e) (u w : Fin (3 * e) → Bool) :
    (∀ g : Fin 3, ∀ i : Fin (e - 1 + 1), u (bitIdx g ⟨i, by omega⟩) = w (bitIdx g ⟨i, by omega⟩)) ↔
      u = w := by
  constructor
  · intro H; funext k
    obtain ⟨⟨g, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    have := H g ⟨i, by omega⟩
    simpa [bitIdx] using this
  · rintro rfl _ _; rfl

lemma optCl_sat (he : 0 < e) (z : Fin n → Bool)
    (hz : (tsys bs I np).Cons (fun w => z (E (.inr w)))) (p : K × K) :
    Sat z (optCl bs I np E he p) ↔
      Ev h (decV bs (fun q => z (E (.inr (.inl (.inl q)))))) p.1 ≠ p.2 := by
  rw [optCl, sat_mkC]
  set c := decV bs (fun q => z (E (.inr (.inl (.inl q)))))
  have hleaf : ∀ g, z (E (.inr (leafVar bs I np he p.1 g p.2))) =
      decide (∀ i : Fin (e - 1 + 1), enc bs (Ev h c p.1) (bitIdx g ⟨i, by omega⟩) =
        enc bs p.2 (bitIdx g ⟨i, by omega⟩)) := by
    intro g
    have := cons_ind hz p.1 g (e - 1) (by omega) (fun i => enc bs p.2 (bitIdx g ⟨i, by omega⟩))
    simp only [leafVar]
    rw [this]
    congr 1
    apply propext; apply forall_congr'; intro i
    rw [cons_bits hz]
  simp only [hleaf, decide_eq_false_iff_not]
  rw [← not_forall, bits_ext he]
  exact ⟨fun h1 h2 => h1 (by rw [h2]), fun h1 h2 => h1 (enc_inj bs _ _ h2)⟩

/-! #### Counting the models -/

/-- Values of the free variables for a coefficient vector `c`. -/
def xin (c : Fin h → K) : TV bs I np → Bool :=
  Sum.elim (Sum.elim (encV bs c) (fun _ => false)) (fun _ => false)

/-- The model associated with a coefficient vector. -/
def zOf (c : Fin h → K) (k : Fin n) : Bool :=
  Sum.elim (fun _ => false) ((tsys bs I np).ext (xin bs I np c)) (E.symm k)

lemma zOf_E (c : Fin h → K) (w : Fin 3 ⊕ TV bs I np) :
    zOf bs I np E c (E w) = Sum.elim (fun _ => false) ((tsys bs I np).ext (xin bs I np c)) w := by
  simp [zOf]

lemma tgate_input (q : Fin h × Fin (3 * e)) : tgate bs I np (.inl (.inl q)) = .free := by
  simp [tgate, I.hin q, GDef.map]

lemma graph_sub_iff (c : Fin h → K) (X : Finset (K × K)) :
    graph c ⊆ X ↔ ∀ a, (a, Ev h c a) ∈ X := by
  simp only [graph, image_subset_iff, mem_univ, true_implies]; rfl

open Classical in
/-- `lem:template`, the count: the models of the template for the pattern `X` are in bijection with
the polynomials `P ∈ 𝒫_h` whose graph is contained in `X`. -/
theorem count_models (he : 0 < e) (X : Finset (K × K)) :
    numModels (toPat (proj (fixedCl bs I np E) (optCl bs I np E he) X)) =
      (univ.filter (fun c : Fin h → K => graph c ⊆ X)).card := by
  unfold numModels
  have hmod : ∀ z, IsModel (toPat (proj (fixedCl bs I np E) (optCl bs I np E he) X)) z ↔
      ((z (E (.inl 0)) = false ∧ z (E (.inl 1)) = false ∧ z (E (.inl 2)) = false) ∧
        (tsys bs I np).Cons (fun w => z (E (.inr w)))) ∧
      ∀ p, p ∉ X → Sat z (optCl bs I np E he p) := by
    intro z; rw [isModel_proj, fixedCl_sat]
  let cz : (Fin n → Bool) → (Fin h → K) := fun z => decV bs (fun q => z (E (.inr (.inl (.inl q)))))
  have hc_zOf : ∀ c, cz (zOf bs I np E c) = c := by
    intro c
    simp only [cz, zOf_E, Sum.elim_inr]
    have : (fun q => (tsys bs I np).ext (xin bs I np c) (.inl (.inl q))) = encV bs c := by
      funext q; rw [GSys.ext_free _ _ _ (tgate_input bs I np q)]; rfl
    rw [this, decV_encV]
  apply card_nbij' cz (zOf bs I np E)
  · intro z hz
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, hmod] at hz ⊢
    rw [graph_sub_iff]
    intro a; by_contra ha
    have := (optCl_sat bs I np E he z hz.1.2 (a, Ev h (cz z) a)).1 (hz.2 _ ha)
    exact this rfl
  · intro c hc
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, hmod] at hc ⊢
    rw [graph_sub_iff] at hc
    have hcons : (tsys bs I np).Cons (fun w => zOf bs I np E c (E (.inr w))) := by
      simp only [zOf_E, Sum.elim_inr]; exact GSys.ext_cons _ _
    refine ⟨⟨by simp [zOf_E], hcons⟩, fun p hp => ?_⟩
    rw [optCl_sat bs I np E he _ hcons]
    have := hc_zOf c
    simp only [cz] at this
    rw [this]
    intro hEq; apply hp; simpa [hEq] using hc p.1
  · intro z hz
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, hmod] at hz
    funext k
    rw [← E.apply_symm_apply k, zOf_E]
    rcases E.symm k with i | v
    · simp only [Sum.elim_inl]
      fin_cases i
      · exact hz.1.1.1.symm
      · exact hz.1.1.2.1.symm
      · exact hz.1.1.2.2.symm
    · simp only [Sum.elim_inr]
      have := GSys.unique (tsys bs I np) (GSys.ext_cons _ (xin bs I np (cz z))) hz.1.2 ?_
      · exact congrFun this v
      · intro w hw
        obtain ⟨q, rfl⟩ := tgate_free bs I np w hw
        rw [GSys.ext_free _ _ _ hw]
        simp only [xin, Sum.elim_inl, cz]
        rw [show encV bs (decV bs (fun q => z (E (.inr (.inl (.inl q)))))) q =
          (encV bs (decV bs (fun q => z (E (.inr (.inl (.inl q))))))) q from rfl, encV_decV]
  · intro c _; exact hc_zOf c

/-! #### Distinctness of the clauses -/

/-- Indicator variables. -/
def IsInd (w : Fin 3 ⊕ TV bs I np) : Prop := ∃ t, w = .inr (.inr (.inl t))

lemma fixed_nonInd : ∀ C ∈ fixedCl bs I np E, ∃ w, ¬ IsInd bs I np w ∧ E w ∈ C.1.1 := by
  intro C hC
  simp only [fixedCl, mem_union, mem_biUnion, mem_univ, true_and] at hC
  rcases hC with hC | ⟨v, hC⟩
  · refine ⟨.inl 0, by simp [IsInd], ?_⟩
    rw [vars_consCl _ _ _ C hC]; exact mem_image_of_mem _ (mem_univ 0)
  · unfold gateCl at hC
    split at hC
    · simp at hC
    · refine ⟨.inl 0, by simp [IsInd], ?_⟩
      rw [vars_consCl _ _ _ C hC]; exact mem_image_of_mem _ (mem_univ 1)
    · rename_i o x y hv
      by_cases hxy : x = y
      · rw [dif_pos hxy] at hC
        refine ⟨.inl 0, by simp [IsInd], ?_⟩
        rw [vars_consCl _ _ _ C hC]; exact mem_image_of_mem _ (mem_univ 2)
      · rw [dif_neg hxy] at hC
        rw [vars_consCl _ _ _ C hC]
        by_cases hvI : ∃ t, v = .inr (.inl t)
        · obtain ⟨t, rfl⟩ := hvI
          obtain ⟨q, rfl⟩ := tgate_ind_y bs I np t o x y hv
          exact ⟨.inr (.inl q), by simp [IsInd], mem_image_of_mem _ (mem_univ 2)⟩
        · refine ⟨.inr v, ?_, mem_image_of_mem _ (mem_univ 0)⟩
          rintro ⟨t, ht⟩; exact hvI ⟨t, by simpa using ht⟩

lemma optCl_notMem (he : 0 < e) (p : K × K) : optCl bs I np E he p ∉ fixedCl bs I np E := by
  intro hp
  obtain ⟨w, hw, hwm⟩ := fixed_nonInd bs I np E _ hp
  rw [optCl, vars_mkC] at hwm
  obtain ⟨g, -, hg⟩ := mem_image.mp hwm
  have := E.injective hg
  exact hw ⟨_, by rw [← this]; rfl⟩

lemma optCl_inj (he : 0 < e) : Function.Injective (optCl bs I np E he) := by
  intro p p' hpp
  have hv := congrArg (fun C : Clause3 n => C.1.1) hpp
  simp only [optCl, vars_mkC] at hv
  have key : ∀ g : Fin 3, p.1 = p'.1 ∧ ∀ i : Fin (e - 1 + 1),
      enc bs p.2 (bitIdx g ⟨i, by omega⟩) = enc bs p'.2 (bitIdx g ⟨i, by omega⟩) := by
    intro g
    have hm : E (.inr (leafVar bs I np he p.1 g p.2)) ∈
        univ.image (fun g => E (.inr (leafVar bs I np he p'.1 g p'.2))) := by
      rw [← hv]; exact mem_image_of_mem _ (mem_univ g)
    obtain ⟨g', -, hg'⟩ := mem_image.mp hm
    have := E.injective hg'
    simp only [leafVar, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Sigma.mk.inj_iff,
      true_and] at this
    obtain ⟨h1, rfl, h3⟩ := this
    refine ⟨h1.symm, fun i => ?_⟩
    have := congrFun (eq_of_heq h3) i
    exact this.symm
  have h1 := (key 0).1
  have h2 : enc bs p.2 = enc bs p'.2 := (bits_ext he _ _).1 (fun g => (key g).2)
  exact Prod.ext h1 (enc_inj bs _ _ h2)

end template

lemma geom2 (e : ℕ) : ∑ ℓ ∈ range e, 2 ^ (ℓ + 1) + 2 = 2 ^ (e + 1) := by
  induction e with
  | zero => simp
  | succ e ih => rw [sum_range_succ, pow_succ 2 (e + 1)]; omega

lemma card_Ind (K : Type) [Fintype K] (e : ℕ) :
    Fintype.card (Ind K e) ≤ Fintype.card K * (3 * 2 ^ (e + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => 2 ^ (ℓ + 1)) e]
  have := geom2 e
  gcongr; omega

/-- **`lem:template`.** `K` a field of characteristic 2 with `2^{3e}` elements (given with an
`𝔽₂`-basis), `1 ≤ h ≤ |K|`. For every `n ≥ 3 + 3eh + S_fft + 3q·2^{e+1}`
(`S_fft = q·3e + ∑_{i<3e} q(i+1)·3e(6e+1)` gates for the additive transform, `q = |K|`), there is a
template on exactly `n` variables, with fixed clauses `F` and one optional clause `O(a,b)` per point
`(a,b) ∈ K × K` (pairwise distinct and distinct from the fixed ones), such that for every deletion
pattern `X ⊆ K × K` the number of models is `#{P ∈ 𝒫_h : Γ(P) ⊆ X}`. In particular graphs have
exactly one model (`h ≤ q`) and sets containing no graph have none.
(Article: at most `qd⁴ + 12q^{4/3} + qd + 3` variables; here the same orders of magnitude with
`d = 3e`, `q^{1/3} = 2^e`.) -/
theorem template {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Algebra (ZMod 2) K] {e : ℕ} (bs : Module.Basis (Fin (3 * e)) (ZMod 2) K) (he : 0 < e)
    (h : ℕ) (hh : h ≤ 2 ^ (3 * e)) (n : ℕ)
    (hn : 3 + (h * (3 * e) + (2 ^ (3 * e) * (3 * e) + ∑ i ∈ range (3 * e), lvlCost (3 * e) i)) +
      Fintype.card K * (3 * 2 ^ (e + 1)) ≤ n) :
    ∃ (F : Finset (Clause3 n)) (O : K × K → Clause3 n), Function.Injective O ∧ (∀ p, O p ∉ F) ∧
      ∀ X : Finset (K × K), numModels (toPat (proj F O X)) =
        (univ.filter (fun c : Fin h → K => graph c ⊆ X)).card := by
  obtain ⟨I, hI⟩ : Comp (fun x => encV bs (Ev h (decV bs x))) _ := eval_all bs h hh
  letI := I.fG
  have hInd := card_Ind K e
  set N0 := 3 + (h * (3 * e) + Fintype.card I.G) + Fintype.card (Ind K e)
  have hN0 : N0 ≤ n := by
    have : Fintype.card I.G ≤ 2 ^ (3 * e) * (3 * e) + ∑ i ∈ range (3 * e), lvlCost (3 * e) i := hI
    omega
  have hcard : Fintype.card (Fin 3 ⊕ TV bs I (n - N0)) = n := by
    have hp : Fintype.card (Fin h × Fin (3 * e)) = h * (3 * e) := by simp
    simp only [TV, Fintype.card_sum, hp, Fintype.card_fin]
    omega
  let E := Fintype.equivFinOfCardEq hcard
  exact ⟨fixedCl bs I (n - N0) E, optCl bs I (n - N0) E he, optCl_inj bs I (n - N0) E he,
    optCl_notMem bs I (n - N0) E he, count_models bs I (n - N0) E he⟩

end

end MonotoneRealSat
