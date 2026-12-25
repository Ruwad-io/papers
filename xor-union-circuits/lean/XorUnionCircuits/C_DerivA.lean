import XorUnionCircuits.C_Elim

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Finset

namespace XorUnionCircuits

namespace Elim

namespace CircA

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] (C : CircA V)

/-- Derivations for circuits with arbitrary leaves and unary affine nodes (`sec:deriv`, `sec:elim`). -/
inductive Deriv : ℕ → Type _
  | leaf {g : ℕ} {L : Finset V} (h : C.gate g = .leaf L) (a : V) (ha : a ∈ L) : Deriv g
  | unionL {g i j : ℕ} (h : C.gate g = .union i j) (d : Deriv i) : Deriv g
  | unionR {g i j : ℕ} (h : C.gate g = .union i j) (d : Deriv j) : Deriv g
  | sum {g i j : ℕ} (h : C.gate g = .sum i j) (d₁ : Deriv i) (d₂ : Deriv j) : Deriv g
  | aff {g i : ℕ} {A : V →ₗ[ZMod 2] V} {b : V} (h : C.gate g = .aff A b i) (d : Deriv i) : Deriv g

variable {C}

def Deriv.val : {g : ℕ} → C.Deriv g → V
  | _, .leaf _ a _ => a
  | _, .unionL _ d => d.val
  | _, .unionR _ d => d.val
  | _, .sum _ d₁ d₂ => d₁.val + d₂.val
  | _, .aff (A := A) (b := b) _ d => A d.val + b

/-- **`lem:deriv`(a)** (arbitrary leaves, and unary nodes as in `sec:elim`). -/
theorem deriv_S : ∀ g < C.size, ∀ x : V, x ∈ C.S g ↔ ∃ d : C.Deriv g, d.val = x := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg x
  rcases hgate : C.gate g with ⟨L⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨A, b, i⟩
  · rw [C.S_leaf hgate]
    constructor
    · intro hx; exact ⟨.leaf hgate x hx, rfl⟩
    · rintro ⟨d, rfl⟩
      cases d with
      | leaf h a ha => rw [hgate] at h; cases h; exact ha
      | unionL h _ => rw [hgate] at h; cases h
      | unionR h _ => rw [hgate] at h; cases h
      | sum h _ _ => rw [hgate] at h; cases h
      | aff h _ => rw [hgate] at h; cases h
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    have hj := C.acyc g hg j (by simp [hgate, GateA.inputs])
    rw [C.S_union hg hgate, mem_union, ih i hi (by omega), ih j hj (by omega)]
    constructor
    · rintro (⟨d, rfl⟩ | ⟨d, rfl⟩)
      · exact ⟨.unionL hgate d, rfl⟩
      · exact ⟨.unionR hgate d, rfl⟩
    · rintro ⟨d, rfl⟩
      cases d with
      | leaf h _ _ => rw [hgate] at h; cases h
      | unionL h d => rw [hgate] at h; cases h; exact Or.inl ⟨d, rfl⟩
      | unionR h d => rw [hgate] at h; cases h; exact Or.inr ⟨d, rfl⟩
      | sum h _ _ => rw [hgate] at h; cases h
      | aff h _ => rw [hgate] at h; cases h
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    have hj := C.acyc g hg j (by simp [hgate, GateA.inputs])
    rw [C.S_sum hg hgate, mem_image₂]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨d₁, rfl⟩ := (ih i hi (by omega) a).1 ha
      obtain ⟨d₂, rfl⟩ := (ih j hj (by omega) b).1 hb
      exact ⟨.sum hgate d₁ d₂, rfl⟩
    · rintro ⟨d, rfl⟩
      cases d with
      | leaf h _ _ => rw [hgate] at h; cases h
      | unionL h _ => rw [hgate] at h; cases h
      | unionR h _ => rw [hgate] at h; cases h
      | sum h d₁ d₂ =>
          rw [hgate] at h; cases h
          exact ⟨_, (ih i hi (by omega) _).2 ⟨d₁, rfl⟩, _, (ih j hj (by omega) _).2 ⟨d₂, rfl⟩, rfl⟩
      | aff h _ => rw [hgate] at h; cases h
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    rw [C.S_aff hg hgate, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨d, rfl⟩ := (ih i hi (by omega) a).1 ha
      exact ⟨.aff hgate d, rfl⟩
    · rintro ⟨d, rfl⟩
      cases d with
      | leaf h _ _ => rw [hgate] at h; cases h
      | unionL h _ => rw [hgate] at h; cases h
      | unionR h _ => rw [hgate] at h; cases h
      | sum h _ _ => rw [hgate] at h; cases h
      | aff h d =>
          rw [hgate] at h; cases h
          exact ⟨_, (ih i hi (by omega) _).2 ⟨d, rfl⟩, rfl⟩

/-- Occurrences (positions) of node `f` in a derivation. -/
inductive Pos : {g : ℕ} → C.Deriv g → ℕ → Type _
  | root {g : ℕ} (d : C.Deriv g) : Pos d g
  | inUL {g i j f : ℕ} {h : C.gate g = .union i j} {d : C.Deriv i} (p : Pos d f) : Pos (.unionL h d) f
  | inUR {g i j f : ℕ} {h : C.gate g = .union i j} {d : C.Deriv j} (p : Pos d f) : Pos (.unionR h d) f
  | inS1 {g i j f : ℕ} {h : C.gate g = .sum i j} {d₁ : C.Deriv i} {d₂ : C.Deriv j} (p : Pos d₁ f) :
      Pos (.sum h d₁ d₂) f
  | inS2 {g i j f : ℕ} {h : C.gate g = .sum i j} {d₁ : C.Deriv i} {d₂ : C.Deriv j} (p : Pos d₂ f) :
      Pos (.sum h d₁ d₂) f
  | inA {g i f : ℕ} {A : V →ₗ[ZMod 2] V} {b : V} {h : C.gate g = .aff A b i} {d : C.Deriv i} (p : Pos d f) :
      Pos (.aff h d) f

def Pos.sub : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → Pos d f → C.Deriv f
  | _, _, _, .root d => d
  | _, _, _, .inUL p => p.sub
  | _, _, _, .inUR p => p.sub
  | _, _, _, .inS1 p => p.sub
  | _, _, _, .inS2 p => p.sub
  | _, _, _, .inA p => p.sub

def Pos.replace : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → Pos d f → C.Deriv f → C.Deriv g
  | _, _, _, .root _, e => e
  | _, _, _, .inUL (h := h) p, e => .unionL h (p.replace e)
  | _, _, _, .inUR (h := h) p, e => .unionR h (p.replace e)
  | _, _, _, .inS1 (h := h) (d₂ := d₂) p, e => .sum h (p.replace e) d₂
  | _, _, _, .inS2 (h := h) (d₁ := d₁) p, e => .sum h d₁ (p.replace e)
  | _, _, _, .inA (h := h) p, e => .aff h (p.replace e)

/-- `Λ_o`: the composition of the linear parts of the unary nodes strictly above the position. -/
def Pos.lin : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → Pos d f → (V →ₗ[ZMod 2] V)
  | _, _, _, .root _ => LinearMap.id
  | _, _, _, .inUL p => p.lin
  | _, _, _, .inUR p => p.lin
  | _, _, _, .inS1 p => p.lin
  | _, _, _, .inS2 p => p.lin
  | _, _, _, .inA (A := A) p => A ∘ₗ p.lin

/-- The word `c_o` of `lem:linctx`. -/
def Pos.cst : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → Pos d f → V
  | _, _, _, .root _ => 0
  | _, _, _, .inUL p => p.cst
  | _, _, _, .inUR p => p.cst
  | _, _, _, .inS1 (d₂ := d₂) p => p.cst + d₂.val
  | _, _, _, .inS2 (d₁ := d₁) p => d₁.val + p.cst
  | _, _, _, .inA (A := A) (b := b) p => A p.cst + b

/-- **`lem:linctx`.** Replacing the subtree at an occurrence `o` of `f` by any derivation `D''` of `f` gives a
derivation of `g` with value `Λ_o(val D'') + c_o`, where `c_o` does not depend on `D''`. -/
theorem Pos.val_replace : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f) (e : C.Deriv f),
    (p.replace e).val = p.lin e.val + p.cst
  | _, _, _, .root _, e => by simp [replace, lin, cst]
  | _, _, _, .inUL p, e => by simp only [replace, lin, cst, Deriv.val]; exact p.val_replace e
  | _, _, _, .inUR p, e => by simp only [replace, lin, cst, Deriv.val]; exact p.val_replace e
  | _, _, _, .inS1 p, e => by
      simp only [replace, lin, cst, Deriv.val]; rw [p.val_replace e]; abel
  | _, _, _, .inS2 p, e => by
      simp only [replace, lin, cst, Deriv.val]; rw [p.val_replace e]; abel
  | _, _, _, .inA p, e => by
      simp only [replace, lin, cst, Deriv.val]; rw [p.val_replace e, map_add, LinearMap.comp_apply]; abel

theorem Pos.val_self : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f), d.val = p.lin p.sub.val + p.cst
  | _, _, _, .root _ => by simp [lin, cst, sub]
  | _, _, _, .inUL p => by simp only [lin, cst, sub, Deriv.val]; exact p.val_self
  | _, _, _, .inUR p => by simp only [lin, cst, sub, Deriv.val]; exact p.val_self
  | _, _, _, .inS1 p => by simp only [lin, cst, sub, Deriv.val]; rw [p.val_self]; abel
  | _, _, _, .inS2 p => by simp only [lin, cst, sub, Deriv.val]; rw [p.val_self]; abel
  | _, _, _, .inA p => by
      simp only [lin, cst, sub, Deriv.val]; rw [p.val_self, map_add, LinearMap.comp_apply]; abel

def Pos.lift : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → (p : Pos d f) → {e : C.Deriv f} → {f' : ℕ} →
    Pos e f' → Pos (p.replace e) f'
  | _, _, _, .root _, _, _, q => q
  | _, _, _, .inUL p, _, _, q => .inUL (p.lift q)
  | _, _, _, .inUR p, _, _, q => .inUR (p.lift q)
  | _, _, _, .inS1 p, _, _, q => .inS1 (p.lift q)
  | _, _, _, .inS2 p, _, _, q => .inS2 (p.lift q)
  | _, _, _, .inA p, _, _, q => .inA (p.lift q)

theorem Pos.sub_lift : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f) {e : C.Deriv f} {f' : ℕ}
    (q : Pos e f'), (p.lift q).sub = q.sub
  | _, _, _, .root _, _, _, _ => rfl
  | _, _, _, .inUL p, _, _, q => p.sub_lift q
  | _, _, _, .inUR p, _, _, q => p.sub_lift q
  | _, _, _, .inS1 p, _, _, q => p.sub_lift q
  | _, _, _, .inS2 p, _, _, q => p.sub_lift q
  | _, _, _, .inA p, _, _, q => p.sub_lift q

theorem Pos.lin_lift : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f) {e : C.Deriv f} {f' : ℕ}
    (q : Pos e f'), (p.lift q).lin = p.lin ∘ₗ q.lin
  | _, _, _, .root _, _, _, q => (LinearMap.id_comp q.lin).symm
  | _, _, _, .inUL p, _, _, q => p.lin_lift q
  | _, _, _, .inUR p, _, _, q => p.lin_lift q
  | _, _, _, .inS1 p, _, _, q => p.lin_lift q
  | _, _, _, .inS2 p, _, _, q => p.lin_lift q
  | _, _, _, .inA (A := A) p, _, _, q => by
      simp only [lift, lin]; rw [p.lin_lift q, LinearMap.comp_assoc]

theorem Pos.lt : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (_ : Pos d f), g < C.size → f < C.size
  | _, _, _, .root _, hg => hg
  | g, _, _, .inUL (i := i) (h := h) p, hg => p.lt (lt_trans (C.acyc g hg i (by simp [h, GateA.inputs])) hg)
  | g, _, _, .inUR (j := j) (h := h) p, hg => p.lt (lt_trans (C.acyc g hg j (by simp [h, GateA.inputs])) hg)
  | g, _, _, .inS1 (i := i) (h := h) p, hg => p.lt (lt_trans (C.acyc g hg i (by simp [h, GateA.inputs])) hg)
  | g, _, _, .inS2 (j := j) (h := h) p, hg => p.lt (lt_trans (C.acyc g hg j (by simp [h, GateA.inputs])) hg)
  | g, _, _, .inA (i := i) (h := h) p, hg => p.lt (lt_trans (C.acyc g hg i (by simp [h, GateA.inputs])) hg)

variable (C)

/-- `𝓛_g`: the maps `Λ_o` over all derivations of the output and all occurrences `o` of `g`. -/
def Lset (g : ℕ) : Set (V →ₗ[ZMod 2] V) := {Λ | ∃ d : C.Deriv C.out, ∃ p : Pos d g, Λ = p.lin}

variable {C}

/-- `(eq:ctx)`: for `Λ ∈ 𝓛_g` there is `c` with `Λ(S_g) ⊕ c ⊆ S_out`. -/
theorem eq_ctx {g : ℕ} {Λ : V →ₗ[ZMod 2] V} (hΛ : Λ ∈ C.Lset g) :
    ∃ c, ∀ x ∈ C.S g, Λ x + c ∈ C.produces := by
  obtain ⟨d, p, rfl⟩ := hΛ
  refine ⟨p.cst, fun x hx => ?_⟩
  obtain ⟨e, rfl⟩ := (deriv_S g (p.lt C.out_lt) x).1 hx
  rw [← p.val_replace e]
  exact (deriv_S C.out C.out_lt _).2 ⟨_, rfl⟩

/-- **`lem:children`.** Let `Λ ∈ 𝓛_g`. If `g` is a `∪`-node, `Λ ∈ 𝓛_{gᵢ}` for each input with `S_{gᵢ} ≠ ∅`;
if `g` is a `⊕`-node, `S_{g₁}, S_{g₂} ≠ ∅` and `Λ ∈ 𝓛_{g₁} ∩ 𝓛_{g₂}`; if `g` is unary with map `x ↦ Ax + b`,
then `Λ A ∈ 𝓛_{g₁}`. -/
theorem children {g : ℕ} {Λ : V →ₗ[ZMod 2] V} (hΛ : Λ ∈ C.Lset g) :
    (∀ i j, C.gate g = .union i j → ((C.S i).Nonempty → Λ ∈ C.Lset i) ∧ ((C.S j).Nonempty → Λ ∈ C.Lset j)) ∧
    (∀ i j, C.gate g = .sum i j → (C.S i).Nonempty ∧ (C.S j).Nonempty ∧ Λ ∈ C.Lset i ∧ Λ ∈ C.Lset j) ∧
    (∀ i A b, C.gate g = .aff A b i → Λ ∘ₗ A ∈ C.Lset i) := by
  obtain ⟨d, p, rfl⟩ := hΛ
  have hg : g < C.size := p.lt C.out_lt
  refine ⟨fun i j hgate => ⟨fun hi => ?_, fun hj => ?_⟩, fun i j hgate => ?_, fun i A b hgate => ?_⟩
  · have hil := C.acyc g hg i (by simp [hgate, GateA.inputs])
    obtain ⟨x, hx⟩ := hi
    obtain ⟨e, -⟩ := (deriv_S i (by omega) x).1 hx
    refine ⟨p.replace (.unionL hgate e), p.lift (.inUL (.root e)), ?_⟩
    rw [Pos.lin_lift]; simp [Pos.lin]
  · have hjl := C.acyc g hg j (by simp [hgate, GateA.inputs])
    obtain ⟨x, hx⟩ := hj
    obtain ⟨e, -⟩ := (deriv_S j (by omega) x).1 hx
    refine ⟨p.replace (.unionR hgate e), p.lift (.inUR (.root e)), ?_⟩
    rw [Pos.lin_lift]; simp [Pos.lin]
  · have hil := C.acyc g hg i (by simp [hgate, GateA.inputs])
    have hjl := C.acyc g hg j (by simp [hgate, GateA.inputs])
    obtain ⟨x, hx⟩ : (C.S g).Nonempty := ⟨_, (deriv_S g hg _).2 ⟨p.sub, rfl⟩⟩
    rw [C.S_sum hg hgate] at hx
    obtain ⟨a, ha, b', hb', -⟩ := mem_image₂.1 hx
    obtain ⟨e₁, -⟩ := (deriv_S i (by omega) a).1 ha
    obtain ⟨e₂, -⟩ := (deriv_S j (by omega) b').1 hb'
    refine ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨p.replace (.sum hgate e₁ e₂), p.lift (.inS1 (.root e₁)), ?_⟩,
      ⟨p.replace (.sum hgate e₁ e₂), p.lift (.inS2 (.root e₂)), ?_⟩⟩
    · rw [Pos.lin_lift]; simp [Pos.lin]
    · rw [Pos.lin_lift]; simp [Pos.lin]
  · have hil := C.acyc g hg i (by simp [hgate, GateA.inputs])
    obtain ⟨x, hx⟩ : (C.S g).Nonempty := ⟨_, (deriv_S g hg _).2 ⟨p.sub, rfl⟩⟩
    rw [C.S_aff hg hgate] at hx
    obtain ⟨a, ha, -⟩ := mem_image.1 hx
    obtain ⟨e, -⟩ := (deriv_S i (by omega) a).1 ha
    refine ⟨p.replace (.aff hgate e), p.lift (.inA (.root e)), ?_⟩
    rw [Pos.lin_lift]; simp [Pos.lin]

/-! ### `lem:deriv`(b) and `lem:context` for circuits with arbitrary leaves (no unary node) -/

/-- The circuit has no unary node (a circuit of `def:circuit` whose leaves are arbitrary sets). -/
def NoAff (C : CircA V) : Prop := ∀ k A b i, C.gate k ≠ .aff A b i

theorem Pos.lin_noAff (hC : NoAff C) : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f), p.lin = LinearMap.id
  | _, _, _, .root _ => rfl
  | _, _, _, .inUL p => p.lin_noAff hC
  | _, _, _, .inUR p => p.lin_noAff hC
  | _, _, _, .inS1 p => p.lin_noAff hC
  | _, _, _, .inS2 p => p.lin_noAff hC
  | _, _, _, .inA (h := h) _ => absurd h (hC _ _ _ _)

/-- **`lem:deriv`(b)**, arbitrary leaves: the value after replacement is `val D + val D_o + val D''`. -/
theorem Pos.val_replace' (hC : NoAff C) {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f) (e : C.Deriv f) :
    (p.replace e).val = d.val + p.sub.val + e.val := by
  rw [p.val_replace e, p.val_self (d := d), p.lin_noAff hC]
  simp only [LinearMap.id_apply]
  rw [show p.sub.val + p.cst + p.sub.val + e.val = e.val + p.cst + (p.sub.val + p.sub.val) by abel,
    zmod2_add_self, add_zero]

variable (C)

/-- `def:context`, arbitrary leaves. -/
def ctx (f : ℕ) : Set V := {c | ∃ d : C.Deriv C.out, ∃ p : Pos d f, c = d.val + p.sub.val}

/-- `Φ[f ↦ ∅]`. -/
def kill (f : ℕ) : CircA V where
  size := C.size
  gate := fun k => if k = f then .leaf ∅ else C.gate k
  out := C.out
  out_lt := C.out_lt
  acyc := by
    intro k hk i hi
    by_cases hkf : k = f
    · simp [hkf, GateA.inputs] at hi
    · simp only [hkf, ite_false] at hi; exact C.acyc k hk i hi

variable {C}

theorem kill_gate {f k : ℕ} (h : k ≠ f) : (C.kill f).gate k = C.gate k := by simp [kill, h]

/-- A derivation without occurrence of `f` is a derivation of `Φ[f ↦ ∅]`. -/
theorem val_mem_kill (f : ℕ) : ∀ {g : ℕ} (d : C.Deriv g), g < C.size → IsEmpty (Pos d f) →
    d.val ∈ (C.kill f).S g := by
  intro g d
  induction d with
  | @leaf g L h a ha =>
      intro hg hE
      have hgf : g ≠ f := fun e => hE.false (e ▸ .root _)
      rw [(C.kill f).S_leaf ((kill_gate hgf).trans h)]; exact ha
  | @unionL g i j h d ih =>
      intro hg hE
      have hgf : g ≠ f := fun e => hE.false (e ▸ .root _)
      have hi := C.acyc g hg i (by simp [h, GateA.inputs])
      rw [(C.kill f).S_union hg ((kill_gate hgf).trans h)]
      exact mem_union_left _ (ih (by omega) ⟨fun q => hE.false (.inUL q)⟩)
  | @unionR g i j h d ih =>
      intro hg hE
      have hgf : g ≠ f := fun e => hE.false (e ▸ .root _)
      have hj := C.acyc g hg j (by simp [h, GateA.inputs])
      rw [(C.kill f).S_union hg ((kill_gate hgf).trans h)]
      exact mem_union_right _ (ih (by omega) ⟨fun q => hE.false (.inUR q)⟩)
  | @sum g i j h d₁ d₂ ih₁ ih₂ =>
      intro hg hE
      have hgf : g ≠ f := fun e => hE.false (e ▸ .root _)
      have hi := C.acyc g hg i (by simp [h, GateA.inputs])
      have hj := C.acyc g hg j (by simp [h, GateA.inputs])
      rw [(C.kill f).S_sum hg ((kill_gate hgf).trans h)]
      exact mem_image₂_of_mem (ih₁ (by omega) ⟨fun q => hE.false (.inS1 q)⟩)
        (ih₂ (by omega) ⟨fun q => hE.false (.inS2 q)⟩)
  | @aff g i A b h d ih =>
      intro hg hE
      have hgf : g ≠ f := fun e => hE.false (e ▸ .root _)
      have hi := C.acyc g hg i (by simp [h, GateA.inputs])
      rw [(C.kill f).S_aff hg ((kill_gate hgf).trans h)]
      exact mem_image_of_mem _ (ih (by omega) ⟨fun q => hE.false (.inA q)⟩)

theorem kill_S_sub (f : ℕ) : ∀ k < C.size, (C.kill f).S k ⊆ C.S k := by
  intro k hk x hx
  obtain ⟨d, rfl⟩ := (deriv_S (C := C.kill f) k hk x).1 hx
  -- a derivation of the killed circuit is mapped to a derivation of `C`
  suffices ∀ {g : ℕ} (d : (C.kill f).Deriv g), g < C.size → d.val ∈ C.S g from this d hk
  intro g d
  induction d with
  | @leaf g L h a ha =>
      intro hg
      by_cases hgf : g = f
      · simp [kill, hgf] at h; subst h; simp at ha
      · rw [C.S_leaf ((kill_gate hgf).symm.trans h)]; exact ha
  | @unionL g i j h d ih =>
      intro hg
      have hgf : g ≠ f := fun e => by simp [kill, e] at h
      have h' := (kill_gate hgf).symm.trans h
      have hi := C.acyc g hg i (by simp [h', GateA.inputs])
      rw [C.S_union hg h']; exact mem_union_left _ (ih (by omega))
  | @unionR g i j h d ih =>
      intro hg
      have hgf : g ≠ f := fun e => by simp [kill, e] at h
      have h' := (kill_gate hgf).symm.trans h
      have hj := C.acyc g hg j (by simp [h', GateA.inputs])
      rw [C.S_union hg h']; exact mem_union_right _ (ih (by omega))
  | @sum g i j h d₁ d₂ ih₁ ih₂ =>
      intro hg
      have hgf : g ≠ f := fun e => by simp [kill, e] at h
      have h' := (kill_gate hgf).symm.trans h
      have hi := C.acyc g hg i (by simp [h', GateA.inputs])
      have hj := C.acyc g hg j (by simp [h', GateA.inputs])
      rw [C.S_sum hg h']; exact mem_image₂_of_mem (ih₁ (by omega)) (ih₂ (by omega))
  | @aff g i A b h d ih =>
      intro hg
      have hgf : g ≠ f := fun e => by simp [kill, e] at h
      have h' := (kill_gate hgf).symm.trans h
      have hi := C.acyc g hg i (by simp [h', GateA.inputs])
      rw [C.S_aff hg h']; exact mem_image_of_mem _ (ih (by omega))

/-- **`lem:context`, verbatim for arbitrary leaves.** For a circuit with `∪`, `⊕` and leaves labelled by arbitrary
sets: (a) `S_f ⊕ C_f ⊆ S_out`; (b) every word of `S_out` not produced by `Φ[f ↦ ∅]` lies in `S_f ⊕ C_f`;
(c) `Φ[f ↦ ∅]` produces a subset of `S_out`. -/
theorem context (hC : NoAff C) (f : ℕ) :
    (∀ x ∈ C.S f, ∀ c ∈ C.ctx f, x + c ∈ C.produces) ∧
    (∀ x ∈ C.produces, x ∉ (C.kill f).produces → ∃ y ∈ C.S f, ∃ c ∈ C.ctx f, x = y + c) ∧
    (C.kill f).produces ⊆ C.produces := by
  refine ⟨?_, ?_, kill_S_sub f C.out C.out_lt⟩
  · rintro x hx _ ⟨d, p, rfl⟩
    obtain ⟨e, rfl⟩ := (deriv_S f (p.lt C.out_lt) x).1 hx
    have := p.val_replace' hC e
    refine (deriv_S C.out C.out_lt _).2 ⟨p.replace e, ?_⟩
    rw [this]; abel
  · intro x hx hx'
    obtain ⟨d, rfl⟩ := (deriv_S C.out C.out_lt x).1 hx
    by_cases hE : IsEmpty (Pos d f)
    · exact absurd (val_mem_kill f d C.out_lt hE) hx'
    · obtain ⟨p⟩ := not_isEmpty_iff.1 hE
      refine ⟨p.sub.val, (deriv_S f (p.lt C.out_lt) _).2 ⟨p.sub, rfl⟩, d.val + p.sub.val, ⟨d, p, rfl⟩, ?_⟩
      rw [show p.sub.val + (d.val + p.sub.val) = d.val + (p.sub.val + p.sub.val) by abel, zmod2_add_self,
        add_zero]

end CircA

end Elim

end XorUnionCircuits

#print axioms XorUnionCircuits.Elim.CircA.deriv_S
#print axioms XorUnionCircuits.Elim.CircA.Pos.val_replace
#print axioms XorUnionCircuits.Elim.CircA.Pos.val_replace'
#print axioms XorUnionCircuits.Elim.CircA.eq_ctx
#print axioms XorUnionCircuits.Elim.CircA.children
#print axioms XorUnionCircuits.Elim.CircA.context
