import XorUnionCircuits.C_Basic

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Finset

namespace XorUnionCircuits

namespace Circuit

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] (C : Circuit V)

/-- Derivations (`sec:deriv`): finite trees following the circuit; a `⊕`-node chooses a derivation of each
input independently (also when both inputs are the same node). -/
inductive Deriv : ℕ → Type _
  | leaf {g : ℕ} {L : Finset V} {hL : ∃ A : AffineSubspace (ZMod 2) V, (A : Set V) = L}
      (h : C.gate g = .leaf L hL) (a : V) (ha : a ∈ L) : Deriv g
  | unionL {g i j : ℕ} (h : C.gate g = .union i j) (d : Deriv i) : Deriv g
  | unionR {g i j : ℕ} (h : C.gate g = .union i j) (d : Deriv j) : Deriv g
  | sum {g i j : ℕ} (h : C.gate g = .sum i j) (d₁ : Deriv i) (d₂ : Deriv j) : Deriv g

variable {C}

/-- The value of a derivation. -/
def Deriv.val : {g : ℕ} → C.Deriv g → V
  | _, .leaf _ a _ => a
  | _, .unionL _ d => d.val
  | _, .unionR _ d => d.val
  | _, .sum _ d₁ d₂ => d₁.val + d₂.val

/-- **`lem:deriv`(a).** For every node `g`, `S_g` is the set of values of the derivations of `g`. -/
theorem deriv_S : ∀ g < C.size, ∀ x : V, x ∈ C.S g ↔ ∃ d : C.Deriv g, d.val = x := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg x
  rcases hgate : C.gate g with ⟨L, hL⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · rw [C.S_leaf hgate]
    constructor
    · intro hx; exact ⟨.leaf hgate x hx, rfl⟩
    · rintro ⟨d, rfl⟩
      cases d with
      | leaf h a ha => rw [hgate] at h; cases h; exact ha
      | unionL h _ => rw [hgate] at h; cases h
      | unionR h _ => rw [hgate] at h; cases h
      | sum h _ _ => rw [hgate] at h; cases h
  · have hij := C.acyc g hg i j (Or.inl hgate)
    rw [C.S_union hg hgate, mem_union, ih i hij.1 (by omega), ih j hij.2 (by omega)]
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
  · have hij := C.acyc g hg i j (Or.inr hgate)
    rw [C.S_sum hg hgate, mem_image₂]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨d₁, rfl⟩ := (ih i hij.1 (by omega) a).1 ha
      obtain ⟨d₂, rfl⟩ := (ih j hij.2 (by omega) b).1 hb
      exact ⟨.sum hgate d₁ d₂, rfl⟩
    · rintro ⟨d, rfl⟩
      cases d with
      | leaf h _ _ => rw [hgate] at h; cases h
      | unionL h _ => rw [hgate] at h; cases h
      | unionR h _ => rw [hgate] at h; cases h
      | sum h d₁ d₂ =>
          rw [hgate] at h; cases h
          exact ⟨_, (ih i hij.1 (by omega) _).2 ⟨d₁, rfl⟩, _, (ih j hij.2 (by omega) _).2 ⟨d₂, rfl⟩, rfl⟩

/-- Positions of a derivation at which node `f` occurs (occurrences of `f`); the two subtrees of a
`⊕`-step are kept apart even if they are equal. -/
inductive Pos : {g : ℕ} → C.Deriv g → ℕ → Type _
  | root {g : ℕ} (d : C.Deriv g) : Pos d g
  | inUL {g i j f : ℕ} {h : C.gate g = .union i j} {d : C.Deriv i} (p : Pos d f) : Pos (.unionL h d) f
  | inUR {g i j f : ℕ} {h : C.gate g = .union i j} {d : C.Deriv j} (p : Pos d f) : Pos (.unionR h d) f
  | inS1 {g i j f : ℕ} {h : C.gate g = .sum i j} {d₁ : C.Deriv i} {d₂ : C.Deriv j} (p : Pos d₁ f) :
      Pos (.sum h d₁ d₂) f
  | inS2 {g i j f : ℕ} {h : C.gate g = .sum i j} {d₁ : C.Deriv i} {d₂ : C.Deriv j} (p : Pos d₂ f) :
      Pos (.sum h d₁ d₂) f

/-- The subtree at a position. -/
def Pos.sub : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → Pos d f → C.Deriv f
  | _, _, _, .root d => d
  | _, _, _, .inUL p => p.sub
  | _, _, _, .inUR p => p.sub
  | _, _, _, .inS1 p => p.sub
  | _, _, _, .inS2 p => p.sub

/-- Replace the subtree at a position, and nothing else. -/
def Pos.replace : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → Pos d f → C.Deriv f → C.Deriv g
  | _, _, _, .root _, e => e
  | _, _, _, .inUL (h := h) p, e => .unionL h (p.replace e)
  | _, _, _, .inUR (h := h) p, e => .unionR h (p.replace e)
  | _, _, _, .inS1 (h := h) (d₂ := d₂) p, e => .sum h (p.replace e) d₂
  | _, _, _, .inS2 (h := h) (d₁ := d₁) p, e => .sum h d₁ (p.replace e)

/-- **`lem:deriv`(b).** Replacing the subtree `D_o` at an occurrence of `f` by a derivation `D''` of `f` gives
a derivation of `g` with value `val D + val D_o + val D''`. -/
theorem Pos.val_replace : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f) (e : C.Deriv f),
    (p.replace e).val = d.val + p.sub.val + e.val
  | _, _, _, .root d, e => by
      simp only [replace, sub]; rw [zmod2_add_self, zero_add]
  | _, _, _, .inUL p, e => by simp only [replace, sub, Deriv.val]; exact p.val_replace e
  | _, _, _, .inUR p, e => by simp only [replace, sub, Deriv.val]; exact p.val_replace e
  | _, _, _, .inS1 p, e => by
      simp only [replace, sub, Deriv.val]; rw [p.val_replace e]; abel
  | _, _, _, .inS2 p, e => by
      simp only [replace, sub, Deriv.val]; rw [p.val_replace e]; abel

/-- A position inside the replacing derivation, seen in the new derivation. -/
def Pos.lift : {g : ℕ} → {d : C.Deriv g} → {f : ℕ} → (p : Pos d f) → {e : C.Deriv f} → {f' : ℕ} →
    Pos e f' → Pos (p.replace e) f'
  | _, _, _, .root _, _, _, q => q
  | _, _, _, .inUL p, _, _, q => .inUL (p.lift q)
  | _, _, _, .inUR p, _, _, q => .inUR (p.lift q)
  | _, _, _, .inS1 p, _, _, q => .inS1 (p.lift q)
  | _, _, _, .inS2 p, _, _, q => .inS2 (p.lift q)

theorem Pos.sub_lift : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f) {e : C.Deriv f} {f' : ℕ}
    (q : Pos e f'), (p.lift q).sub = q.sub
  | _, _, _, .root _, _, _, _ => rfl
  | _, _, _, .inUL p, _, _, q => p.sub_lift q
  | _, _, _, .inUR p, _, _, q => p.sub_lift q
  | _, _, _, .inS1 p, _, _, q => p.sub_lift q
  | _, _, _, .inS2 p, _, _, q => p.sub_lift q

variable (C)

/-- **`def:context`.** The context `C_f = {val D + val D_o : D a derivation of the output, D_o an occurrence
of f in D}`. -/
def ctx (f : ℕ) : Set V := {c | ∃ d : C.Deriv C.out, ∃ p : Pos d f, c = d.val + p.sub.val}

/-- Live nodes (`sec:sidon-plain`): nodes with an occurrence in some derivation of the output. -/
def Live (g : ℕ) : Prop := ∃ d : C.Deriv C.out, Nonempty (Pos d g)

variable {C}

theorem ctx_of_pos : ∀ {g : ℕ} {d : C.Deriv g} {f : ℕ} (p : Pos d f), g < C.size → ∀ c₀, C.InCtx g c₀ →
    C.InCtx f (c₀ + d.val + p.sub.val) ∧ (C.S f).Nonempty
  | _, _, _, .root d, hg, c₀, hc => by
      refine ⟨?_, ⟨d.val, (deriv_S _ hg _).2 ⟨d, rfl⟩⟩⟩
      simp only [Pos.sub]; rwa [add_assoc, zmod2_add_self, add_zero]
  | g, _, _, .inUL (i := i) (j := j) (h := h) (d := d) p, hg, c₀, hc => by
      have hij := C.acyc g hg i j (Or.inl h)
      have hi : i < C.size := by omega
      have := ctx_of_pos p hi c₀ (.unionL hg h hc ⟨d.val, (deriv_S i hi _).2 ⟨d, rfl⟩⟩)
      simpa [Pos.sub, Deriv.val] using this
  | g, _, _, .inUR (i := i) (j := j) (h := h) (d := d) p, hg, c₀, hc => by
      have hij := C.acyc g hg i j (Or.inl h)
      have hj : j < C.size := by omega
      have := ctx_of_pos p hj c₀ (.unionR hg h hc ⟨d.val, (deriv_S j hj _).2 ⟨d, rfl⟩⟩)
      simpa [Pos.sub, Deriv.val] using this
  | g, _, _, .inS1 (i := i) (j := j) (h := h) (d₁ := d₁) (d₂ := d₂) p, hg, c₀, hc => by
      have hij := C.acyc g hg i j (Or.inr h)
      have hi : i < C.size := by omega
      have hj : j < C.size := by omega
      have := ctx_of_pos p hi (c₀ + d₂.val) (.sumL hg h hc ((deriv_S j hj _).2 ⟨d₂, rfl⟩)
        ⟨d₁.val, (deriv_S i hi _).2 ⟨d₁, rfl⟩⟩)
      simp only [Pos.sub, Deriv.val]
      refine ⟨?_, this.2⟩
      convert this.1 using 2; abel
  | g, _, _, .inS2 (i := i) (j := j) (h := h) (d₁ := d₁) (d₂ := d₂) p, hg, c₀, hc => by
      have hij := C.acyc g hg i j (Or.inr h)
      have hi : i < C.size := by omega
      have hj : j < C.size := by omega
      have := ctx_of_pos p hj (c₀ + d₁.val) (.sumR hg h hc ((deriv_S i hi _).2 ⟨d₁, rfl⟩)
        ⟨d₂.val, (deriv_S j hj _).2 ⟨d₂, rfl⟩⟩)
      simp only [Pos.sub, Deriv.val]
      refine ⟨?_, this.2⟩
      convert this.1 using 2; abel

/-- The inductive description of contexts used in `C_Circuit.lean` is exactly `def:context`:
`c ∈ C_f ↔ InCtx f c ∧ S_f ≠ ∅`. -/
theorem mem_ctx_iff (f : ℕ) (c : V) : c ∈ C.ctx f ↔ C.InCtx f c ∧ (C.S f).Nonempty := by
  constructor
  · rintro ⟨d, p, rfl⟩
    have := ctx_of_pos p C.out_lt 0 .out
    simpa using this
  · rintro ⟨hc, hne⟩
    induction hc with
    | out =>
        obtain ⟨x, hx⟩ := hne
        obtain ⟨d, rfl⟩ := (deriv_S _ C.out_lt x).1 hx
        exact ⟨d, .root d, by simp [Pos.sub, zmod2_add_self]⟩
    | @unionL k i j c hk hg hck hi ih =>
        have hsub : C.S i ⊆ C.S k := by rw [C.S_union hk hg]; exact subset_union_left
        obtain ⟨d, p, rfl⟩ := ih (hi.mono hsub)
        have hil : i < C.size := by have := C.acyc k hk i j (Or.inl hg); omega
        obtain ⟨x, hx⟩ := hne
        obtain ⟨e, rfl⟩ := (deriv_S i hil x).1 hx
        refine ⟨p.replace (.unionL hg e), p.lift (.inUL (.root e)), ?_⟩
        rw [Pos.val_replace, Pos.sub_lift]
        simp only [Pos.sub, Deriv.val]
        rw [add_assoc _ e.val e.val, zmod2_add_self, add_zero]
    | @unionR k i j c hk hg hck hj ih =>
        have hsub : C.S j ⊆ C.S k := by rw [C.S_union hk hg]; exact subset_union_right
        obtain ⟨d, p, rfl⟩ := ih (hj.mono hsub)
        have hjl : j < C.size := by have := C.acyc k hk i j (Or.inl hg); omega
        obtain ⟨x, hx⟩ := hne
        obtain ⟨e, rfl⟩ := (deriv_S j hjl x).1 hx
        refine ⟨p.replace (.unionR hg e), p.lift (.inUR (.root e)), ?_⟩
        rw [Pos.val_replace, Pos.sub_lift]
        simp only [Pos.sub, Deriv.val]
        rw [add_assoc _ e.val e.val, zmod2_add_self, add_zero]
    | @sumL k i j c y hk hg hck hy hi ih =>
        have hij := C.acyc k hk i j (Or.inr hg)
        obtain ⟨x, hx⟩ := hne
        have hkne : (C.S k).Nonempty := ⟨x + y, by rw [C.S_sum hk hg]; exact mem_image₂_of_mem hx hy⟩
        obtain ⟨d, p, rfl⟩ := ih hkne
        obtain ⟨e, rfl⟩ := (deriv_S i (by omega) x).1 hx
        obtain ⟨e', rfl⟩ := (deriv_S j (by omega) y).1 hy
        refine ⟨p.replace (.sum hg e e'), p.lift (.inS1 (.root e)), ?_⟩
        rw [Pos.val_replace, Pos.sub_lift]
        simp only [Pos.sub, Deriv.val]
        rw [show d.val + p.sub.val + (e.val + e'.val) + e.val =
          d.val + p.sub.val + e'.val + (e.val + e.val) by abel, zmod2_add_self, add_zero]
    | @sumR k i j c y hk hg hck hy hj ih =>
        have hij := C.acyc k hk i j (Or.inr hg)
        obtain ⟨x, hx⟩ := hne
        have hkne : (C.S k).Nonempty := ⟨y + x, by rw [C.S_sum hk hg]; exact mem_image₂_of_mem hy hx⟩
        obtain ⟨d, p, rfl⟩ := ih hkne
        obtain ⟨e, rfl⟩ := (deriv_S j (by omega) x).1 hx
        obtain ⟨e', rfl⟩ := (deriv_S i (by omega) y).1 hy
        refine ⟨p.replace (.sum hg e' e), p.lift (.inS2 (.root e)), ?_⟩
        rw [Pos.val_replace, Pos.sub_lift]
        simp only [Pos.sub, Deriv.val]
        rw [show d.val + p.sub.val + (e'.val + e.val) + e.val =
          d.val + p.sub.val + e'.val + (e.val + e.val) by abel, zmod2_add_self, add_zero]

/-- Live nodes: `g` is live iff `S_g ≠ ∅` and `g` has a context word (inductive description). -/
theorem live_iff (g : ℕ) : C.Live g ↔ (C.S g).Nonempty ∧ ∃ c, C.InCtx g c := by
  constructor
  · rintro ⟨d, ⟨p⟩⟩
    have := (mem_ctx_iff g _).1 ⟨d, p, rfl⟩
    exact ⟨this.2, _, this.1⟩
  · rintro ⟨hne, c, hc⟩
    obtain ⟨d, p, -⟩ := (mem_ctx_iff g c).2 ⟨hc, hne⟩
    exact ⟨d, ⟨p⟩⟩

/-- **`lem:context`(a), with `def:context`.** `S_f ⊕ C_f ⊆ S_out`. -/
theorem context_a (f : ℕ) : ∀ x ∈ C.S f, ∀ c ∈ C.ctx f, x + c ∈ C.produces := fun x hx c hc =>
  ((mem_ctx_iff f c).1 hc).1.sound x hx

/-- **`lem:context`(b), with `def:context`.** Every word of `S_out` that is not produced by `Φ[f ↦ ∅]` belongs
to `S_f ⊕ C_f`. -/
theorem context_b (f : ℕ) {x : V} (hx : x ∈ C.produces) (hx' : x ∉ (C.kill f).produces) :
    ∃ y ∈ C.S f, ∃ c ∈ C.ctx f, x = y + c := by
  obtain ⟨y, hy, c, hc, rfl⟩ := C.kill_compl f hx hx'
  exact ⟨y, hy, c, (mem_ctx_iff f c).2 ⟨hc, ⟨y, hy⟩⟩, rfl⟩

/-- **`lem:context`(c).** -/
theorem context_c (f : ℕ) : (C.kill f).produces ⊆ C.produces := C.kill_produces_sub f

section sidon
variable (hT : IsSidon (C.produces : Set V))
include hT

/-- **`lem:sidon-live`(a), with `def:context`.** For a live node `g`: if `|S_g| ≥ 3` then `|C_g| = 1`; if
`|S_g| = 2` then `|I_g| = |S_g ⊕ C_g| = 2`. -/
theorem sidon_live_a {g : ℕ} (hg : C.Live g) :
    (3 ≤ (C.S g).card → ∃ c, C.ctx g = {c}) ∧
    ((C.S g).card = 2 → ∃ c ∈ C.ctx g, ∀ c' ∈ C.ctx g, (C.S g).image (· + c') = (C.S g).image (· + c) ∧
      ((C.S g).image (· + c)).card = 2) := by
  obtain ⟨hne, c, hc⟩ := (live_iff g).1 hg
  have hcm : c ∈ C.ctx g := (mem_ctx_iff g c).2 ⟨hc, hne⟩
  refine ⟨fun h3 => ⟨c, ?_⟩, fun h2 => ⟨c, hcm, fun c' hc' => ⟨?_, ?_⟩⟩⟩
  · ext c'
    simp only [Set.mem_singleton_iff]
    constructor
    · intro h; exact (ctx_unique_big hT hc ((mem_ctx_iff g c').1 h).1 h3).symm
    · rintro rfl; exact hcm
  · exact ctx_pair hT ((mem_ctx_iff g c').1 hc').1 hc h2
  · rw [card_image_of_injective _ (add_left_injective c), h2]

/-- **`lem:sidon-live`(b).** A live leaf produces at most two words. -/
theorem sidon_live_b {g : ℕ} (hg : C.Live g) {L hL} (hgate : C.gate g = .leaf L hL) : (C.S g).card ≤ 2 := by
  obtain ⟨-, c, hc⟩ := (live_iff g).1 hg
  exact leaf_card_le hT hc hgate

end sidon

/-- **`lem:sidon-live`(c), with `def:context`.** If `g` is a live `∪`-node, each input `g_i` with
`S_{g_i} ≠ ∅` is live and `C_g ⊆ C_{g_i}`. -/
theorem sidon_live_c {g i j : ℕ} (hg : g < C.size) (hgate : C.gate g = .union i j) :
    ((C.S i).Nonempty → C.Live g → C.Live i ∧ C.ctx g ⊆ C.ctx i) ∧
    ((C.S j).Nonempty → C.Live g → C.Live j ∧ C.ctx g ⊆ C.ctx j) := by
  refine ⟨fun hi hl => ⟨?_, ?_⟩, fun hj hl => ⟨?_, ?_⟩⟩
  · obtain ⟨-, c, hc⟩ := (live_iff g).1 hl
    exact (live_iff i).2 ⟨hi, c, .unionL hg hgate hc hi⟩
  · intro c hc; exact (mem_ctx_iff i c).2 ⟨.unionL hg hgate ((mem_ctx_iff g c).1 hc).1 hi, hi⟩
  · obtain ⟨-, c, hc⟩ := (live_iff g).1 hl
    exact (live_iff j).2 ⟨hj, c, .unionR hg hgate hc hj⟩
  · intro c hc; exact (mem_ctx_iff j c).2 ⟨.unionR hg hgate ((mem_ctx_iff g c).1 hc).1 hj, hj⟩

/-- **`lem:sidon-live`(d), with `def:context`.** If `g` is a live `⊕`-node, both inputs are live,
`C_g ⊕ S_{g₂} ⊆ C_{g₁}` and `C_g ⊕ S_{g₁} ⊆ C_{g₂}`. -/
theorem sidon_live_d {g i j : ℕ} (hg : g < C.size) (hgate : C.gate g = .sum i j) (hl : C.Live g) :
    C.Live i ∧ C.Live j ∧ (∀ c ∈ C.ctx g, ∀ y ∈ C.S j, c + y ∈ C.ctx i) ∧
      (∀ c ∈ C.ctx g, ∀ y ∈ C.S i, c + y ∈ C.ctx j) := by
  obtain ⟨hne, c, hc⟩ := (live_iff g).1 hl
  obtain ⟨hi, hj, h1, h2⟩ := live_sum hg hgate hne
  obtain ⟨y₂, hy₂⟩ := hj
  obtain ⟨y₁, hy₁⟩ := hi
  refine ⟨(live_iff i).2 ⟨⟨y₁, hy₁⟩, _, h1 c hc y₂ hy₂⟩, (live_iff j).2 ⟨⟨y₂, hy₂⟩, _, h2 c hc y₁ hy₁⟩,
    fun c' hc' y hy => ?_, fun c' hc' y hy => ?_⟩
  · exact (mem_ctx_iff i _).2 ⟨h1 c' ((mem_ctx_iff g c').1 hc').1 y hy, ⟨y₁, hy₁⟩⟩
  · exact (mem_ctx_iff j _).2 ⟨h2 c' ((mem_ctx_iff g c').1 hc').1 y hy, ⟨y₂, hy₂⟩⟩

end Circuit

end XorUnionCircuits

#print axioms XorUnionCircuits.Circuit.deriv_S
#print axioms XorUnionCircuits.Circuit.Pos.val_replace
#print axioms XorUnionCircuits.Circuit.mem_ctx_iff
#print axioms XorUnionCircuits.Circuit.live_iff
#print axioms XorUnionCircuits.Circuit.context_a
#print axioms XorUnionCircuits.Circuit.context_b
#print axioms XorUnionCircuits.Circuit.context_c
#print axioms XorUnionCircuits.Circuit.sidon_live_a
#print axioms XorUnionCircuits.Circuit.sidon_live_b
#print axioms XorUnionCircuits.Circuit.sidon_live_c
#print axioms XorUnionCircuits.Circuit.sidon_live_d
