import XorUnionCircuits.C_Circuit

set_option linter.style.longLine false

open Finset

namespace XorUnionCircuits

namespace Circuit

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

/-- Image of a gate under a linear map (leaves are mapped, inner nodes unchanged). -/
def Gate.map (f : V →ₗ[ZMod 2] W) : Gate V → Gate W
  | .leaf L hL => .leaf (L.image f) (by
      obtain ⟨A, hA⟩ := hL
      exact ⟨A.map f.toAffineMap, by rw [AffineSubspace.coe_map, hA, coe_image]; rfl⟩)
  | .union i j => .union i j
  | .sum i j => .sum i j

/-- `lem:free`(a), construction: apply a linear map to every leaf. -/
def map (C : Circuit V) (f : V →ₗ[ZMod 2] W) : Circuit W where
  size := C.size
  gate k := Gate.map f (C.gate k)
  out := C.out
  out_lt := C.out_lt
  acyc := by
    intro k hk i j h
    apply C.acyc k hk i j
    rcases hg : C.gate k with ⟨L, hL⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ <;> rw [hg] at h <;>
      simp [Gate.map] at h
    · rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr rfl

theorem map_S (C : Circuit V) (f : V →ₗ[ZMod 2] W) : ∀ k < C.size, (C.map f).S k = (C.S k).image f := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases hg : C.gate k with ⟨L, hL⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · have hg' : (C.map f).gate k = Gate.map f (.leaf L hL) := by simp [map, hg]
    rw [C.S_leaf hg, (C.map f).S_leaf hg']
  · have hij := C.acyc k hk i j (Or.inl hg)
    have hg' : (C.map f).gate k = .union i j := by simp [map, hg, Gate.map]
    rw [C.S_union hk hg, (C.map f).S_union hk hg', image_union, ih i hij.1 (by omega),
      ih j hij.2 (by omega)]
  · have hij := C.acyc k hk i j (Or.inr hg)
    have hg' : (C.map f).gate k = .sum i j := by simp [map, hg, Gate.map]
    rw [C.S_sum hk hg, (C.map f).S_sum hk hg', ih i hij.1 (by omega), ih j hij.2 (by omega),
      image_image₂_distrib (fun a b => map_add f a b)]

/-- **`lem:free`(a), first part.** If a circuit of size `s` produces `S` and `λ` is linear, then `λ(S)` is
produced by a circuit of size `s`. -/
theorem map_produces (C : Circuit V) (f : V →ₗ[ZMod 2] W) :
    (C.map f).produces = C.produces.image f ∧ (C.map f).size = C.size :=
  ⟨C.map_S f C.out C.out_lt, rfl⟩

theorem single_affine (c : V) : ∃ A : AffineSubspace (ZMod 2) V, (A : Set V) = (({c} : Finset V) : Set V) := by
  simpa using pair_affine c c

/-- Add a leaf `{c}` and a `⊕`-node with the old output. -/
def addTranslate (C : Circuit V) (c : V) : Circuit V where
  size := C.size + 2
  gate := fun k => if k < C.size then C.gate k else
    if k = C.size then .leaf {c} (single_affine c) else .sum C.out C.size
  out := C.size + 1
  out_lt := by omega
  acyc := by
    intro k hk i j h
    by_cases h1 : k < C.size
    · simp only [h1, ite_true] at h; exact C.acyc k h1 i j h
    · by_cases h2 : k = C.size
      · subst h2; simp at h
      · simp only [h1, h2, ite_false] at h
        have hk' : k = C.size + 1 := by omega
        rcases h with h | h
        · cases h
        · cases h; have := C.out_lt; omega

/-- **`lem:free`(a), second part.** A translate `S ⊕ {c}` is produced in size `s + 2`. -/
theorem addTranslate_produces (C : Circuit V) (c : V) :
    (C.addTranslate c).produces = image₂ (· + ·) C.produces {c} ∧ (C.addTranslate c).size = C.size + 2 := by
  refine ⟨?_, rfl⟩
  have hc : ∀ k < C.size, (C.addTranslate c).gate k = C.gate k := fun k hk => by
    simp [addTranslate, hk]
  have e1 : (C.addTranslate c).S C.out = C.S C.out := sem_congr hc C.out C.out_lt
  have e2 : (C.addTranslate c).S C.size = {c} := by simp [S, sem, addTranslate]
  have hg : (C.addTranslate c).gate (C.size + 1) = .sum C.out C.size := by simp [addTranslate]
  have := (C.addTranslate c).S_sum (by simp [addTranslate]) hg
  simp only [produces, addTranslate] at this ⊢
  rw [this]
  exact congrArg₂ _ e1 e2

end Circuit

/-- A Sidon set stays a Sidon set under an injective additive map. -/
theorem sidon_image {V W : Type*} [AddCommGroup V] [AddCommGroup W] (f : V →+ W)
    (hf : Function.Injective f) {T : Set V} (hT : IsSidon T) : IsSidon (f '' T) := by
  rintro _ ⟨t₁, h₁, rfl⟩ _ ⟨t₂, h₂, rfl⟩ _ ⟨t₃, h₃, rfl⟩ _ ⟨t₄, h₄, rfl⟩ hne hsum
  rw [← map_add, ← map_add] at hsum
  rcases hT t₁ h₁ t₂ h₂ t₃ h₃ t₄ h₄ (fun h => hne (by rw [h])) (hf hsum) with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨by rw [a], by rw [b]⟩
  · exact Or.inr ⟨by rw [a], by rw [b]⟩

/-! ### The cubic parabola -/

section parabola

open Classical

variable (m : ℕ)

/-- The cubic parabola `S_m = {(x, x³) : x ∈ 𝔽_{2^m}}` in `𝔽_{2^m} × 𝔽_{2^m}`. -/
noncomputable def cubicParabola : Finset (GaloisField 2 m × GaloisField 2 m) :=
  (Set.finite_range (fun x : GaloisField 2 m => (x, x ^ 3))).toFinset

theorem cubicParabola_sidon : IsSidon ((cubicParabola m : Finset _) : Set (GaloisField 2 m × GaloisField 2 m)) := by
  apply Circuit.sidon_mono cubic_parabola_sidon
  intro p hp
  simp only [cubicParabola, Set.Finite.coe_toFinset, Set.mem_range] at hp
  obtain ⟨x, rfl⟩ := hp
  simp

/-- `lem:parabola`: `S_m` has `2^m` words. -/
theorem cubicParabola_card (hm : m ≠ 0) : (cubicParabola m).card = 2 ^ m := by
  rw [cubicParabola, ← Set.ncard_eq_toFinset_card, Set.ncard_range_of_injective, GaloisField.card 2 m hm]
  intro x y h
  exact (Prod.mk.inj h).1

theorem two_pow_aux (hm : m ≠ 0) : 2 * ((2 ^ m + 1) / 2) - 1 = 2 ^ m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [pow_succ]; omega

/-- **`thm:sidon`(a), last sentence (in `𝔽_{2^m} × 𝔽_{2^m}`).** For `m ≥ 1`, the cubic parabola is produced
by a `(∪,⊕)`-circuit with `2^m - 1` nodes and by none with fewer. -/
theorem cubicParabola_exact (hm : m ≠ 0) :
    IsLeast {s | ∃ C : Circuit (GaloisField 2 m × GaloisField 2 m), C.produces = cubicParabola m ∧ C.size = s}
      (2 ^ m - 1) := by
  have h := Circuit.sidon_exact (cubicParabola m) (cubicParabola_sidon m)
    (by rw [← card_pos, cubicParabola_card m hm]; positivity)
  rwa [cubicParabola_card m hm, two_pow_aux m hm] at h

/-- `𝔽_{2^m} × 𝔽_{2^m}` is linearly isomorphic to `𝔽₂^{2m}` (choice of a basis). -/
theorem exists_equiv (hm : m ≠ 0) :
    Nonempty ((GaloisField 2 m × GaloisField 2 m) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) := by
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [Module.finrank_prod, GaloisField.finrank 2 hm, Module.finrank_fin_fun]
  ring

/-- **`thm:sidon`(a), last sentence, in `𝔽₂^{2m}`.** For `m ≥ 1` and every identification
`e : 𝔽_{2^m} × 𝔽_{2^m} ≅ 𝔽₂^{2m}` (a basis being fixed), the cubic parabola `e(S_m) ⊆ 𝔽₂^{2m}` is produced by a
`(∪,⊕)`-circuit with `2^m - 1` nodes and by none with fewer. -/
theorem cubicParabola_exact_F2 (hm : m ≠ 0)
    (e : (GaloisField 2 m × GaloisField 2 m) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) :
    IsLeast {s | ∃ C : Circuit (Fin (2 * m) → ZMod 2), C.produces = (cubicParabola m).image e ∧ C.size = s}
      (2 ^ m - 1) := by
  have hS : IsSidon (((cubicParabola m).image e : Finset _) : Set (Fin (2 * m) → ZMod 2)) := by
    rw [coe_image]
    exact sidon_image e.toLinearMap.toAddMonoidHom e.injective (cubicParabola_sidon m)
  have hc : ((cubicParabola m).image e).card = 2 ^ m := by
    rw [card_image_of_injective _ e.injective, cubicParabola_card m hm]
  have h := Circuit.sidon_exact _ hS (by rw [← card_pos, hc]; positivity)
  rwa [hc, two_pow_aux m hm] at h

end parabola

end XorUnionCircuits

#print axioms XorUnionCircuits.Circuit.map_produces
#print axioms XorUnionCircuits.Circuit.addTranslate_produces
#print axioms XorUnionCircuits.sidon_image
#print axioms XorUnionCircuits.cubicParabola_card
#print axioms XorUnionCircuits.cubicParabola_exact
#print axioms XorUnionCircuits.exists_equiv
#print axioms XorUnionCircuits.cubicParabola_exact_F2
