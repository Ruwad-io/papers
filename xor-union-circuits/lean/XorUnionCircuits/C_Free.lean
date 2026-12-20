import XorUnionCircuits.C_Sidon

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Finset

namespace XorUnionCircuits

namespace Circuit

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

/-- `P_k = {a} ⊕ {0, b₀} ⊕ ⋯ ⊕ {0, b_{k-1}}`. -/
def prefSet (a : V) (b : ℕ → V) : ℕ → Finset V
  | 0 => {a}
  | k + 1 => image₂ (· + ·) (prefSet a b k) {0, b k}

theorem prefSet_eq (a : V) (b : ℕ → V) : ∀ k, (prefSet a b k : Set V) =
    {x | ∃ v ∈ Submodule.span (ZMod 2) (b '' Set.Iio k), x = a + v}
  | 0 => by
      ext x; simp [prefSet]
  | k + 1 => by
      ext x
      have ih := prefSet_eq a b k
      have hset : b '' Set.Iio (k + 1) = insert (b k) (b '' Set.Iio k) := by
        rw [show Set.Iio (k + 1) = insert k (Set.Iio k) by ext; simp,
          Set.image_insert_eq]
      simp only [prefSet, coe_image₂, Set.mem_image2, Finset.mem_coe, Set.mem_setOf_eq, hset,
        Submodule.mem_span_insert]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        have hy' : y ∈ (prefSet a b k : Set V) := hy
        rw [ih] at hy'
        obtain ⟨v, hv, rfl⟩ := hy'
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨v, ⟨0, v, hv, by simp⟩, by simp⟩
        · exact ⟨b k + v, ⟨1, v, hv, by simp⟩, by abel⟩
      · rintro ⟨v, ⟨t, z, hz, rfl⟩, rfl⟩
        have hz' : a + z ∈ (prefSet a b k : Set V) := by rw [ih]; exact ⟨z, hz, rfl⟩
        have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
        rcases ht with rfl | rfl
        · exact ⟨a + z, hz', 0, by simp, by simp⟩
        · exact ⟨a + z, hz', b k, by simp, by simp; abel⟩

/-- The gates of the circuit of `lem:free`(b): `0 : {a}`, `1 : {0}`, and for `i < d`:
`3i+2 : {bᵢ}`, `3i+3 : {0} ∪ {bᵢ}`, `3i+4 : (previous) ⊕ (3i+3)`. -/
def freeGate (a : V) (b : ℕ → V) (k : ℕ) : Gate V :=
  if k = 0 then .leaf {a} (single_affine a)
  else if k = 1 then .leaf {0} (single_affine 0)
  else if (k - 2) % 3 = 0 then .leaf {b ((k - 2) / 3)} (single_affine _)
  else if (k - 2) % 3 = 1 then .union 1 (k - 1)
  else .sum (if k = 4 then 0 else k - 3) (k - 1)

/-- `lem:free`(b), the circuit. -/
def freeCirc (a : V) (b : ℕ → V) (d : ℕ) : Circuit V where
  size := 3 * d + 2
  gate := freeGate a b
  out := if d = 0 then 0 else 3 * d + 1
  out_lt := by split_ifs <;> omega
  acyc := by
    intro k hk i j h
    unfold freeGate at h
    split_ifs at h with h0 h1 h2 h3 <;> rcases h with h | h <;> cases h <;> omega

theorem freeCirc_S (a : V) (b : ℕ → V) (d : ℕ) :
    ∀ i < d, (freeCirc a b d).S (3 * i + 4) = prefSet a b (i + 1) := by
  intro i
  induction i with
  | zero =>
      intro hd
      have hsz : 4 < (freeCirc a b d).size := by show _ < 3 * d + 2; omega
      have g4 : (freeCirc a b d).gate 4 = .sum 0 3 := by simp [freeCirc, freeGate]
      have g3 : (freeCirc a b d).gate 3 = .union 1 2 := by simp [freeCirc, freeGate]
      rw [S_sum _ hsz g4, S_union _ (by show _ < 3 * d + 2; omega) g3,
        S_leaf _ (show (freeCirc a b d).gate 0 = .leaf {a} (single_affine a) by simp [freeCirc, freeGate]),
        S_leaf _ (show (freeCirc a b d).gate 1 = .leaf {0} (single_affine 0) by simp [freeCirc, freeGate]),
        S_leaf _ (show (freeCirc a b d).gate 2 = .leaf {b 0} (single_affine _) by simp [freeCirc, freeGate])]
      simp [prefSet]
  | succ i ih =>
      intro hd
      have hsz : 3 * (i + 1) + 4 < (freeCirc a b d).size := by show _ < 3 * d + 2; omega
      have gs : (freeCirc a b d).gate (3 * (i + 1) + 4) = .sum (3 * i + 4) (3 * (i + 1) + 3) := by
        simp only [freeCirc, freeGate]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        congr 1
      have gu : (freeCirc a b d).gate (3 * (i + 1) + 3) = .union 1 (3 * (i + 1) + 2) := by
        simp only [freeCirc, freeGate]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 3 * (i + 1) + 3 - 1 = 3 * (i + 1) + 2 by omega]
      have gl : (freeCirc a b d).gate (3 * (i + 1) + 2) = .leaf {b (i + 1)} (single_affine _) := by
        simp only [freeCirc, freeGate]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp only [show (3 * (i + 1) + 2 - 2) / 3 = i + 1 by omega]
      rw [S_sum _ hsz gs, ih (by omega), S_union _ (by show _ < 3 * d + 2; omega) gu, S_leaf _ gl,
        S_leaf _ (show (freeCirc a b d).gate 1 = .leaf {0} (single_affine 0) by simp [freeCirc, freeGate])]
      simp [prefSet]

/-- **`lem:free`(b).** For `a` and `b₀, …, b_{d-1}`, the affine subspace `a + span{bᵢ}` is produced by a
`(∪,⊕)`-circuit with at most (here: exactly) `3d + 2` nodes whose leaves are singletons. -/
theorem free_b (a : V) (b : ℕ → V) (d : ℕ) :
    ((freeCirc a b d).produces : Set V) = {x | ∃ v ∈ Submodule.span (ZMod 2) (b '' Set.Iio d), x = a + v} ∧
    (freeCirc a b d).size = 3 * d + 2 ∧
    ∀ k L hL, (freeCirc a b d).gate k = .leaf L hL → L.card = 1 := by
  refine ⟨?_, rfl, ?_⟩
  · rw [← prefSet_eq]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hout : (freeCirc a b 0).out = 0 := rfl
      rw [produces, hout,
        S_leaf _ (show (freeCirc a b 0).gate 0 = .leaf {a} (single_affine a) by simp [freeCirc, freeGate])]
      rfl
    · obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := ⟨d - 1, by omega⟩
      have hout : (freeCirc a b (i + 1)).out = 3 * i + 4 := by simp [freeCirc]; ring
      rw [produces, hout, freeCirc_S a b (i + 1) i (by omega)]
  · intro k L hL h
    simp only [freeCirc, freeGate] at h
    split_ifs at h <;> cases h <;> simp


/-- **`lem:free`(b), for an affine subspace.** A (nonempty) affine subspace of dimension `d` is produced by a
`(∪,⊕)`-circuit with `3d + 2` nodes whose leaves are singletons. -/
theorem free_b_affine (A : AffineSubspace (ZMod 2) V) {a : V} (ha : a ∈ A) {d : ℕ}
    [FiniteDimensional (ZMod 2) A.direction] (hd : Module.finrank (ZMod 2) A.direction = d) :
    ∃ C : Circuit V, (C.produces : Set V) = A ∧ C.size = 3 * d + 2 ∧
      ∀ k L hL, C.gate k = .leaf L hL → L.card = 1 := by
  let bs := Module.finBasisOfFinrankEq (ZMod 2) A.direction hd
  let b : ℕ → V := fun k => if h : k < d then (bs ⟨k, h⟩ : V) else 0
  have himg : b '' Set.Iio d = Set.range (fun i : Fin d => (bs i : V)) := by
    ext x; constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, by simp [b, show k < d from hk]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, by simp [b]⟩
  have hspan : Submodule.span (ZMod 2) (b '' Set.Iio d) = A.direction := by
    rw [himg, show (fun i : Fin d => (bs i : V)) = A.direction.subtype ∘ bs from rfl, Set.range_comp,
      ← Submodule.map_span, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨h1, h2, h3⟩ := free_b a b d
  refine ⟨freeCirc a b d, ?_, h2, h3⟩
  rw [h1, hspan]
  ext x
  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have := AffineSubspace.vadd_mem_of_mem_direction hv ha
    rwa [vadd_eq_add, add_comm] at this
  · intro hx
    refine ⟨x - a, AffineSubspace.vsub_mem_direction hx ha, by abel⟩

end Circuit

end XorUnionCircuits

#print axioms XorUnionCircuits.Circuit.free_b
#print axioms XorUnionCircuits.Circuit.free_b_affine
