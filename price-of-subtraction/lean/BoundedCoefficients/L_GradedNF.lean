/-
# Part I — `prop:graded` (graded normal form)

The article chooses `a, b` with `a₁,…,aₙ,b₁,…,bₙ` linearly independent over `ℚ`.  We use instead the
explicit point `a_i = M^i`, `b_j = M^{n+j}` with `M = 2Δ+1`: the only property used is that the
integer vectors `ρ(v) ∈ ℤ^{2n}` that occur (entries bounded by `‖v‖₁ ≤ Δ`) are determined by
`⟨ρ(v),(a,b)⟩`, which holds by uniqueness of base-`M` expansions.
-/
import BoundedCoefficients.L_Graded

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

/-- Uniqueness of balanced base-`M` digits. -/
theorem digits_zero : ∀ (K : ℕ) (M : ℤ) (d : Fin K → ℤ), (∀ k, |d k| < M) →
    ∑ k, d k * M ^ (k : ℕ) = 0 → ∀ k, d k = 0
  | 0, _, _, _, _, k => k.elim0
  | K + 1, M, d, hd, hs, k => by
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hs
    have hM : 0 < M := lt_of_le_of_lt (abs_nonneg _) (hd 0)
    have hrest : ∑ x : Fin K, d x.succ * (M ^ (x : ℕ) * M) = M * ∑ x : Fin K, d x.succ * M ^ (x : ℕ) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [hrest] at hs
    have h0 : d 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd _ (hd 0)
      exact ⟨-∑ x : Fin K, d x.succ * M ^ (x : ℕ), by linarith⟩
    have hs' : ∑ x : Fin K, d x.succ * M ^ (x : ℕ) = 0 := by
      rw [h0, zero_add] at hs
      rcases mul_eq_zero.1 hs with h | h
      · omega
      · exact h
    have ih := digits_zero K M (fun x => d x.succ) (fun x => hd _) hs'
    refine Fin.cases h0 (fun x => ih x) k

namespace Circ

variable {n : ℕ}

/-- The generic point `c = a ⊕ b`, `a_i = M^i`, `b_j = M^{n+j}`. -/
noncomputable def genPt (n M : ℕ) : Fin n × Fin n → ℝ :=
  oplus (fun i => (M : ℝ) ^ (i : ℕ)) (fun j => (M : ℝ) ^ (n + (j : ℕ)))

theorem pair_genPt (M : ℕ) (v : Fin n × Fin n → ℤ) :
    pair v (genPt n M) = ((∑ i, (rho v).1 i * (M : ℤ) ^ (i : ℕ) + ∑ j, (rho v).2 j * (M : ℤ) ^ (n + (j : ℕ)) : ℤ) : ℝ) := by
  simp only [pair, genPt, oplus, rho, mul_add, sum_add_distrib, Fintype.sum_prod_type]
  push_cast
  congr 1
  · exact sum_congr rfl fun i _ => by rw [sum_mul]
  · rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_mul]

theorem abs_rho_le (v : Fin n × Fin n → ℤ) :
    (∀ i, |(rho v).1 i| ≤ l1 v) ∧ (∀ j, |(rho v).2 j| ≤ l1 v) := by
  have hall : ∀ s : Finset (Fin n × Fin n), ∑ q ∈ s, |v q| ≤ l1 v := fun s =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  constructor
  · intro i
    calc |(rho v).1 i| = |∑ j, v (i, j)| := rfl
      _ ≤ ∑ j, |v (i, j)| := abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ (univ : Finset (Fin n)).image (fun j => (i, j)), |v q| :=
          (sum_image (f := fun q => |v q|) (g := fun j => (i, j)) (s := univ)
            (fun _ _ _ _ h => by simpa using h)).symm
      _ ≤ l1 v := hall _
  · intro j
    calc |(rho v).2 j| = |∑ i, v (i, j)| := rfl
      _ ≤ ∑ i, |v (i, j)| := abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ (univ : Finset (Fin n)).image (fun i => (i, j)), |v q| :=
          (sum_image (f := fun q => |v q|) (g := fun i => (i, j)) (s := univ)
            (fun _ _ _ _ h => by simpa using h)).symm
      _ ≤ l1 v := hall _

/-- Bounded row/column sums are determined by the value at the generic point. -/
theorem rho_eq_of_pair_eq (Δ : ℕ) (u v : Fin n × Fin n → ℤ) (hu : l1 u ≤ Δ) (hv : l1 v ≤ Δ)
    (h : pair u (genPt n (2 * Δ + 1)) = pair v (genPt n (2 * Δ + 1))) : rho u = rho v := by
  rw [pair_genPt, pair_genPt] at h
  have h' := Int.cast_injective (α := ℝ) h
  set M : ℤ := ((2 * Δ + 1 : ℕ) : ℤ)
  let d : Fin (n + n) → ℤ := Fin.append (fun i => (rho u).1 i - (rho v).1 i) (fun j => (rho u).2 j - (rho v).2 j)
  have hb := abs_rho_le u
  have hb' := abs_rho_le v
  have hd : ∀ k, |d k| < M := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [d, Fin.append_left, M]
      have := abs_sub (((rho u).1 i)) ((rho v).1 i)
      have := hb.1 i; have := hb'.1 i
      push_cast; omega
    · simp only [d, Fin.append_right, M]
      have := abs_sub (((rho u).2 j)) ((rho v).2 j)
      have := hb.2 j; have := hb'.2 j
      push_cast; omega
  have hs : ∑ k, d k * M ^ (k : ℕ) = 0 := by
    rw [Fin.sum_univ_add]
    simp only [d, Fin.append_left, Fin.append_right, Fin.coe_castAdd, Fin.coe_natAdd, sub_mul,
      sum_sub_distrib]
    simp only [M] at h' ⊢
    push_cast at h' ⊢
    linarith
  have hz := digits_zero _ M d hd hs
  ext i
  · have := hz (Fin.castAdd n i); simp only [d, Fin.append_left] at this; linarith
  · have := hz (Fin.natAdd n i); simp only [d, Fin.append_right] at this; linarith

theorem pair_single (e : Fin n × Fin n) (x : Fin n × Fin n → ℝ) : pair (Pi.single e 1) x = x e := by
  simp only [pair]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

/-- Every formal monomial of a localised gate takes the value `g(c)` at `c`. -/
theorem pair_expand_loc (c : Fin n × Fin n → ℝ) (C : Circ (Fin n × Fin n)) :
    ∀ v ∈ expand (loc c C), pair v c = eval c C := by
  induction C with
  | var e => intro v hv; simp [loc, expand] at hv; subst hv; simp [pair_single, eval]
  | add a b ha hb =>
    intro v hv
    simp only [loc, expand, mem_image₂] at hv
    obtain ⟨u, hu, u', hu', rfl⟩ := hv
    rw [pair_add, ha u hu, hb u' hu']; rfl
  | neg a ha =>
    intro v hv
    simp only [loc, expand, mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [pair_neg, ha u hu]; rfl
  | max a b ha hb =>
    intro v hv
    simp only [loc] at hv
    simp only [eval]
    split_ifs at hv with h1 h2
    · rw [hb v hv, max_eq_right h1.le]
    · rw [ha v hv, max_eq_left h2.le]
    · have hab : eval c a = eval c b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      simp only [expand, mem_union] at hv
      rcases hv with hv | hv
      · rw [ha v hv, hab, max_self]
      · rw [hb v hv, ← hab, max_self]

theorem rho_expand (C : Circ (Fin n × Fin n)) (hC : Graded C) : ∀ v ∈ expand C, rho v = bideg C := by
  induction C with
  | var e =>
    intro v hv; simp [expand] at hv; subst hv
    obtain ⟨e1, e2⟩ := e
    ext i
    · simp only [rho, bideg, Pi.single_apply, Prod.ext_iff]
      by_cases h : i = e1
      · subst h; simp
      · simp [h]
    · simp only [rho, bideg, Pi.single_apply, Prod.ext_iff]
      by_cases h : i = e2
      · subst h; simp
      · simp [h]
  | max a b ha hb =>
    intro v hv
    simp only [expand, mem_union] at hv
    simp only [bideg]
    rcases hv with hv | hv
    · exact ha hC.1 v hv
    · rw [hC.2.2]; exact hb hC.2.1 v hv
  | add a b ha hb =>
    intro v hv
    simp only [expand, mem_image₂] at hv
    obtain ⟨u, hu, u', hu', rfl⟩ := hv
    rw [bideg, ← ha hC.1 u hu, ← hb hC.2 u' hu']
    ext i <;> simp [rho, sum_add_distrib]
  | neg a ha =>
    intro v hv
    simp only [expand, mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [bideg, ← ha hC u hu]
    ext i <;> simp [rho, sum_neg_distrib]

/-- The localisation at the generic point is graded. -/
theorem graded_loc (Δ : ℕ) (C : Circ (Fin n × Fin n)) (hΔ : deg C ≤ Δ) :
    Graded (loc (genPt n (2 * Δ + 1)) C) := by
  set c := genPt n (2 * Δ + 1)
  induction C with
  | var e => trivial
  | add a b ha hb =>
    simp only [deg] at hΔ
    exact ⟨ha (by omega), hb (by omega)⟩
  | neg a ha => exact ha hΔ
  | max a b ha hb =>
    simp only [deg] at hΔ
    have ga := ha (by omega)
    have gb := hb (by omega)
    simp only [loc]
    split_ifs with h1 h2
    · exact gb
    · exact ga
    · refine ⟨ga, gb, ?_⟩
      have hab : eval c a = eval c b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      obtain ⟨u, hu⟩ := expand_nonempty (loc c a)
      obtain ⟨v, hv⟩ := expand_nonempty (loc c b)
      rw [← rho_expand _ ga u hu, ← rho_expand _ gb v hv]
      apply rho_eq_of_pair_eq Δ
      · exact (l1_le_deg _ u hu).trans (by exact_mod_cast (deg_loc c a).1.trans (by omega))
      · exact (l1_le_deg _ v hv).trans (by exact_mod_cast (deg_loc c b).1.trans (by omega))
      · rw [pair_expand_loc c a u hu, pair_expand_loc c b v hv, hab]

/-- **`prop:graded`** (graded normal form).  If `C` computes `f_n` on `ℝ^{n×n}`, then the circuit
`C° = C_c` (localisation at the generic point) computes `f_n` on `ℝ^{n×n}`, has no more gates or
wires, its formal degree, `π`, `η`, depth and negation depth are not larger, it is graded, its output
has bidegree `(𝟙;𝟙)`, and `|τ_g| ≤ deg g` for every graded gate. -/
theorem prop_graded (C : Circ (Fin n × Fin n)) (hC : ∀ w, eval w C = assign n w) :
    ∃ C' : Circ (Fin n × Fin n), (∀ w, eval w C' = assign n w) ∧
      size C' ≤ size C ∧ wires C' ≤ wires C ∧ deg C' ≤ deg C ∧ posDeg C' ≤ posDeg C ∧
      negDeg C' ≤ negDeg C ∧ depth C' ≤ depth C ∧ negDepth C' ≤ negDepth C ∧
      Graded C' ∧ bideg C' = (fun _ => 1, fun _ => 1) ∧
      (∀ w a b, eval (w + oplus a b) C' =
        eval w C' + ∑ i, ((bideg C').1 i : ℝ) * a i + ∑ j, ((bideg C').2 j : ℝ) * b j) ∧
      |tau C'| ≤ deg C' := by
  set Δ := deg C
  set c := genPt n (2 * Δ + 1)
  have hexact : ∀ y, eval y (loc c C) = assign n y := by
    intro y
    obtain ⟨ε₀, hε₀, h⟩ := lem_local c y C
    have h1 := h ε₀ hε₀.le le_rfl
    have h2 := assign_oplus_add_smul (fun i => ((2 * Δ + 1 : ℕ) : ℝ) ^ (i : ℕ))
      (fun j => ((2 * Δ + 1 : ℕ) : ℝ) ^ (n + (j : ℕ))) y ε₀ hε₀.le
    change assign n (c + ε₀ • y) = assign n c + ε₀ * assign n y at h2
    rw [hC, hC, h2] at h1
    have : ε₀ * (eval y (loc c C) - assign n y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 hε₀.ne'
    · linarith
  have hd := deg_loc c C
  have hs := size_wires_loc c C
  have hg : Graded (loc c C) := graded_loc Δ C le_rfl
  have hcov := covariant (loc c C) hg
  refine ⟨loc c C, hexact, hs.1, hs.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2, hg, ?_, hcov,
    abs_tau_le _ hg⟩
  have key : ∀ a b : Fin n → ℝ, ∑ i, ((bideg (loc c C)).1 i : ℝ) * a i + ∑ j, ((bideg (loc c C)).2 j : ℝ) * b j
      = ∑ i, a i + ∑ j, b j := by
    intro a b
    have := hcov 0 a b
    rw [hexact, hexact, assign_covariant] at this
    linarith
  ext i
  · have := key (Pi.single i 1) 0
    simp [Pi.single_apply] at this
    exact_mod_cast this
  · have := key 0 (Pi.single i 1)
    simp [Pi.single_apply] at this
    exact_mod_cast this

end Circ

end BoundedCoefficients

#print axioms BoundedCoefficients.Circ.prop_graded
