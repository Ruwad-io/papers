import Mathlib
import IsingMinusTwo.I_Alt

/-!
# Article I — `lem:lattice` (a),(b) and `prop:two`

* `lem_lattice_ab` : for vectors `r_i` of a finite-dimensional real inner product space with
  integer Gram matrix and `‖r_i‖² ∈ {1,2}`, with `Λ = Σ ℤ r_i`, there is an orthonormal family
  `e_1,…,e_k` in `Λ` such that (a) the norm-1 vectors of `Λ` are exactly the `± e_u`, every
  `x ∈ Λ` is `Σ_u (x·e_u) e_u + y` with integer coefficients, `y ∈ Λ` orthogonal to all `e_u`,
  and `Λ' = Λ ∩ {e}^⊥` has no vector of norm 1; (b) each `r_i` lies in `ℤ^k = ⊕ ℤ e_u` or in `Λ'`;
  if `‖r_i‖² = 1` it is `± e_u`; if it lies in `ℤ^k` with norm 2 it is `± e_u ± e_w` (`u ≠ w`);
  otherwise it lies in `Λ'` with norm 2.
  Not formalised: the identification of `Λ'` as a root lattice and part (c) (irreducibility).
* `gram_coords` : the consequence used in `prop:two` (connectedness puts every vector in `ℤ^k`).
* `prop_two` : `prop:two`, first sentence: if `A_B + 2I - D_P ⪰ 0` then `B` is not rigid.
-/

namespace IsingMinusTwo.Lattice

open scoped RealInnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `x` is an integer. -/
def IsIntR (x : ℝ) : Prop := ∃ z : ℤ, x = z

section lattice

variable {ι : Type*} (r : ι → E)

/-- `Λ = ℤ r_1 + ⋯ + ℤ r_n`. -/
def Lam : AddSubgroup E := AddSubgroup.closure (Set.range r)

variable {r}

lemma inner_int (hG : ∀ i j, IsIntR ⟪r i, r j⟫) {x y : E} (hx : x ∈ Lam r) (hy : y ∈ Lam r) :
    IsIntR ⟪x, y⟫ := by
  have key : ∀ i, ∀ y ∈ Lam r, IsIntR ⟪r i, y⟫ := by
    intro i y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hG i j
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨z1, h1⟩ := ha; obtain ⟨z2, h2⟩ := hb
      exact ⟨z1 + z2, by rw [inner_add_right, h1, h2]; push_cast; ring⟩
    | neg a _ ha => obtain ⟨z, h⟩ := ha; exact ⟨-z, by rw [inner_neg_right, h]; push_cast; ring⟩
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact key i y hy
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨z1, h1⟩ := ha; obtain ⟨z2, h2⟩ := hb
    exact ⟨z1 + z2, by rw [inner_add_left, h1, h2]; push_cast; ring⟩
  | neg a _ ha => obtain ⟨z, h⟩ := ha; exact ⟨-z, by rw [inner_neg_left, h]; push_cast; ring⟩

lemma int_smul_mem {x : E} (hx : x ∈ Lam r) {c : ℝ} (hc : IsIntR c) : c • x ∈ Lam r := by
  obtain ⟨z, rfl⟩ := hc
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ hx z

/-- Two norm-1 vectors of `Λ` are equal up to sign or orthogonal. -/
lemma norm_one_dichotomy (hG : ∀ i j, IsIntR ⟪r i, r j⟫) {x e : E} (hx : x ∈ Lam r)
    (he : e ∈ Lam r) (hx1 : ‖x‖ = 1) (he1 : ‖e‖ = 1) :
    x = e ∨ x = -e ∨ ⟪x, e⟫ = 0 := by
  obtain ⟨z, hz⟩ := inner_int hG hx he
  have hcs : |⟪x, e⟫| ≤ 1 := by
    have := abs_real_inner_le_norm x e; rwa [hx1, he1, one_mul] at this
  rw [hz] at hcs
  have hz' : z = 1 ∨ z = -1 ∨ z = 0 := by
    have h1 : (z : ℝ) ≤ 1 := (abs_le.mp hcs).2
    have h2 : (-1 : ℝ) ≤ z := (abs_le.mp hcs).1
    have h1' : z ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ z := by exact_mod_cast h2
    omega
  rcases hz' with rfl | rfl | rfl
  · left
    have : ‖x - e‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real, hx1, he1, hz]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))
  · right; left
    have : ‖x + e‖ ^ 2 = 0 := by
      rw [@norm_add_sq_real, hx1, he1, hz]; norm_num
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))
  · right; right; rw [hz]; simp

/-- Fin.cons of an orthonormal family with an orthogonal unit vector is orthonormal. -/
lemma orthonormal_cons {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1)
    (hxe : ∀ u, ⟪x, e u⟫ = 0) : Orthonormal ℝ (Fin.cons x e : Fin (k + 1) → E) := by
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [real_inner_self_eq_norm_sq, hx]
  · simp [hxe j, (Fin.succ_ne_zero j).symm]
  · simp [real_inner_comm, hxe i, Fin.succ_ne_zero i]
  · simp [he i j, Fin.succ_inj]

variable [FiniteDimensional ℝ E]

/-- A maximal orthonormal family of norm-1 vectors of `Λ`: every norm-1 vector of `Λ` is one of
the `± e_u`. -/
theorem exists_max_family (hG : ∀ i j, IsIntR ⟪r i, r j⟫) :
    ∃ k, ∃ e : Fin k → E, (∀ u, e u ∈ Lam r) ∧ Orthonormal ℝ e ∧
      ∀ x ∈ Lam r, ‖x‖ = 1 → ∃ u, x = e u ∨ x = -e u := by
  classical
  let P : ℕ → Prop := fun k => ∃ e : Fin k → E, (∀ u, e u ∈ Lam r) ∧ Orthonormal ℝ e
  have hbound : ∀ k, P k → k ≤ Module.finrank ℝ E := by
    rintro k ⟨e, -, he⟩
    have := he.linearIndependent.fintype_card_le_finrank
    simpa using this
  have hP0 : P 0 := ⟨Fin.elim0, fun u => u.elim0, by
    rw [orthonormal_iff_ite]; intro i; exact i.elim0⟩
  let m := Nat.findGreatest P (Module.finrank ℝ E)
  obtain ⟨e, heΛ, he⟩ : P m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨m, e, heΛ, he, fun x hx hx1 => ?_⟩
  by_contra hne
  push Not at hne
  have hxe : ∀ u, ⟪x, e u⟫ = 0 := by
    intro u
    rcases norm_one_dichotomy hG hx (heΛ u) hx1 (he.1 u) with h | h | h
    · exact absurd h (hne u).1
    · exact absurd h (hne u).2
    · exact h
  have hPm1 : P (m + 1) := ⟨Fin.cons x e, fun u => Fin.cases hx heΛ u, orthonormal_cons he hx1 hxe⟩
  have := Nat.le_findGreatest (hbound _ hPm1) hPm1
  omega

/-- Decomposition `x = Σ_u (x·e_u) e_u + y`. -/
theorem decomp (hG : ∀ i j, IsIntR ⟪r i, r j⟫) {k : ℕ} {e : Fin k → E}
    (heΛ : ∀ u, e u ∈ Lam r) (he : Orthonormal ℝ e)
    (hmax : ∀ x ∈ Lam r, ‖x‖ = 1 → ∃ u, x = e u ∨ x = -e u) {x : E} (hx : x ∈ Lam r) :
    (∀ u, IsIntR ⟪x, e u⟫) ∧
    (x - ∑ u, ⟪x, e u⟫ • e u) ∈ Lam r ∧
    (∀ u, ⟪x - ∑ u, ⟪x, e u⟫ • e u, e u⟫ = 0) ∧
    ‖x‖ ^ 2 = ∑ u, ⟪x, e u⟫ ^ 2 + ‖x - ∑ u, ⟪x, e u⟫ • e u‖ ^ 2 ∧
    IsIntR (‖x - ∑ u, ⟪x, e u⟫ • e u‖ ^ 2) ∧
    ‖x - ∑ u, ⟪x, e u⟫ • e u‖ ^ 2 ≠ 1 := by
  set z := ∑ u, ⟪x, e u⟫ • e u with hz
  set y := x - z with hy
  have hint : ∀ u, IsIntR ⟪x, e u⟫ := fun u => inner_int hG hx (heΛ u)
  have hzΛ : z ∈ Lam r := AddSubgroup.sum_mem _ fun u _ => int_smul_mem (heΛ u) (hint u)
  have hyΛ : y ∈ Lam r := AddSubgroup.sub_mem _ hx hzΛ
  have hze : ∀ u, ⟪z, e u⟫ = ⟪x, e u⟫ := by
    intro u
    rw [real_inner_comm, hz, he.inner_right_fintype]
  have hye : ∀ u, ⟪y, e u⟫ = 0 := fun u => by rw [hy, inner_sub_left, hze, sub_self]
  have hyz : ⟪y, z⟫ = 0 := by
    rw [hz, inner_sum]; simp [inner_smul_right, hye]
  have hzz : ⟪z, z⟫ = ∑ u, ⟪x, e u⟫ ^ 2 := by
    calc ⟪z, z⟫ = ∑ u, ⟪x, e u⟫ * ⟪e u, z⟫ := by
          nth_rewrite 1 [hz]; rw [sum_inner]; simp only [real_inner_smul_left]
      _ = ∑ u, ⟪x, e u⟫ ^ 2 := Finset.sum_congr rfl fun u _ => by
          rw [← real_inner_comm (e u) z, hze]; ring
  have hnorm : ‖x‖ ^ 2 = ∑ u, ⟪x, e u⟫ ^ 2 + ‖y‖ ^ 2 := by
    have hxyz : x = y + z := by rw [hy]; abel
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hzz, hxyz,
      inner_add_left, inner_add_right, inner_add_right, hyz]
    have hzy : ⟪z, y⟫ = 0 := by rw [real_inner_comm]; exact hyz
    rw [hzy]; ring
  have hyint : IsIntR (‖y‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]; exact inner_int hG hyΛ hyΛ
  refine ⟨hint, hyΛ, hye, hnorm, hyint, fun h1 => ?_⟩
  have hn1 : ‖y‖ = 1 := by
    have : ‖y‖ ^ 2 = 1 ^ 2 := by rw [h1]; norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num)).mp this
  obtain ⟨u, hu | hu⟩ := hmax y hyΛ hn1
  · have := hye u; rw [hu, real_inner_self_eq_norm_sq, he.1 u] at this; norm_num at this
  · have := hye u; rw [hu, inner_neg_left, real_inner_self_eq_norm_sq, he.1 u] at this
    norm_num at this

end lattice

/-! ### Integer vectors with `Σ c² = 1` or `2` -/

section intvec

lemma sumsq_one {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℤ)
    (h : ∑ x ∈ s, c x ^ 2 = 1) : ∃ u ∈ s, c u ^ 2 = 1 ∧ ∀ x ∈ s, x ≠ u → c x = 0 := by
  have hex : ∃ u ∈ s, c u ≠ 0 := by
    by_contra hh; push Not at hh
    rw [Finset.sum_eq_zero (fun x hx => by rw [hh x hx]; ring)] at h; exact absurd h (by norm_num)
  obtain ⟨u, hu, hcu⟩ := hex
  have hsplit := Finset.add_sum_erase s (fun x => c x ^ 2) hu
  have hrest : 0 ≤ ∑ x ∈ s.erase u, c x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcu1 : 1 ≤ c u ^ 2 := by
    have : 0 < c u ^ 2 := by positivity
    omega
  have hcu2 : c u ^ 2 = 1 := by linarith
  have hrest0 : ∑ x ∈ s.erase u, c x ^ 2 = 0 := by linarith
  refine ⟨u, hu, hcu2, fun x hx hxu => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrest0 x
    (Finset.mem_erase.mpr ⟨hxu, hx⟩)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

lemma sq_eq_one_iff' {a : ℤ} (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have h' : (a - 1) * (a + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h' with h | h
  · left; linarith
  · right; linarith

lemma sumsq_one_vec {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℤ)
    (h : ∑ x, c x ^ 2 = 1) : IsingMinusTwo.Alt.IsPortVec c := by
  obtain ⟨u, -, hu, h0⟩ := sumsq_one Finset.univ c h
  refine ⟨u, c u, sq_eq_one_iff' hu, funext fun x => ?_⟩
  simp only [IsingMinusTwo.Alt.sgl]
  split_ifs with hx
  · rw [hx]
  · exact h0 x (Finset.mem_univ _) hx

lemma sumsq_two_vec {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℤ)
    (h : ∑ x, c x ^ 2 = 2) : IsingMinusTwo.Alt.IsNonportVec c := by
  have hex : ∃ u, c u ≠ 0 := by
    by_contra hh; push Not at hh
    rw [Finset.sum_eq_zero (fun x _ => by rw [hh x]; ring)] at h; exact absurd h (by norm_num)
  obtain ⟨u, hcu⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ (fun x => c x ^ 2) (Finset.mem_univ u)
  have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase u, c x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcu1 : c u ^ 2 = 1 := by
    have h2 : c u ^ 2 ≤ 2 := by linarith
    rcases (by omega : c u ≤ -2 ∨ c u = -1 ∨ c u = 0 ∨ c u = 1 ∨ 2 ≤ c u) with
      hn | hn | hn | hn | hn
    · nlinarith
    · rw [hn]; norm_num
    · exact absurd hn hcu
    · rw [hn]; norm_num
    · nlinarith
  have hrest1 : ∑ x ∈ Finset.univ.erase u, c x ^ 2 = 1 := by linarith
  obtain ⟨w, hw, hw1, h0⟩ := sumsq_one _ c hrest1
  have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
  refine ⟨u, w, c u, c w, hwu.symm, sq_eq_one_iff' hcu1, sq_eq_one_iff' hw1, funext fun x => ?_⟩
  simp only [IsingMinusTwo.Alt.sgl, Pi.add_apply]
  by_cases hxu : x = u
  · subst hxu; simp [hwu.symm]
  · by_cases hxw : x = w
    · subst hxw; simp [hxu]
    · simp [hxu, hxw, h0 x (Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ _⟩) hxw]

end intvec


/-! ### Packaging `lem:lattice` (a), (b) -/

section package

variable [FiniteDimensional ℝ E] {ι : Type*} {r : ι → E}

lemma sum_sgl_smul {k : ℕ} (e : Fin k → E) (u : Fin k) (ε : ℤ) :
    ∑ x, ((IsingMinusTwo.Alt.sgl u ε x : ℤ) : ℝ) • e x = (ε : ℝ) • e u := by
  simp [IsingMinusTwo.Alt.sgl, ite_smul]

/-- Integer coordinates `⌊x·e_u⌋`. -/
noncomputable def coord {k : ℕ} (e : Fin k → E) (x : E) (u : Fin k) : ℤ := ⌊⟪x, e u⟫⌋

lemma coord_cast {k : ℕ} {e : Fin k → E} {x : E} (h : ∀ u, IsIntR ⟪x, e u⟫) (u : Fin k) :
    ((coord e x u : ℤ) : ℝ) = ⟪x, e u⟫ := by
  obtain ⟨z, hz⟩ := h u; simp [coord, hz]

/-- The key step: if `‖x‖² = n ∈ {1,2}` and (`n = 1` or some coordinate is non-zero), then
`x = Σ_u (x·e_u) e_u` and `Σ_u (x·e_u)² = n`. -/
lemma in_Zk (hG : ∀ i j, IsIntR ⟪r i, r j⟫) {k : ℕ} {e : Fin k → E}
    (heΛ : ∀ u, e u ∈ Lam r) (he : Orthonormal ℝ e)
    (hmax : ∀ x ∈ Lam r, ‖x‖ = 1 → ∃ u, x = e u ∨ x = -e u) {x : E} (hx : x ∈ Lam r)
    {n : ℤ} (hn : ‖x‖ ^ 2 = n) (hn12 : n = 1 ∨ n = 2) (hnz : n = 1 ∨ ∃ u, ⟪x, e u⟫ ≠ 0) :
    x = ∑ u, ⟪x, e u⟫ • e u ∧ ∑ u, coord e x u ^ 2 = n := by
  obtain ⟨hint, -, -, hnorm, ⟨m, hm⟩, hm1⟩ := decomp hG heΛ he hmax hx
  have hS : ∑ u, ⟪x, e u⟫ ^ 2 = ((∑ u, coord e x u ^ 2 : ℤ) : ℝ) := by
    push_cast; simp [coord_cast hint]
  rw [hS, hm, hn] at hnorm
  have hnorm' : n = ∑ u, coord e x u ^ 2 + m := by exact_mod_cast hnorm
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := by rw [← hm]; positivity
    exact_mod_cast this
  have hm1' : m ≠ 1 := by intro h; apply hm1; rw [hm, h]; norm_num
  have hS0 : 0 ≤ ∑ u, coord e x u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSpos : n = 2 → 1 ≤ ∑ u, coord e x u ^ 2 := by
    intro h2
    rcases hnz with h1 | ⟨u, hu⟩
    · omega
    · have : coord e x u ≠ 0 := by
        intro h0; apply hu; rw [← coord_cast hint u, h0]; simp
      have h1 : 1 ≤ coord e x u ^ 2 := by
        have : 0 < coord e x u ^ 2 := by positivity
        omega
      calc 1 ≤ coord e x u ^ 2 := h1
        _ ≤ ∑ u, coord e x u ^ 2 :=
          Finset.single_le_sum (f := fun u => coord e x u ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ u)
  have hm00 : m = 0 := by
    rcases hn12 with h | h
    · omega
    · have := hSpos h; omega
  refine ⟨?_, by omega⟩
  have hy : ‖x - ∑ u, ⟪x, e u⟫ • e u‖ = 0 := by
    have : ‖x - ∑ u, ⟪x, e u⟫ • e u‖ ^ 2 = 0 := by rw [hm, hm00]; simp
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp hy)

/-- **`lem:lattice` (a), (b).** -/
theorem lem_lattice_ab (hG : ∀ i j, IsIntR ⟪r i, r j⟫) (hdiag : ∀ i, ‖r i‖ ^ 2 = 1 ∨ ‖r i‖ ^ 2 = 2) :
    ∃ k, ∃ e : Fin k → E, (∀ u, e u ∈ Lam r) ∧ Orthonormal ℝ e ∧
      -- (a) the norm-1 vectors of `Λ` are exactly the `± e_u`
      (∀ x ∈ Lam r, ‖x‖ = 1 ↔ ∃ u, x = e u ∨ x = -e u) ∧
      -- (a) `Λ = ℤ^k ⊕ Λ'`
      (∀ x ∈ Lam r, (∀ u, IsIntR ⟪x, e u⟫) ∧ (x - ∑ u, ⟪x, e u⟫ • e u) ∈ Lam r ∧
        ∀ u, ⟪x - ∑ u, ⟪x, e u⟫ • e u, e u⟫ = 0) ∧
      -- (a) `Λ'` has no vector of norm 1
      (∀ y ∈ Lam r, (∀ u, ⟪y, e u⟫ = 0) → ‖y‖ ≠ 1) ∧
      -- (b)
      (∀ i, ‖r i‖ ^ 2 = 1 → ∃ u, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ r i = (ε : ℝ) • e u) ∧
      (∀ i, ‖r i‖ ^ 2 = 2 →
        (∃ u w, ∃ ε δ : ℤ, u ≠ w ∧ (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
          r i = (ε : ℝ) • e u + (δ : ℝ) • e w) ∨ (∀ u, ⟪r i, e u⟫ = 0)) := by
  obtain ⟨k, e, heΛ, he, hmax⟩ := exists_max_family hG
  have hri : ∀ i, r i ∈ Lam r := fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
  have hexpand : ∀ x ∈ Lam r, x = ∑ u, ⟪x, e u⟫ • e u →
      x = ∑ u, ((coord e x u : ℤ) : ℝ) • e u := by
    intro x hx h
    have hint := (decomp hG heΛ he hmax hx).1
    conv_lhs => rw [h]
    simp [coord_cast hint]
  refine ⟨k, e, heΛ, he, fun x hx => ⟨hmax x hx, ?_⟩, fun x hx => ?_, fun y hy hye h1 => ?_, ?_, ?_⟩
  · rintro ⟨u, rfl | rfl⟩
    · exact he.1 u
    · rw [norm_neg]; exact he.1 u
  · obtain ⟨h1, h2, h3, -⟩ := decomp hG heΛ he hmax hx; exact ⟨h1, h2, h3⟩
  · obtain ⟨u, hu | hu⟩ := hmax y hy h1
    · have := hye u; rw [hu, real_inner_self_eq_norm_sq, he.1 u] at this; norm_num at this
    · have := hye u; rw [hu, inner_neg_left, real_inner_self_eq_norm_sq, he.1 u] at this
      norm_num at this
  · intro i hi
    obtain ⟨hx, hS⟩ := in_Zk hG heΛ he hmax (hri i) (n := 1) (by rw [hi]; norm_num) (Or.inl rfl)
      (Or.inl rfl)
    obtain ⟨u, ε, hε, hc⟩ := sumsq_one_vec _ hS
    refine ⟨u, ε, hε, ?_⟩
    rw [hexpand _ (hri i) hx, hc, sum_sgl_smul]
  · intro i hi
    by_cases hz : ∀ u, ⟪r i, e u⟫ = 0
    · exact Or.inr hz
    · push Not at hz
      left
      obtain ⟨hx, hS⟩ := in_Zk hG heΛ he hmax (hri i) (n := 2) (by rw [hi]; norm_num)
        (Or.inr rfl) (Or.inr hz)
      obtain ⟨u, w, ε, δ, huw, hε, hδ, hc⟩ := sumsq_two_vec _ hS
      refine ⟨u, w, ε, δ, huw, hε, hδ, ?_⟩
      rw [hexpand _ (hri i) hx, hc]
      simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib, sum_sgl_smul]

end package


/-! ### Consequence for connected structures: integer coordinates -/

section coords

variable [FiniteDimensional ℝ E]

/-- If the Gram matrix `G` is integral with diagonal `1` on `P` and `2` elsewhere, and no set `Y`
of non-ports is separated from its complement (connectedness), then all `r_i` lie in `ℤ^k`:
there are integer vectors `v_i`, `± e_u` on `P` and `± e_u ± e_w` (`u ≠ w`) elsewhere, with
`v_i · v_j = G_ij`. -/
theorem gram_coords {V : Type*} [Fintype V] [DecidableEq V] (r : V → E) (G : V → V → ℤ)
    (hG : ∀ i j, ⟪r i, r j⟫ = G i j) (P : Finset V) (hdP : ∀ i ∈ P, G i i = 1)
    (hdN : ∀ i ∉ P, G i i = 2)
    (hconn : ∀ Y : Finset V, (∀ i ∈ Y, ∀ j ∉ Y, G i j = 0) → Disjoint P Y → Y = ∅) :
    ∃ k, ∃ v : V → Fin k → ℤ, (∀ i ∈ P, IsingMinusTwo.Alt.IsPortVec (v i)) ∧
      (∀ i ∉ P, IsingMinusTwo.Alt.IsNonportVec (v i)) ∧ ∀ i j, ∑ u, v i u * v j u = G i j := by
  classical
  have hGi : ∀ i j, IsIntR ⟪r i, r j⟫ := fun i j => ⟨G i j, hG i j⟩
  obtain ⟨k, e, heΛ, he, hmax⟩ := exists_max_family hGi
  have hri : ∀ i, r i ∈ Lam r := fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
  have hnorm : ∀ i, ‖r i‖ ^ 2 = G i i := fun i => by rw [← real_inner_self_eq_norm_sq, hG]
  -- the vectors that are not in `ℤ^k`
  set Y : Finset V := Finset.univ.filter fun i => i ∉ P ∧ ∀ u, ⟪r i, e u⟫ = 0 with hY
  have hZk : ∀ j, j ∉ Y → r j = ∑ u, ⟪r j, e u⟫ • e u ∧ ∑ u, coord e (r j) u ^ 2 = G j j := by
    intro j hj
    by_cases hjP : j ∈ P
    · exact in_Zk hGi heΛ he hmax (hri j) (hnorm j) (Or.inl (hdP j hjP)) (Or.inl (hdP j hjP))
    · have : ∃ u, ⟪r j, e u⟫ ≠ 0 := by
        by_contra h; push Not at h; exact hj (by simp [hY, hjP, h])
      exact in_Zk hGi heΛ he hmax (hri j) (hnorm j) (Or.inr (hdN j hjP)) (Or.inr this)
  have hYempty : Y = ∅ := by
    apply hconn
    · intro i hi j hj
      have hi' := (Finset.mem_filter.mp hi).2.2
      have : ⟪r i, r j⟫ = 0 := by
        rw [(hZk j hj).1, inner_sum]
        simp [inner_smul_right, hi']
      have h2 := hG i j; rw [this] at h2; exact_mod_cast h2.symm
    · rw [Finset.disjoint_left]; intro i hiP hiY
      exact (Finset.mem_filter.mp hiY).2.1 hiP
  have hall : ∀ j, j ∉ Y := by intro j; rw [hYempty]; simp
  have hint : ∀ i u, IsIntR ⟪r i, e u⟫ := fun i u => inner_int hGi (hri i) (heΛ u)
  refine ⟨k, fun i => coord e (r i), fun i hi => ?_, fun i hi => ?_, fun i j => ?_⟩
  · apply sumsq_one_vec; rw [(hZk i (hall i)).2, hdP i hi]
  · apply sumsq_two_vec; rw [(hZk i (hall i)).2, hdN i hi]
  · have h := hG i j
    rw [(hZk j (hall j)).1, inner_sum] at h
    simp only [inner_smul_right] at h
    have : ((∑ u, coord e (r i) u * coord e (r j) u : ℤ) : ℝ) = G i j := by
      rw [← h]; push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [coord_cast (hint i) u, coord_cast (hint j) u]; ring
    exact_mod_cast this

end coords

/-! ### `prop:two` -/

open scoped MatrixOrder in
/-- A positive semidefinite real matrix is a Gram matrix `Bᵀ B`. -/
theorem psd_gram {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (hM : M.PosSemidef) :
    ∃ B : Matrix V V ℝ, M = B.transpose * B := by
  have h0 : (0 : Matrix V V ℝ) ≤ M := by rwa [Matrix.nonneg_iff_posSemidef]
  refine ⟨CFC.sqrt M, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt M) := (CFC.sqrt_nonneg M).isSelfAdjoint
  have : (CFC.sqrt M).transpose = CFC.sqrt M := by
    have := hs.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [this, CFC.sqrt_mul_sqrt_self M h0]

section proptwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A_B + 2I - D_P` (integer entries). -/
def gadgetG (A : V → V → ℤ) (p : Fin 3 → V) (i j : V) : ℤ :=
  A i j + if i = j then (if i ∈ Set.range p then 1 else 2) else 0

/-- Spins. -/
def IsSpin (s : V → ℤ) : Prop := ∀ i, s i = 1 ∨ s i = -1

/-- Twice the number of frustrated edges: ordered pairs `(i,j)` with `A_ij s_i s_j = 1`. -/
def frust2 (A : V → V → ℤ) (s : V → ℤ) : ℕ :=
  (Finset.univ.filter fun ij : V × V => A ij.1 ij.2 * s ij.1 * s ij.2 = 1).card

/-- `def:gadget`, rigidity: every colouring of minimum frustration shows the port pattern
`x*` or `-x*`. (Equivalent to `argmin c_B = {x*, -x*}`: the minimisers of the port table are
exactly the port patterns of the optimal colourings, and the set is symmetric under `s ↦ -s`.) -/
def IsRigid (A : V → V → ℤ) (p : Fin 3 → V) : Prop :=
  ∃ x : Fin 3 → ℤ, ∀ s, IsSpin s → (∀ s', IsSpin s' → frust2 A s ≤ frust2 A s') →
    (∀ j, s (p j) = x j) ∨ (∀ j, s (p j) = -x j)

omit [Fintype V] in
lemma spin_mul_self {s : V → ℤ} (hs : IsSpin s) (i : V) : s i * s i = 1 := by
  rcases hs i with h | h <;> rw [h] <;> norm_num

/-- `2 fr(s) = #{A ≠ 0} + sᵀ A s`. -/
lemma two_frust2 (A : V → V → ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    {s : V → ℤ} (hs : IsSpin s) :
    2 * (frust2 A s : ℤ) = ((Finset.univ.filter fun ij : V × V => A ij.1 ij.2 ≠ 0).card : ℤ) +
      ∑ i, ∑ j, A i j * s i * s j := by
  unfold frust2
  rw [Finset.card_filter, Finset.card_filter,
    show (∑ i, ∑ j, A i j * s i * s j) = ∑ ij : V × V, A ij.1 ij.2 * s ij.1 * s ij.2 from
      (Fintype.sum_prod_type' (fun i j => A i j * s i * s j)).symm]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  obtain ⟨i, j⟩ := ij
  dsimp only
  rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
    rcases hA i j with h | h | h <;> simp [hi, hj, h]

lemma Q_eq {k : ℕ} (v : V → Fin k → ℤ) (G : V → V → ℤ) (hv : ∀ i j, ∑ u, v i u * v j u = G i j)
    (s : V → ℤ) :
    IsingMinusTwo.Alt.Qf v s = ∑ i, ∑ j, G i j * s i * s j := by
  unfold IsingMinusTwo.Alt.Qf IsingMinusTwo.Alt.normSq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hv i j, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma G_quad (A : V → V → ℤ) (p : Fin 3 → V) (hA0 : ∀ i, A i i = 0) {s : V → ℤ} (hs : IsSpin s) :
    ∑ i, ∑ j, gadgetG A p i j * s i * s j =
      ∑ i, ∑ j, A i j * s i * s j + ∑ i, (if i ∈ Set.range p then 1 else 2) := by
  unfold gadgetG
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j, (A i j + if i = j then (if i ∈ Set.range p then (1 : ℤ) else 2) else 0) * s i * s j
      = A i j * s i * s j + if i = j then (if i ∈ Set.range p then (1 : ℤ) else 2) else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij; simp only [if_true]
      linear_combination (if i ∈ Set.range p then (1 : ℤ) else 2) * spin_mul_self hs i
    · simp [hij]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **`prop:two`, first sentence.** Let `B` be a connected signed graph (`A` symmetric, entries
in `{0, ±1}`, zero diagonal, connected support) with three distinct ports `p`. If
`A_B + 2I - D_P ⪰ 0` (as a real matrix), then `B` is not rigid. -/
theorem prop_two (A : V → V → ℤ) (hsymm : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (p : Fin 3 → V) (hp : Function.Injective p)
    (hconn : (SimpleGraph.fromRel fun i j => A i j ≠ 0).Connected)
    (hpsd : (Matrix.of fun i j => (gadgetG A p i j : ℝ)).PosSemidef) :
    ¬ IsRigid A p := by
  classical
  -- Gram vectors
  obtain ⟨B, hB⟩ := psd_gram _ hpsd
  let r : V → EuclideanSpace ℝ V := fun i => WithLp.toLp 2 (fun k => B k i)
  have hr : ∀ i j, ⟪r i, r j⟫ = (gadgetG A p i j : ℝ) := by
    intro i j
    have := congrFun (congrFun hB i) j
    simp only [Matrix.of_apply] at this
    rw [this, Matrix.mul_apply]
    simp [r, PiLp.inner_apply, mul_comm, Matrix.transpose_apply]
  set P : Finset V := Finset.univ.image p with hP
  have hmemP : ∀ i, i ∈ P ↔ i ∈ Set.range p := by intro i; simp [hP]
  have hdP : ∀ i ∈ P, gadgetG A p i i = 1 := by
    intro i hi; simp [gadgetG, hA0, (hmemP i).mp hi]
  have hdN : ∀ i ∉ P, gadgetG A p i i = 2 := by
    intro i hi; rw [hmemP] at hi; simp [gadgetG, hA0, hi]
  have hconn' : ∀ Y : Finset V, (∀ i ∈ Y, ∀ j ∉ Y, gadgetG A p i j = 0) → Disjoint P Y → Y = ∅ := by
    intro Y hYsep hYP
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hp0 : p 0 ∉ Y := Finset.disjoint_left.mp hYP (by simp [hP])
    obtain ⟨w⟩ := hconn.preconnected (p 0) i
    have key : ∀ a b (w : (SimpleGraph.fromRel fun i j => A i j ≠ 0).Walk a b), a ∉ Y → b ∉ Y := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a c b hadj w ih =>
        intro ha
        apply ih
        intro hc
        have h0 := hYsep c hc a ha
        have hac : a ≠ c := hadj.ne
        simp only [gadgetG, Ne.symm hac, if_false, add_zero] at h0
        rw [SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with h | h
        · exact h (by rw [hsymm]; exact h0)
        · exact h h0
    exact key _ _ w hp0 hi
  obtain ⟨k, v, hvP, hvN, hvG⟩ := gram_coords r (gadgetG A p) hr P hdP hdN hconn'
  -- frustration is monotone in `Q`
  have hmono : ∀ s s', IsSpin s → IsSpin s' → IsingMinusTwo.Alt.Qf v s' ≤ IsingMinusTwo.Alt.Qf v s →
      frust2 A s' ≤ frust2 A s := by
    intro s s' hs hs' hQ
    rw [Q_eq v _ hvG, Q_eq v _ hvG, G_quad A p hA0 hs, G_quad A p hA0 hs'] at hQ
    have h1 := two_frust2 A hA hs
    have h2 := two_frust2 A hA hs'
    have : (frust2 A s' : ℤ) ≤ frust2 A s := by linarith
    exact_mod_cast this
  rintro ⟨x, hx⟩
  -- an optimal colouring
  let cand : Finset (V → ℤ) := Fintype.piFinset fun _ => ({1, -1} : Finset ℤ)
  have hcand : ∀ s, s ∈ cand ↔ IsSpin s := by
    intro s; simp [cand, IsSpin, Fintype.mem_piFinset]
  have hne : cand.Nonempty := ⟨fun _ => 1, (hcand _).mpr fun _ => Or.inl rfl⟩
  obtain ⟨s, hsc, hsmin⟩ := cand.exists_min_image (frust2 A) hne
  have hs : IsSpin s := (hcand s).mp hsc
  have hopt : ∀ s', IsSpin s' → frust2 A s ≤ frust2 A s' :=
    fun s' hs' => hsmin s' ((hcand s').mpr hs')
  obtain ⟨s', hs', hQ, hflip, hcard⟩ := IsingMinusTwo.Alt.lem_alt v P hvP hvN s hs (p 0) (by simp [hP])
  have hopt' : ∀ t, IsSpin t → frust2 A s' ≤ frust2 A t :=
    fun t ht => le_trans (hmono s s' hs hs' hQ) (hopt t ht)
  rcases hx s hs hopt with h | h <;> rcases hx s' hs' hopt' with h' | h'
  · exact hflip (by rw [h 0, h' 0])
  · -- `s'` shows `-x` on the ports, so ports `1` and `2` were flipped too
    have hf : ∀ j, s' (p j) ≠ s (p j) := by
      intro j hj
      rw [h j, h' j] at hj
      have : x j = 0 := by linarith
      have := hs (p j); rw [h j, ‹x j = 0›] at this; norm_num at this
    have hsub : ({p 1, p 2} : Finset V) ⊆ P.filter fun i => i ≠ p 0 ∧ s' i ≠ s i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [hP, hp.ne (by decide : (1 : Fin 3) ≠ 0), hf 1]
      · simp [hP, hp.ne (by decide : (2 : Fin 3) ≠ 0), hf 2]
    have := le_trans (Finset.card_le_card hsub) hcard
    rw [Finset.card_pair (hp.ne (by decide : (1 : Fin 3) ≠ 2))] at this
    omega
  · have hf : ∀ j, s' (p j) ≠ s (p j) := by
      intro j hj
      rw [h j, h' j] at hj
      have : x j = 0 := by linarith
      have := hs (p j); rw [h j, ‹x j = 0›] at this; norm_num at this
    have hsub : ({p 1, p 2} : Finset V) ⊆ P.filter fun i => i ≠ p 0 ∧ s' i ≠ s i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [hP, hp.ne (by decide : (1 : Fin 3) ≠ 0), hf 1]
      · simp [hP, hp.ne (by decide : (2 : Fin 3) ≠ 0), hf 2]
    have := le_trans (Finset.card_le_card hsub) hcard
    rw [Finset.card_pair (hp.ne (by decide : (1 : Fin 3) ≠ 2))] at this
    omega
  · exact hflip (by rw [h 0, h' 0])

end proptwo

end IsingMinusTwo.Lattice

#print axioms IsingMinusTwo.Lattice.lem_lattice_ab
#print axioms IsingMinusTwo.Lattice.gram_coords
#print axioms IsingMinusTwo.Lattice.prop_two
