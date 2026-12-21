/-
# Part II — `thm:face-rect` (the rectangle bound for translated faces)

Part II of `paper/main.tex`, § 3.

Setting. Rows `ρ`, columns `κ` (finite types), the graph `G` is a set `E ⊆ ρ × κ` of cells, its perfect matchings are
the bijections `M : ρ ≃ κ` with `(i, M i) ∈ E` for all `i`. The circuit has variables indexed by an arbitrary finite type
`I` together with an injective map `emb : ρ × κ → I` (the cells of the block). The article's case is `I = E(G)`; any
STC over `E(G)` is an STC over `I ⊇ emb(ρ × κ)` that reads only edge cells, and `f_{PM(G)} + ⟨q, ·⟩` extends (with
`q = 0` outside `E(G)`), so the statement proved here contains the article's statement.
-/
import MinkowskiSummands.E_Circuit

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace MinkowskiSummands.E

variable {I ρ κ : Type} [Fintype I] [DecidableEq I] [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

/-- `M` is a perfect matching of the graph `E`. -/
def IsPM (E : Finset (ρ × κ)) (M : ρ ≃ κ) : Prop := ∀ i, (i, M i) ∈ E

open Classical in
/-- The perfect matchings of `E`. -/
noncomputable def PMs (E : Finset (ρ × κ)) : Finset (ρ ≃ κ) := univ.filter (IsPM E)

theorem mem_PMs {E : Finset (ρ × κ)} {M : ρ ≃ κ} : M ∈ PMs E ↔ IsPM E M := by
  simp [PMs]

/-- `⟨1_M, w⟩ = ∑_i w_{i M(i)}`. -/
def pmVal (emb : ρ × κ → I) (M : ρ ≃ κ) (w : I → ℝ) : ℝ := ∑ i, w (emb (i, M i))

/-- The indicator vector `1_M` of a perfect matching, placed in `ℝ^I` through `emb`. -/
def ind (emb : ρ × κ → I) (M : ρ ≃ κ) : I → ℝ := fun c => ∑ i, if emb (i, M i) = c then (1 : ℝ) else 0

/-- Row sums (margins) of the block part of `x`. -/
def rowsum (emb : ρ × κ → I) (x : I → ℝ) (i : ρ) : ℝ := ∑ j, x (emb (i, j))
/-- Column sums (margins) of the block part of `x`. -/
def colsum (emb : ρ × κ → I) (x : I → ℝ) (j : κ) : ℝ := ∑ i, x (emb (i, j))

section basic
variable (emb : ρ × κ → I) (hemb : Function.Injective emb)
include hemb

theorem ind_apply_emb (M : ρ ≃ κ) (i : ρ) : ind emb M (emb (i, M i)) = 1 := by
  simp only [ind]
  rw [sum_eq_single i]
  · simp
  · intro i' _ hi'
    rw [if_neg]
    intro h; exact hi' (Prod.ext_iff.1 (hemb h)).1
  · simp

theorem ind_apply_off (M : ρ ≃ κ) (c : I) (hc : ∀ i, emb (i, M i) ≠ c) : ind emb M c = 0 := by
  simp only [ind]
  exact sum_eq_zero fun i _ => if_neg (hc i)

theorem ind_apply_emb' (M : ρ ≃ κ) (i : ρ) (j : κ) :
    ind emb M (emb (i, j)) = if j = M i then 1 else 0 := by
  split_ifs with h
  · subst h; exact ind_apply_emb emb hemb M i
  · apply ind_apply_off emb hemb
    intro i' h'
    have := hemb h'
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, h2⟩ := this
    exact h h2.symm

end basic

theorem dot_ind (emb : ρ × κ → I) (M : ρ ≃ κ) (w : I → ℝ) : dot (ind emb M) w = pmVal emb M w := by
  simp only [dot, ind, pmVal, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp

theorem dot_single (x : I → ℝ) (c : I) (t : ℝ) : dot x (Pi.single c t) = x c * t := by
  simp [dot, Pi.single_apply]

theorem dot_sub_left (x y w : I → ℝ) : dot (x - y) w = dot x w - dot y w := by
  simp [dot, sub_mul, sum_sub_distrib]

theorem dot_neg_right (x w : I → ℝ) : dot x (-w) = - dot x w := by
  simp [dot, sum_neg_distrib]

theorem dot_sum_right {ι : Type} (s : Finset ι) (x : I → ℝ) (f : ι → I → ℝ) :
    dot x (∑ k ∈ s, f k) = ∑ k ∈ s, dot x (f k) := by
  simp only [dot, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem rowsum_sub (emb : ρ × κ → I) (x y : I → ℝ) (i : ρ) :
    rowsum emb (x - y) i = rowsum emb x i - rowsum emb y i := by
  simp [rowsum, sum_sub_distrib]
theorem colsum_sub (emb : ρ × κ → I) (x y : I → ℝ) (j : κ) :
    colsum emb (x - y) j = colsum emb x j - colsum emb y j := by
  simp [colsum, sum_sub_distrib]
theorem rowsum_add (emb : ρ × κ → I) (x y : I → ℝ) (i : ρ) :
    rowsum emb (x + y) i = rowsum emb x i + rowsum emb y i := by
  simp [rowsum, sum_add_distrib]
theorem colsum_add (emb : ρ × κ → I) (x y : I → ℝ) (j : κ) :
    colsum emb (x + y) j = colsum emb x j + colsum emb y j := by
  simp [colsum, sum_add_distrib]
theorem rowsum_smul (emb : ρ × κ → I) (c : ℝ) (x : I → ℝ) (i : ρ) :
    rowsum emb (c • x) i = c * rowsum emb x i := by
  simp [rowsum, mul_sum]
theorem colsum_smul (emb : ρ × κ → I) (c : ℝ) (x : I → ℝ) (j : κ) :
    colsum emb (c • x) j = c * colsum emb x j := by
  simp [colsum, mul_sum]

/-! ## Step 0: what the identity `Φ = f_{PM(G)} + ⟨q, ·⟩` says about `A_out` -/

section step0
variable (emb : ρ × κ → I) (hemb : Function.Injective emb) (E : Finset (ρ × κ))
  (hPM : (PMs E).Nonempty) (q : I → ℝ) (C : STC I)
  (hC : ∀ w, C.eval w C.out = (PMs E).sup' hPM (pmVal emb · w) + dot q w)
include hC

theorem dot_le_of_mem_out {x : I → ℝ} (hx : x ∈ C.coeff C.out) (w : I → ℝ) :
    dot x w ≤ (PMs E).sup' hPM (pmVal emb · w) + dot q w := by
  rw [← hC, eval_eq]
  exact le_sup' (fun x => dot x w) hx

/-- `A_out ≥ q` coordinatewise. -/
theorem q_le_of_mem_out {x : I → ℝ} (hx : x ∈ C.coeff C.out) (c : I) : q c ≤ x c := by
  have h := dot_le_of_mem_out emb E hPM q C hC hx (Pi.single c (-1))
  rw [dot_single, dot_single] at h
  have : (PMs E).sup' hPM (pmVal emb · (Pi.single c (-1))) ≤ 0 := by
    apply sup'_le
    intro M _
    simp only [pmVal]
    apply sum_nonpos
    intro i _
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  linarith

/-- Outside the block, `A_out` is `≤ q`. -/
theorem le_q_of_mem_out_off {x : I → ℝ} (hx : x ∈ C.coeff C.out) (c : I)
    (hc : ∀ p, emb p ≠ c) : x c ≤ q c := by
  have h := dot_le_of_mem_out emb E hPM q C hC hx (Pi.single c 1)
  rw [dot_single, dot_single] at h
  have : (PMs E).sup' hPM (pmVal emb · (Pi.single c 1)) = 0 := by
    apply le_antisymm
    · apply sup'_le
      intro M _
      simp only [pmVal]
      apply le_of_eq
      apply sum_eq_zero
      intro i _
      simp [Pi.single_apply, hc]
    · obtain ⟨M, hM⟩ := hPM
      refine le_trans (le_of_eq ?_) (le_sup' (pmVal emb · (Pi.single c 1)) hM)
      simp [pmVal, Pi.single_apply, hc]
  linarith

include hemb in
/-- All elements of `A_out - q` have row sums `1`. -/
theorem rowsum_out {x : I → ℝ} (hx : x ∈ C.coeff C.out) (i : ρ) : rowsum emb (x - q) i = 1 := by
  set w : I → ℝ := ∑ j, Pi.single (emb (i, j)) 1 with hw
  have hdot : ∀ z, dot z w = rowsum emb z i := by
    intro z; rw [hw, dot_sum_right]; simp [dot_single, rowsum]
  have hpm : ∀ M : ρ ≃ κ, pmVal emb M w = 1 := by
    intro M
    simp only [pmVal, hw, Finset.sum_apply, Pi.single_apply]
    rw [sum_comm, sum_eq_single (M i)]
    · rw [sum_eq_single i]
      · simp
      · intro i' _ hi'; rw [if_neg]; intro h; exact hi' (Prod.ext_iff.1 (hemb h)).1
      · simp
    · intro j _ hj
      apply sum_eq_zero
      intro i' _
      rw [if_neg]
      intro h
      have := hemb h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, h2⟩ := this
      exact hj h2.symm
    · simp
  have hsup : ∀ t : ℝ, (PMs E).sup' hPM (pmVal emb · (t • w)) = t := by
    intro t
    have : ∀ M : ρ ≃ κ, pmVal emb M (t • w) = t := by
      intro M; have := hpm M; simp only [pmVal, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [← mul_sum, this, mul_one]
    simp only [this]
    exact sup'_const hPM t
  have h1 := dot_le_of_mem_out emb E hPM q C hC hx ((1 : ℝ) • w)
  have h2 := dot_le_of_mem_out emb E hPM q C hC hx ((-1 : ℝ) • w)
  rw [hsup] at h1 h2
  simp only [dot, Pi.smul_apply, smul_eq_mul] at h1 h2
  have e1 : ∀ z : I → ℝ, ∑ c, z c * (1 * w c) = dot z w := by intro z; simp [dot]
  have e2 : ∀ z : I → ℝ, ∑ c, z c * (-1 * w c) = - dot z w := by
    intro z; simp [dot, sum_neg_distrib]
  rw [e1, e1] at h1
  rw [e2, e2] at h2
  rw [rowsum_sub, ← hdot, ← hdot]
  linarith

include hemb in
/-- All elements of `A_out - q` have column sums `1`. -/
theorem colsum_out {x : I → ℝ} (hx : x ∈ C.coeff C.out) (j : κ) : colsum emb (x - q) j = 1 := by
  set w : I → ℝ := ∑ i, Pi.single (emb (i, j)) 1 with hw
  have hdot : ∀ z, dot z w = colsum emb z j := by
    intro z; rw [hw, dot_sum_right]; simp [dot_single, colsum]
  have hpm : ∀ M : ρ ≃ κ, pmVal emb M w = 1 := by
    intro M
    simp only [pmVal, hw, Finset.sum_apply, Pi.single_apply]
    rw [sum_eq_single (M.symm j)]
    · rw [sum_eq_single (M.symm j)]
      · simp
      · intro i' _ hi'; rw [if_neg]; intro h
        have := hemb h
        simp only [Prod.mk.injEq] at this
        exact hi' this.1.symm
      · simp
    · intro i _ hi
      apply sum_eq_zero
      intro i' _
      rw [if_neg]
      intro h
      have := hemb h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, h2⟩ := this
      exact hi (by rw [← h2]; simp)
    · simp
  have hsup : ∀ t : ℝ, (PMs E).sup' hPM (pmVal emb · (t • w)) = t := by
    intro t
    have : ∀ M : ρ ≃ κ, pmVal emb M (t • w) = t := by
      intro M; have := hpm M; simp only [pmVal, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [← mul_sum, this, mul_one]
    simp only [this]
    exact sup'_const hPM t
  have h1 := dot_le_of_mem_out emb E hPM q C hC hx ((1 : ℝ) • w)
  have h2 := dot_le_of_mem_out emb E hPM q C hC hx ((-1 : ℝ) • w)
  rw [hsup] at h1 h2
  simp only [dot, Pi.smul_apply, smul_eq_mul] at h1 h2
  have e1 : ∀ z : I → ℝ, ∑ c, z c * (1 * w c) = dot z w := by intro z; simp [dot]
  have e2 : ∀ z : I → ℝ, ∑ c, z c * (-1 * w c) = - dot z w := by
    intro z; simp [dot, sum_neg_distrib]
  rw [e1, e1] at h1
  rw [e2, e2] at h2
  rw [colsum_sub, ← hdot, ← hdot]
  linarith

include hemb in
/-- **Step 0**: `u_M = 1_M + q ∈ A_out` for every perfect matching `M`. -/
theorem uM_mem_out {M : ρ ≃ κ} (hM : M ∈ PMs E) : ind emb M + q ∈ C.coeff C.out := by
  obtain ⟨x0, hx0, hx0e⟩ := exists_mem_eq_sup' (C.coeff_nonempty C.out) (fun x => dot x (ind emb M))
  have hev := hC (ind emb M)
  rw [eval_eq, hx0e] at hev
  have hle : pmVal emb M (ind emb M) ≤ (PMs E).sup' hPM (pmVal emb · (ind emb M)) :=
    le_sup' (pmVal emb · (ind emb M)) hM
  have hval : pmVal emb M (ind emb M) = Fintype.card ρ := by
    simp [pmVal, ind_apply_emb emb hemb]
  set z := x0 - q with hz
  have hz0 : ∀ c, 0 ≤ z c := fun c => by
    simp [hz, q_le_of_mem_out emb E hPM q C hC hx0 c]
  have hrow : ∀ i, rowsum emb z i = 1 := fun i => rowsum_out emb hemb E hPM q C hC hx0 i
  -- `∑_i z_{i M(i)} ≥ |ρ|`
  have hsum : (Fintype.card ρ : ℝ) ≤ ∑ i, z (emb (i, M i)) := by
    have e1 : dot x0 (ind emb M) - dot q (ind emb M) = ∑ i, z (emb (i, M i)) := by
      rw [← dot_sub_left]
      have : dot z (ind emb M) = dot (ind emb M) z := by simp [dot, mul_comm]
      rw [this, dot_ind]; rfl
    linarith
  have hle1 : ∀ i, z (emb (i, M i)) ≤ 1 := by
    intro i; rw [← hrow i, rowsum]
    exact single_le_sum (f := fun j => z (emb (i, j))) (fun j _ => hz0 _) (mem_univ (M i))
  have heq1 : ∀ i, z (emb (i, M i)) = 1 := by
    have : ∑ i, (1 - z (emb (i, M i))) = 0 := by
      apply le_antisymm
      · rw [sum_sub_distrib]; simp; linarith
      · exact sum_nonneg fun i _ => by linarith [hle1 i]
    intro i
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [hle1 i])).1 this i (mem_univ _)
    linarith
  have hoff : ∀ i j, j ≠ M i → z (emb (i, j)) = 0 := by
    intro i j hj
    have h1 := hrow i
    rw [rowsum, ← add_sum_erase _ _ (mem_univ (M i)), heq1 i] at h1
    have h2 : ∑ j ∈ univ.erase (M i), z (emb (i, j)) = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => hz0 _)).1 h2 j (mem_erase.2 ⟨hj, mem_univ _⟩)
  have hfar : ∀ c, (∀ p, emb p ≠ c) → z c = 0 := by
    intro c hc
    have := le_q_of_mem_out_off emb E hPM q C hC hx0 c hc
    have := hz0 c
    simp [hz] at this ⊢; linarith
  have : x0 = ind emb M + q := by
    funext c
    have hzc : z c = x0 c - q c := rfl
    by_cases hc : ∃ p, emb p = c
    · obtain ⟨⟨i, j⟩, rfl⟩ := hc
      simp only [Pi.add_apply, ind_apply_emb' emb hemb]
      split_ifs with hj
      · subst hj; have := heq1 i; simp [hz] at this; linarith
      · have := hoff i j hj; simp [hz] at this; linarith
    · push Not at hc
      have := hfar c hc
      simp only [Pi.add_apply, ind_apply_off emb hemb M c (fun i => hc _)]
      simp [hz] at this; linarith
  rw [← this]; exact hx0

end step0

/-! ## Coordinatewise minima `m^g` -/

/-- The coordinatewise minimum `m^g` of `A_g`. -/
noncomputable def mn (C : STC I) (g : Fin C.m) : I → ℝ :=
  fun c => (C.coeff g).inf' (C.coeff_nonempty g) (fun x => x c)

theorem mn_le (C : STC I) {g : Fin C.m} {x : I → ℝ} (hx : x ∈ C.coeff g) (c : I) : mn C g c ≤ x c :=
  inf'_le (fun x : I → ℝ => x c) hx

theorem exists_eq_mn (C : STC I) (g : Fin C.m) (c : I) : ∃ x ∈ C.coeff g, x c = mn C g c := by
  obtain ⟨x, hx, e⟩ := exists_mem_eq_inf' (C.coeff_nonempty g) (fun x : I → ℝ => x c)
  exact ⟨x, hx, e.symm⟩

theorem mn_singleton (C : STC I) {g : Fin C.m} {v : I → ℝ} (h : C.coeff g = {v}) : mn C g = v := by
  funext c; simp [mn, h]

theorem mn_mono (C : STC I) {g h : Fin C.m} (hs : C.coeff h ⊆ C.coeff g) (c : I) : mn C g c ≤ mn C h c := by
  obtain ⟨x, hx, e⟩ := exists_eq_mn C h c
  rw [← e]; exact mn_le C (hs hx) c

theorem mn_add (C : STC I) {g a b : Fin C.m} (h : C.gate g = .add a b) : mn C g = mn C a + mn C b := by
  funext c
  apply le_antisymm
  · obtain ⟨x, hx, ex⟩ := exists_eq_mn C a c
    obtain ⟨y, hy, ey⟩ := exists_eq_mn C b c
    have : x + y ∈ C.coeff g := by rw [coeff_add C h]; exact mem_image₂_of_mem hx hy
    have := mn_le C this c
    simp only [Pi.add_apply] at this ⊢; linarith
  · apply le_inf'
    intro z hz
    rw [coeff_add C h] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_image₂.1 hz
    simp only [Pi.add_apply]
    exact add_le_add (mn_le C hx c) (mn_le C hy c)

theorem mn_scal (C : STC I) {g a : Fin C.m} {t : ℝ} (h : C.gate g = .scal t a) : mn C g = t • mn C a := by
  have ht := (C.scal_wf g t a h).1
  funext c
  apply le_antisymm
  · obtain ⟨x, hx, ex⟩ := exists_eq_mn C a c
    have : t • x ∈ C.coeff g := by rw [coeff_scal C h]; exact mem_image_of_mem _ hx
    have := mn_le C this c
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢; rw [← ex]; exact this
  · apply le_inf'
    intro z hz
    rw [coeff_scal C h] at hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mn_le C hx c) ht.le


/-! ## Step 1: nodes of derivations, admissible baselines, the sets `R(g,b)` and `C(g,b)` -/

open Classical in
/-- `R(g,b)`: the rows of positive margin of `A_g - b` (defined from `g` and `b` only). -/
noncomputable def Rset (emb : ρ × κ → I) (C : STC I) (g : Fin C.m) (b : I → ℝ) : Finset ρ :=
  univ.filter fun i => ∃ x ∈ C.coeff g, 0 < rowsum emb (x - b) i

open Classical in
/-- `C(g,b)`: the columns of positive margin of `A_g - b`. -/
noncomputable def Cset (emb : ρ × κ → I) (C : STC I) (g : Fin C.m) (b : I → ℝ) : Finset κ :=
  univ.filter fun j => ∃ x ∈ C.coeff g, 0 < colsum emb (x - b) j

open Classical in
/-- The rows `i` with `x_{i M(i)} > b_{i M(i)}`. -/
noncomputable def posM (emb : ρ × κ → I) (M : ρ ≃ κ) (x b : I → ℝ) : Finset ρ :=
  univ.filter fun i => 0 < x (emb (i, M i)) - b (emb (i, M i))

theorem mem_posM {emb : ρ × κ → I} {M : ρ ≃ κ} {x b : I → ℝ} {i : ρ} :
    i ∈ posM emb M x b ↔ 0 < x (emb (i, M i)) - b (emb (i, M i)) := by simp [posM]

/-- `σ(g) = |R(g, m^g)|`. -/
noncomputable def sig (emb : ρ × κ → I) (C : STC I) (g : Fin C.m) : ℕ := (Rset emb C g (mn C g)).card

section walk
variable (emb : ρ × κ → I) (hemb : Function.Injective emb) (E : Finset (ρ × κ))
  (hPM : (PMs E).Nonempty) (q : I → ℝ) (C : STC I)
  (hC : ∀ w, C.eval w C.out = (PMs E).sup' hPM (pmVal emb · w) + dot q w)

/-- A node of a derivation of `u_M`, with the data `(α, y)` of `lem:subst`. -/
structure Good (M : ρ ≃ κ) (g : Fin C.m) (x : I → ℝ) (α : ℝ) (y : I → ℝ) : Prop where
  mem : x ∈ C.coeff g
  pos : 0 < α
  eq : α • x + y = ind emb M + q
  sub : ∀ x' ∈ C.coeff g, α • x' + y ∈ C.coeff C.out

/-- Admissible baselines at a node (Step 1). -/
def Adm (g : Fin C.m) (α : ℝ) (y b : I → ℝ) : Prop :=
  (∀ c, b c ≤ mn C g c) ∧ ∀ c, 0 ≤ y c + α * b c - q c

include hemb hC

theorem Good.const_row {M g x α y} (hg : Good emb q C M g x α y) {x' : I → ℝ} (hx' : x' ∈ C.coeff g)
    (i : ρ) : rowsum emb x' i = rowsum emb x i := by
  have h1 := rowsum_out emb hemb E hPM q C hC (hg.sub x' hx') i
  have h2 := rowsum_out emb hemb E hPM q C hC (hg.sub x hg.mem) i
  rw [rowsum_sub, rowsum_add, rowsum_smul] at h1 h2
  have := hg.pos
  have : α * (rowsum emb x' i - rowsum emb x i) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

theorem Good.const_col {M g x α y} (hg : Good emb q C M g x α y) {x' : I → ℝ} (hx' : x' ∈ C.coeff g)
    (j : κ) : colsum emb x' j = colsum emb x j := by
  have h1 := colsum_out emb hemb E hPM q C hC (hg.sub x' hx') j
  have h2 := colsum_out emb hemb E hPM q C hC (hg.sub x hg.mem) j
  rw [colsum_sub, colsum_add, colsum_smul] at h1 h2
  have := hg.pos
  have : α * (colsum emb x' j - colsum emb x j) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

omit hC in
/-- `(eq:rect)`: for an admissible baseline, `x - b` is supported on `M`. -/
theorem Good.supp {M g x α y} (hg : Good emb q C M g x α y) {b : I → ℝ} (hb : Adm q C g α y b)
    (c : I) (hc : ∀ i, emb (i, M i) ≠ c) : x c = b c := by
  have h1 := congrFun hg.eq c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind_apply_off emb hemb M c hc] at h1
  have h2 := hb.2 c
  have h3 := (hb.1 c).trans (mn_le C hg.mem c)
  have hα := hg.pos
  have : α * (x c - b c) ≤ 0 := by nlinarith
  have : x c - b c ≤ 0 := by
    by_contra hcon; push Not at hcon; nlinarith
  linarith

omit hC in
theorem Good.rowsum_eq {M g x α y} (hg : Good emb q C M g x α y) {b : I → ℝ} (hb : Adm q C g α y b)
    (i : ρ) : rowsum emb (x - b) i = x (emb (i, M i)) - b (emb (i, M i)) := by
  rw [rowsum, sum_eq_single (M i)]
  · rfl
  · intro j _ hj
    simp only [Pi.sub_apply]
    rw [hg.supp emb hemb q C hb]
    · ring
    · intro i' h
      have := hemb h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, h2⟩ := this
      exact hj h2.symm
  · simp

omit hC in
theorem Good.colsum_eq {M g x α y} (hg : Good emb q C M g x α y) {b : I → ℝ} (hb : Adm q C g α y b)
    (j : κ) : colsum emb (x - b) j = x (emb (M.symm j, j)) - b (emb (M.symm j, j)) := by
  rw [colsum, sum_eq_single (M.symm j)]
  · rfl
  · intro i _ hi
    simp only [Pi.sub_apply]
    rw [hg.supp emb hemb q C hb]
    · ring
    · intro i' h
      have := hemb h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, h2⟩ := this
      exact hi (by rw [← h2]; simp)
  · simp

/-- `R(g,b)` read off at a node: the rows `i` with `x_{i M(i)} > b_{i M(i)}`. -/
theorem Good.Rset_eq {M g x α y} (hg : Good emb q C M g x α y) {b : I → ℝ} (hb : Adm q C g α y b) :
    Rset emb C g b = posM emb M x b := by
  ext i
  simp only [Rset, mem_filter, mem_univ, true_and, mem_posM]
  rw [← hg.rowsum_eq emb hemb q C hb]
  constructor
  · rintro ⟨x', hx', h⟩
    rw [rowsum_sub] at h ⊢
    rw [hg.const_row emb hemb E hPM q C hC hx'] at h
    exact h
  · intro h; exact ⟨x, hg.mem, h⟩

theorem Good.Cset_eq {M g x α y} (hg : Good emb q C M g x α y) {b : I → ℝ} (hb : Adm q C g α y b) :
    Cset emb C g b = (Rset emb C g b).map M.toEmbedding := by
  rw [hg.Rset_eq emb hemb E hPM q C hC hb]
  ext j
  simp only [Cset, mem_filter, mem_univ, true_and, mem_map, mem_posM, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x', hx', h⟩
    rw [colsum_sub, hg.const_col emb hemb E hPM q C hC hx', ← colsum_sub,
      hg.colsum_eq emb hemb q C hb] at h
    exact ⟨M.symm j, by simpa using h, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨x, hg.mem, ?_⟩
    rw [hg.colsum_eq emb hemb q C hb]
    simpa using hi

omit hemb in
/-- The baseline `m^g` is admissible. -/
theorem Good.adm_mn {M g x α y} (hg : Good emb q C M g x α y) : Adm q C g α y (mn C g) := by
  refine ⟨fun c => le_rfl, fun c => ?_⟩
  obtain ⟨x', hx', e⟩ := exists_eq_mn C g c
  have := q_le_of_mem_out emb E hPM q C hC (hg.sub x' hx') c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e] at this
  linarith

theorem Good.sig_eq {M g x α y} (hg : Good emb q C M g x α y) :
    sig emb C g = (posM emb M x (mn C g)).card := by
  rw [sig, hg.Rset_eq emb hemb E hPM q C hC (hg.adm_mn emb E hPM q C hC)]


/-! ## Step 2: the walk -/

omit hemb hC in
theorem good_root {M : ρ ≃ κ} (hM : ind emb M + q ∈ C.coeff C.out) :
    Good emb q C M C.out (ind emb M + q) 1 0 :=
  ⟨hM, one_pos, by simp, fun x' hx' => by simpa using hx'⟩

omit hemb hC in
theorem Good.to_max {M g x α y} (hg : Good emb q C M g x α y) {l} (h : C.gate g = .max l) :
    ∃ k ∈ l, Good emb q C M k x α y ∧ C.coeff k ⊆ C.coeff g := by
  have hx := hg.mem
  rw [coeff_max C h, mem_biUnion] at hx
  obtain ⟨k, hk, hxk⟩ := hx
  have hsub : C.coeff k ⊆ C.coeff g := by
    rw [coeff_max C h]; exact subset_biUnion_of_mem C.coeff hk
  exact ⟨k, List.mem_toFinset.1 hk, ⟨hxk, hg.pos, hg.eq, fun x' hx' => hg.sub x' (hsub hx')⟩, hsub⟩

omit hemb hC in
theorem Good.to_add {M g x α y} (hg : Good emb q C M g x α y) {a b} (h : C.gate g = .add a b) :
    ∃ x1 x2, x = x1 + x2 ∧ Good emb q C M a x1 α (y + α • x2) ∧ Good emb q C M b x2 α (y + α • x1) := by
  have hx := hg.mem
  rw [coeff_add C h] at hx
  obtain ⟨x1, hx1, x2, hx2, rfl⟩ := mem_image₂.1 hx
  refine ⟨x1, x2, rfl, ⟨hx1, hg.pos, ?_, ?_⟩, ⟨hx2, hg.pos, ?_, ?_⟩⟩
  · rw [← hg.eq]; simp only [smul_add]; abel
  · intro x' hx'
    have : x' + x2 ∈ C.coeff g := by rw [coeff_add C h]; exact mem_image₂_of_mem hx' hx2
    have := hg.sub _ this
    convert this using 1; simp only [smul_add]; abel
  · rw [← hg.eq]; simp only [smul_add]; abel
  · intro x' hx'
    have : x1 + x' ∈ C.coeff g := by rw [coeff_add C h]; exact mem_image₂_of_mem hx1 hx'
    have := hg.sub _ this
    convert this using 1; simp only [smul_add]; abel

omit hemb hC in
theorem Good.to_scal {M g x α y} (hg : Good emb q C M g x α y) {t a} (h : C.gate g = .scal t a) :
    ∃ x', x = t • x' ∧ Good emb q C M a x' (t * α) y := by
  have ht := (C.scal_wf g t a h).1
  have hx := hg.mem
  rw [coeff_scal C h] at hx
  obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
  refine ⟨x', rfl, ⟨hx', mul_pos ht hg.pos, ?_, ?_⟩⟩
  · rw [← hg.eq, smul_smul, mul_comm]
  · intro x'' hx''
    have : t • x'' ∈ C.coeff g := by rw [coeff_scal C h]; exact mem_image_of_mem _ hx''
    have := hg.sub _ this
    rwa [smul_smul, mul_comm] at this

/-- The interpolated baselines `b_r` of case (C): `m^g` on the first `r` cells (in a fixed order of `I`), `m^h`
elsewhere. -/
noncomputable def bInt (C : STC I) (g h : Fin C.m) (r : ℕ) : I → ℝ :=
  fun c => if ((Fintype.equivFin I) c).val < r then mn C g c else mn C h c

open Classical in
/-- `r*`: the least `r` with `|R(h, b_r)| > N/3`; it depends on the wire `g → h` only. -/
noncomputable def rstar (emb : ρ × κ → I) (C : STC I) (g h : Fin C.m) : ℕ :=
  if hex : ∃ r, Fintype.card ρ < 3 * (Rset emb C h (bInt C g h r)).card then Nat.find hex else 0

/-- The pair `(R, C)` of the head of a wire into an addition gate (case (A)). -/
noncomputable def lab0 (emb : ρ × κ → I) (C : STC I) (h : Fin C.m) : Finset ρ × Finset κ :=
  (Rset emb C h (mn C h), Cset emb C h (mn C h))

open Classical in
/-- The pair `(R, C)` carried by the wire `g → h` into a maximum gate `g` (cases (B) and (C)). -/
noncomputable def labMax (emb : ρ × κ → I) (C : STC I) (g h : Fin C.m) : Finset ρ × Finset κ :=
  if Fintype.card ρ < 3 * sig emb C h then lab0 emb C h
  else (Rset emb C h (bInt C g h (rstar emb C g h)), Cset emb C h (bInt C g h (rstar emb C g h)))

/-- The pairs carried by the wires entering gate `g`. -/
noncomputable def labelsAt (emb : ρ × κ → I) (C : STC I) (g : Fin C.m) : Finset (Finset ρ × Finset κ) :=
  match C.gate g with
  | .max l => l.toFinset.image (labMax emb C g)
  | .add a b => {lab0 emb C a, lab0 emb C b}
  | _ => ∅

omit hemb hC in
theorem card_labelsAt_le (g : Fin C.m) : (labelsAt emb C g).card ≤ C.arity g := by
  cases h : C.gate g with
  | max l =>
    simp only [labelsAt, STC.arity, h]; exact card_image_le.trans (List.toFinset_card_le _)
  | add a b => simp only [labelsAt, STC.arity, h]; exact card_le_two
  | input i => simp [labelsAt, STC.arity, h]
  | zero => simp [labelsAt, STC.arity, h]
  | scal t a => simp [labelsAt, STC.arity, h]

omit hC in
theorem posM_card_step (M : ρ ≃ κ) (x : I → ℝ) (g h : Fin C.m) (r : ℕ) :
    (posM emb M x (bInt C g h (r + 1))).card ≤ (posM emb M x (bInt C g h r)).card + 1 := by
  classical
  set S := univ.filter fun i : ρ => ((Fintype.equivFin I) (emb (i, M i))).val = r
  have hS : S.card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    simp only [S, mem_filter, mem_univ, true_and] at hi hi'
    rw [← hi'] at hi
    have := hemb ((Fintype.equivFin I).injective (Fin.ext hi))
    exact (Prod.ext_iff.1 this).1
  have hsub : posM emb M x (bInt C g h (r + 1)) ⊆ posM emb M x (bInt C g h r) ∪ S := by
    intro i hi
    rw [mem_union]
    by_cases hr : ((Fintype.equivFin I) (emb (i, M i))).val = r
    · right; simp [S, hr]
    · left
      rw [mem_posM] at hi ⊢
      have : bInt C g h (r + 1) (emb (i, M i)) = bInt C g h r (emb (i, M i)) := by
        simp only [bInt]
        congr 1
        apply propext; omega
      rwa [← this]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- **Step 2 (the walk)**: from a node with `σ > 2N/3`, some wire below it carries a pair `(R, C)` with
`N/3 < |R| ≤ 2N/3` and `M(R) = C`. -/
theorem walk (hN : 3 ≤ Fintype.card ρ) (M : ρ ≃ κ) :
    ∀ g : Fin C.m, ∀ x α y, Good emb q C M g x α y → 2 * Fintype.card ρ < 3 * sig emb C g →
      ∃ g' : Fin C.m, ∃ lab ∈ labelsAt emb C g', Fintype.card ρ < 3 * lab.1.card ∧
        3 * lab.1.card ≤ 2 * Fintype.card ρ ∧ lab.1.map M.toEmbedding = lab.2 := by
  intro g
  induction g using WellFoundedLT.induction with
  | _ g ih =>
  intro x α y hg hsig
  have sig_eq := fun {k} {x} {α} {y} (hk : Good emb q C M k x α y) =>
    hk.sig_eq emb hemb E hPM q C hC
  cases hgate : C.gate g with
  | input i =>
    exfalso
    have hs : sig emb C g = 0 := by
      rw [sig_eq hg, mn_singleton C (coeff_input C hgate)]
      have := hg.mem; rw [coeff_input C hgate, mem_singleton] at this
      subst this; simp [posM]
    omega
  | zero =>
    exfalso
    have hs : sig emb C g = 0 := by
      rw [sig_eq hg, mn_singleton C (coeff_zero C hgate)]
      have := hg.mem; rw [coeff_zero C hgate, mem_singleton] at this
      subst this; simp [posM]
    omega
  | scal t a =>
    obtain ⟨ht, hlt⟩ := C.scal_wf g t a hgate
    obtain ⟨x', rfl, ha⟩ := hg.to_scal emb q C hgate
    have : sig emb C a = sig emb C g := by
      rw [sig_eq hg, sig_eq ha, mn_scal C hgate]
      congr 1; ext i
      simp only [mem_posM, Pi.smul_apply, smul_eq_mul, ← mul_sub]
      exact (mul_pos_iff_of_pos_left ht).symm
    exact ih a hlt _ _ _ ha (this ▸ hsig)
  | add a b =>
    obtain ⟨hla, hlb⟩ := C.add_wf g a b hgate
    obtain ⟨x1, x2, rfl, ha, hb⟩ := hg.to_add emb q C hgate
    have hsum : sig emb C g ≤ sig emb C a + sig emb C b := by
      rw [sig_eq hg, sig_eq ha, sig_eq hb, mn_add C hgate]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro i hi
      simp only [mem_posM, Pi.add_apply, mem_union] at hi ⊢
      by_contra hcon; push Not at hcon; linarith [hcon.1, hcon.2]
    -- the child with the larger `σ`
    have key : ∀ c, (c = a ∨ c = b) → ∀ xc αc yc, Good emb q C M c xc αc yc →
        sig emb C g ≤ 2 * sig emb C c → ∃ g' : Fin C.m, ∃ lab ∈ labelsAt emb C g',
          Fintype.card ρ < 3 * lab.1.card ∧ 3 * lab.1.card ≤ 2 * Fintype.card ρ ∧
          lab.1.map M.toEmbedding = lab.2 := by
      intro c hc xc αc yc hgc hle
      by_cases hbig : 2 * Fintype.card ρ < 3 * sig emb C c
      · exact ih c (by rcases hc with rfl | rfl <;> assumption) _ _ _ hgc hbig
      · refine ⟨g, lab0 emb C c, ?_, ?_, ?_, ?_⟩
        · simp only [labelsAt, hgate]; rcases hc with rfl | rfl <;> simp
        · simp only [lab0]; change _ < 3 * sig emb C c; omega
        · simp only [lab0]; change 3 * sig emb C c ≤ _; omega
        · exact (hgc.Cset_eq emb hemb E hPM q C hC (hgc.adm_mn emb E hPM q C hC)).symm
    by_cases hab : sig emb C b ≤ sig emb C a
    · exact key a (Or.inl rfl) _ _ _ ha (by omega)
    · exact key b (Or.inr rfl) _ _ _ hb (by omega)
  | max l =>
    obtain ⟨k, hk, hgk, hsub⟩ := hg.to_max emb q C hgate
    have hlt := (C.max_wf g l hgate).2 k hk
    have hmono : ∀ c, mn C g c ≤ mn C k c := mn_mono C hsub
    have hsk : sig emb C k ≤ sig emb C g := by
      rw [sig_eq hg, sig_eq hgk]
      apply card_le_card
      intro i hi
      rw [mem_posM] at hi ⊢
      linarith [hmono (emb (i, M i))]
    by_cases hbig : 2 * Fintype.card ρ < 3 * sig emb C k
    · exact ih k hlt _ _ _ hgk hbig
    have hlabin : labMax emb C g k ∈ labelsAt emb C g := by
      simp only [labelsAt, hgate]; exact mem_image_of_mem _ (List.mem_toFinset.2 hk)
    by_cases hmid : Fintype.card ρ < 3 * sig emb C k
    · -- case (B)
      refine ⟨g, labMax emb C g k, hlabin, ?_⟩
      simp only [labMax, if_pos hmid, lab0]
      refine ⟨hmid, by change 3 * sig emb C k ≤ _; omega, ?_⟩
      exact (hgk.Cset_eq emb hemb E hPM q C hC (hgk.adm_mn emb E hPM q C hC)).symm
    · -- case (C): interpolation
      have admg := hg.adm_mn emb E hPM q C hC
      have admk := hgk.adm_mn emb E hPM q C hC
      have hadm : ∀ r, Adm q C k α y (bInt C g k r) := by
        intro r
        refine ⟨fun c => ?_, fun c => ?_⟩
        · simp only [bInt]; split_ifs
          · exact hmono c
          · exact le_rfl
        · simp only [bInt]; split_ifs
          · exact admg.2 c
          · exact admk.2 c
      have hphi : ∀ r, (Rset emb C k (bInt C g k r)).card = (posM emb M x (bInt C g k r)).card := by
        intro r; rw [hgk.Rset_eq emb hemb E hPM q C hC (hadm r)]
      have hlast : bInt C g k (Fintype.card I) = mn C g := by
        funext c; simp [bInt]
      have hfirst : bInt C g k 0 = mn C k := by
        funext c; simp [bInt]
      have hex : ∃ r, Fintype.card ρ < 3 * (Rset emb C k (bInt C g k r)).card := by
        refine ⟨Fintype.card I, ?_⟩
        rw [hphi, hlast, ← sig_eq hg]; omega
      have hrs : rstar emb C g k = Nat.find hex := by
        simp only [rstar, dif_pos hex]
      set r := Nat.find hex with hr
      have hspec : Fintype.card ρ < 3 * (Rset emb C k (bInt C g k r)).card := Nat.find_spec hex
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, hphi, hfirst, ← sig_eq hgk] at hspec
        exact hmid hspec
      have hmin : ¬ Fintype.card ρ < 3 * (Rset emb C k (bInt C g k (r - 1))).card :=
        Nat.find_min hex (by omega)
      have hstep := posM_card_step emb hemb C M x g k (r - 1)
      rw [show r - 1 + 1 = r by omega] at hstep
      rw [hphi] at hspec hmin
      refine ⟨g, labMax emb C g k, hlabin, ?_⟩
      simp only [labMax, if_neg hmid, hrs]
      rw [hphi]
      refine ⟨hspec, by omega, ?_⟩
      exact (hgk.Cset_eq emb hemb E hPM q C hC (hadm r)).symm

end walk

/-! ## Step 3: counting, and the theorem -/

open Classical in
/-- The number of perfect matchings `M` of `G` with `M(R) = C`, i.e. `pm(G[R,C]) · pm(G[R̄,C̄])`
(see `rectCount_le_mul` for the product form). -/
noncomputable def rectCount (E : Finset (ρ × κ)) (R : Finset ρ) (Cc : Finset κ) : ℕ :=
  ((PMs E).filter fun M => R.map M.toEmbedding = Cc).card

open Classical in
/-- The denominator of `β(G)`: the maximum of `rectCount` over balanced pairs, `|R| = |C| ∈ (N/3, 2N/3]`. -/
noncomputable def rectMax (E : Finset (ρ × κ)) : ℕ :=
  ((univ : Finset (Finset ρ × Finset κ)).filter (fun p => p.1.card = p.2.card ∧
    Fintype.card ρ < 3 * p.1.card ∧ 3 * p.1.card ≤ 2 * Fintype.card ρ)).sup
    (fun p => rectCount E p.1 p.2)

/-- **`thm:face-rect` (Translated faces).** Let `G` (cells `E` of an `N × N` block, `N ≥ 3`) have a perfect matching and
no forced edge, `q` any vector, and `Φ` an STC with `Φ(w) = f_{PM(G)}(w) + ⟨q, w⟩` for all `w`. Then
`pm(G) ≤ (2 size₊ + W) · max_{(R,C) balanced} #{M : M(R) = C}`, i.e. `2 size₊(Φ) + W(Φ) ≥ β(G)`.

Form: the inequality is stated multiplicatively (no division), which is the article's `2 size₊ + W ≥ β(G)` with
`β(G) = pm(G) / max …`; the denominator count `#{M : M(R) = C}` equals `pm(G[R,C]) pm(G[R̄,C̄])` (`rectCount_le_mul`
gives `≤`, which is the direction needed). Generalisation: the variables may be indexed by any finite `I` containing
the block cells (`emb` injective), and `q ∈ ℝ^I` is arbitrary. -/
theorem face_rect (emb : ρ × κ → I) (hemb : Function.Injective emb) (E : Finset (ρ × κ))
    (hN : 3 ≤ Fintype.card ρ) (hPM : (PMs E).Nonempty)
    (hforced : ∀ e ∈ E, ∃ M ∈ PMs E, M e.1 ≠ e.2) (q : I → ℝ) (C : STC I)
    (hC : ∀ w, C.eval w C.out = (PMs E).sup' hPM (pmVal emb · w) + dot q w) :
    (PMs E).card ≤ (2 * C.sizePlus + C.W) * rectMax E := by
  classical
  -- every cell is avoided by some perfect matching
  have avoid : ∀ c : I, ∃ M ∈ PMs E, ∀ i, emb (i, M i) ≠ c := by
    intro c
    by_cases hc : ∃ p, emb p = c ∧ p ∈ E
    · obtain ⟨⟨i0, j0⟩, rfl, hp⟩ := hc
      obtain ⟨M, hM, hne⟩ := hforced _ hp
      refine ⟨M, hM, fun i h => hne ?_⟩
      have := hemb h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, h2⟩ := this; exact h2
    · obtain ⟨M, hM⟩ := hPM
      refine ⟨M, hM, fun i h => hc ⟨(i, M i), h, mem_PMs.1 hM i⟩⟩
  -- `m^out = q`
  have hmn : mn C C.out = q := by
    funext c
    apply le_antisymm
    · obtain ⟨M, hM, hav⟩ := avoid c
      have := mn_le C (uM_mem_out emb hemb E hPM q C hC hM) c
      simpa [ind_apply_off emb hemb M c hav] using this
    · exact le_inf' _ _ fun x hx => q_le_of_mem_out emb E hPM q C hC hx c
  -- every perfect matching is charged to a wire
  have charge : ∀ M ∈ PMs E, ∃ g' : Fin C.m, ∃ lab ∈ labelsAt emb C g', Fintype.card ρ < 3 * lab.1.card ∧
      3 * lab.1.card ≤ 2 * Fintype.card ρ ∧ lab.1.map M.toEmbedding = lab.2 := by
    intro M hM
    have hroot := good_root emb q C (uM_mem_out emb hemb E hPM q C hC hM)
    have hs : sig emb C C.out = Fintype.card ρ := by
      rw [hroot.sig_eq emb hemb E hPM q C hC, hmn]
      rw [card_eq_iff_eq_univ]
      ext i; simp [mem_posM, ind_apply_emb emb hemb]
    exact walk emb hemb E hPM q C hC hN M C.out _ _ _ hroot (by omega)
  set L := (univ.biUnion (labelsAt emb C)).filter (fun p : Finset ρ × Finset κ => p.1.card = p.2.card ∧
    Fintype.card ρ < 3 * p.1.card ∧ 3 * p.1.card ≤ 2 * Fintype.card ρ) with hL
  have hcover : PMs E ⊆ L.biUnion (fun p => (PMs E).filter fun M => p.1.map M.toEmbedding = p.2) := by
    intro M hM
    obtain ⟨g', lab, hlab, h1, h2, h3⟩ := charge M hM
    rw [mem_biUnion]
    refine ⟨lab, ?_, mem_filter.2 ⟨hM, h3⟩⟩
    rw [hL, mem_filter, mem_biUnion]
    exact ⟨⟨g', mem_univ _, hlab⟩, by rw [← h3, card_map], h1, h2⟩
  have hLcard : L.card ≤ 2 * C.sizePlus + C.W := by
    rw [← C.sum_arity]
    refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun g _ => card_labelsAt_le emb C g
  calc (PMs E).card ≤ ∑ p ∈ L, ((PMs E).filter fun M => p.1.map M.toEmbedding = p.2).card :=
        (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ p ∈ L, rectMax E := by
        apply sum_le_sum
        intro p hp
        have hp' := (mem_filter.1 hp).2
        unfold rectMax
        exact le_sup (f := fun p : Finset ρ × Finset κ => rectCount E p.1 p.2)
          (mem_filter.2 ⟨mem_univ _, hp'⟩)
    _ = L.card * rectMax E := by rw [sum_const, smul_eq_mul]
    _ ≤ (2 * C.sizePlus + C.W) * rectMax E := Nat.mul_le_mul_right _ hLcard


open Classical in
/-- `pm(G[R,C])`: the number of perfect matchings of the subgraph of `G` induced on rows `R` and columns `C`. -/
noncomputable def pmSub (E : Finset (ρ × κ)) (R : Finset ρ) (Cc : Finset κ) : ℕ :=
  Fintype.card {e : {i // i ∈ R} ≃ {j // j ∈ Cc} // ∀ i, (i.1, (e i).1) ∈ E}

/-- `#{M ∈ PM(G) : M(R) = C} ≤ pm(G[R,C]) · pm(G[R̄,C̄])` (Step 3 of the article: such an `M` is the union of a
perfect matching of `G[R,C]` and one of `G[R̄,C̄]`). -/
theorem rectCount_le_mul (E : Finset (ρ × κ)) (R : Finset ρ) (Cc : Finset κ) :
    rectCount E R Cc ≤ pmSub E R Cc * pmSub E Rᶜ Ccᶜ := by
  classical
  have hiff : ∀ M : ρ ≃ κ, R.map M.toEmbedding = Cc → ∀ a, a ∈ R ↔ M a ∈ Cc := by
    intro M hM a
    rw [← hM]; simp
  have hiff' : ∀ M : ρ ≃ κ, R.map M.toEmbedding = Cc → ∀ a, a ∈ Rᶜ ↔ M a ∈ Ccᶜ := by
    intro M hM a
    simp only [mem_compl]; exact not_congr (hiff M hM a)
  set F := (PMs E).filter fun M => R.map M.toEmbedding = Cc with hF
  let φ : F → {e : {i // i ∈ R} ≃ {j // j ∈ Cc} // ∀ i, (i.1, (e i).1) ∈ E} ×
      {e : {i // i ∈ Rᶜ} ≃ {j // j ∈ Ccᶜ} // ∀ i, (i.1, (e i).1) ∈ E} := fun M =>
    have h := mem_filter.1 M.2
    (⟨M.1.subtypeEquiv (hiff M.1 h.2), fun i => mem_PMs.1 h.1 i.1⟩,
     ⟨M.1.subtypeEquiv (hiff' M.1 h.2), fun i => mem_PMs.1 h.1 i.1⟩)
  have hinj : Function.Injective φ := by
    intro M M' h
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases ha : a ∈ R
    · have := congrArg (fun e => (e.1 ⟨a, ha⟩ : {j // j ∈ Cc}).1) h1
      simpa using this
    · have := congrArg (fun e => (e.1 ⟨a, mem_compl.2 ha⟩ : {j // j ∈ Ccᶜ}).1) h2
      simpa using this
  have := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_prod, Fintype.card_coe] at this
  unfold rectCount pmSub
  convert this

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.face_rect
#print axioms MinkowskiSummands.E.rectCount_le_mul
