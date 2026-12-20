import Mathlib
import IsingMinusTwo.I_Path
import IsingMinusTwo.I_Relay
import IsingMinusTwo.I_Gap

/-!
# Article I — `thm:hard` (mathematical content of the reduction `G ↦ H(G)`)

* `Cubic` : port-labelled cubic multigraphs; `VH`, `AH` : the gadget-and-paths graph `H(G)`.
* `spectral` : `TI + A_H ≻ 0` (gadget rigidity + `lem:path` on the long paths).
* `cost_lower` / `cost_upper` : `frust2_H(s) ≥ n·m₀ + 2·uncut_G(backMap s)` and the alternating
  lift attains `n·m₀ + 2·uncut_G(t)`: optimum preservation (max-cut ↔ min frustration).
* `thm_hard` : all of the above plus `|V(H)| ≤ n|B| + m L₀` (polynomial size) and `2m = 3n`.
Not formalised: the complexity-class step (NP/APX hardness of cubic Max-Cut, [AK00], cited).
-/

namespace IsingMinusTwo.Hard

open Finset IsingMinusTwo.Threshold IsingMinusTwo.Lattice IsingMinusTwo.Relay IsingMinusTwo.Path

/-- A port-labelled cubic multigraph: `n` vertices, `m` edges; the half-edge `(e,k)` (`k = 0, 1`)
is attached to the vertex `(ends (e,k)).1` at the port label `(ends (e,k)).2 ∈ Fin 3`, and every
pair (vertex, label) receives exactly one half-edge (`bij`), i.e. every vertex has degree 3 and
its three edge-ends are labelled by distinct ports. -/
structure Cubic where
  n : ℕ
  m : ℕ
  ends : Fin m × Fin 2 → Fin n × Fin 3
  bij : Function.Bijective ends

namespace Cubic
variable (G : Cubic)

/-- Number of uncut edges of the cut `σ` (`σ` with values `±1`). -/
def uncut (σ : Fin G.n → ℤ) : ℕ :=
  (univ.filter fun e : Fin G.m => σ (G.ends (e, 0)).1 = σ (G.ends (e, 1)).1).card

end Cubic

variable (B : Gad) (G : Cubic) (len : Fin G.m → ℕ)

/-- Vertices of `H(G)`: a copy `B_u` of the gadget for every vertex `u`, and the `len e - 1`
interior vertices of the path replacing the edge `e`. -/
abbrev VH := (Fin G.n × B.V) ⊕ (Σ e : Fin G.m, Fin (len e - 1))

/-- The gadget vertex at which the half-edge `(e,k)` is attached. -/
def endV (e : Fin G.m) (k : Fin 2) : Fin G.n × B.V := ((G.ends (e, k)).1, B.p (G.ends (e, k)).2)

/-- Position `i ∈ [0, len e]` on the path of `e` (`0` and `len e` are the two ports). -/
def pos (e : Fin G.m) (i : ℕ) : VH B G len :=
  if h0 : i = 0 then .inl (endV B G e 0)
  else if h : i < len e then .inr ⟨e, ⟨i - 1, by omega⟩⟩ else .inl (endV B G e 1)

/-- Block-diagonal extension of a gadget matrix. -/
def gadOf (g : B.V → B.V → ℤ) : VH B G len → VH B G len → ℤ
  | .inl (u, a), .inl (v, b) => if u = v then g a b else 0
  | _, _ => 0

/-- Number of path edges between `x` and `y`. -/
def pcnt (x y : VH B G len) : ℤ :=
  ∑ e, ∑ i ∈ range (len e),
    ((if pos B G len e i = x ∧ pos B G len e (i + 1) = y then 1 else 0) +
      (if pos B G len e i = y ∧ pos B G len e (i + 1) = x then 1 else 0))

/-- Adjacency matrix of `H(G)`. -/
def AH (x y : VH B G len) : ℤ := gadOf B G len B.A x y + pcnt B G len x y

section sums

variable {R : Type*} [CommRing R]

lemma sum_gad (g : B.V → B.V → ℤ) (h : VH B G len → VH B G len → R) :
    ∑ x, ∑ y, (gadOf B G len g x y : R) * h x y =
      ∑ u, ∑ a, ∑ b, (g a b : R) * h (.inl (u, a)) (.inl (u, b)) := by
  simp only [Fintype.sum_sum_type, gadOf, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [apply_ite (fun z : ℤ => (z : R)), Int.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv; simp [Ne.symm hv]
  · simp

lemma sum_pcnt (h : VH B G len → VH B G len → R) :
    ∑ x, ∑ y, (pcnt B G len x y : R) * h x y =
      ∑ e, ∑ i ∈ range (len e), (h (pos B G len e i) (pos B G len e (i + 1)) +
        h (pos B G len e (i + 1)) (pos B G len e i)) := by
  have e1 : ∀ x y, (pcnt B G len x y : R) * h x y = ∑ e, ∑ i ∈ range (len e),
      ((if pos B G len e i = x ∧ pos B G len e (i + 1) = y then (1 : R) else 0) +
        (if pos B G len e i = y ∧ pos B G len e (i + 1) = x then 1 else 0)) * h x y := by
    intro x y; unfold pcnt; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_mul]
  simp only [e1]
  rw [show (∑ x : VH B G len, ∑ y : VH B G len, ∑ e, ∑ i ∈ range (len e),
      ((if pos B G len e i = x ∧ pos B G len e (i + 1) = y then (1 : R) else 0) +
        (if pos B G len e i = y ∧ pos B G len e (i + 1) = x then 1 else 0)) * h x y) =
      ∑ x : VH B G len, ∑ e, ∑ i ∈ range (len e), ∑ y : VH B G len,
      ((if pos B G len e i = x ∧ pos B G len e (i + 1) = y then (1 : R) else 0) +
        (if pos B G len e i = y ∧ pos B G len e (i + 1) = x then 1 else 0)) * h x y from
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

end sums

section pos

variable {B G len}

lemma pos_zero (e : Fin G.m) : pos B G len e 0 = .inl (endV B G e 0) := by simp [pos]

lemma pos_len (e : Fin G.m) (h : len e ≠ 0) : pos B G len e (len e) = .inl (endV B G e 1) := by
  simp [pos, h]

lemma pos_mid (e : Fin G.m) {i : ℕ} (h0 : 0 < i) (h : i < len e) :
    pos B G len e i = .inr ⟨e, ⟨i - 1, by omega⟩⟩ := by
  simp [pos, h, Nat.pos_iff_ne_zero.mp h0]

lemma pos_inr {e e' : Fin G.m} {i : ℕ} {j : Fin (len e' - 1)}
    (h : pos B G len e i = .inr ⟨e', j⟩) : e = e' ∧ i = j.val + 1 := by
  unfold pos at h
  split_ifs at h with h0 h1
  obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
  refine ⟨rfl, ?_⟩
  have := congrArg Fin.val (eq_of_heq hj)
  simp at this; omega

lemma pos_inl {e : Fin G.m} {i : ℕ} {a : Fin G.n × B.V} (h : pos B G len e i = .inl a) :
    (i = 0 ∧ a = endV B G e 0) ∨ (len e ≤ i ∧ a = endV B G e 1) := by
  unfold pos at h
  split_ifs at h with h0 h1
  · exact Or.inl ⟨h0, (Sum.inl.inj h).symm⟩
  · exact Or.inr ⟨by omega, (Sum.inl.inj h).symm⟩

lemma endV_inj (hp : Function.Injective B.p) {e e' : Fin G.m} {k k' : Fin 2}
    (h : endV B G e k = endV B G e' k') : e = e' ∧ k = k' := by
  unfold endV at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 : G.ends (e, k) = G.ends (e', k') := Prod.ext h1 (hp h2)
  have := G.bij.1 h3
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma pos_inj (hp : Function.Injective B.p) (e : Fin G.m) {i i' : ℕ} (hi : i ≤ len e)
    (hi' : i' ≤ len e) (h : pos B G len e i = pos B G len e i') : i = i' := by
  rcases Nat.eq_zero_or_pos i with h0 | h0 <;> rcases Nat.eq_zero_or_pos i' with h0' | h0'
  · omega
  · rcases hi'.lt_or_eq with hlt | heq
    · rw [h0, pos_zero, pos_mid e h0' hlt] at h; cases h
    · subst heq; rw [h0, pos_zero, pos_len e (by omega)] at h
      have := (endV_inj hp (Sum.inl.inj h)).2; exact absurd this (by decide)
  · rcases hi.lt_or_eq with hlt | heq
    · rw [h0', pos_zero, pos_mid e h0 hlt] at h; cases h
    · subst heq; rw [h0', pos_zero, pos_len e (by omega)] at h
      have := (endV_inj hp (Sum.inl.inj h)).2; exact absurd this (by decide)
  · rcases hi.lt_or_eq with hlt | heq <;> rcases hi'.lt_or_eq with hlt' | heq'
    · rw [pos_mid e h0' hlt'] at h
      have := (pos_inr h).2
      simp at this; omega
    · rw [pos_mid e h0 hlt, heq', pos_len e (by omega)] at h; cases h
    · rw [pos_mid e h0' hlt', heq, pos_len e (by omega)] at h; cases h
    · omega

lemma no_inl_inl (hlen : ∀ e, 2 ≤ len e) {e : Fin G.m} {i : ℕ} (hi : i < len e)
    {a b : Fin G.n × B.V} (ha : pos B G len e i = .inl a) (hb : pos B G len e (i + 1) = .inl b) :
    False := by
  have h2 := hlen e
  rcases pos_inl ha with ⟨h0, -⟩ | ⟨h1, -⟩
  · subst h0
    rcases pos_inl hb with ⟨h0, -⟩ | ⟨h1, -⟩ <;> omega
  · omega

end pos

section pcnt

variable {B G len}

lemma pcnt_symm (x y : VH B G len) : pcnt B G len x y = pcnt B G len y x := by
  unfold pcnt
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => add_comm _ _

lemma pcnt_nonneg (x y : VH B G len) : 0 ≤ pcnt B G len x y := by
  unfold pcnt
  refine Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => ?_
  split_ifs <;> norm_num

lemma pcnt_inl_inl (hlen : ∀ e, 2 ≤ len e) (a b : Fin G.n × B.V) :
    pcnt B G len (.inl a) (.inl b) = 0 := by
  unfold pcnt
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  have n1 : ¬ (pos B G len e i = .inl a ∧ pos B G len e (i + 1) = .inl b) := by
    rintro ⟨h1, h2⟩; exact no_inl_inl hlen hi h1 h2
  have n2 : ¬ (pos B G len e i = .inl b ∧ pos B G len e (i + 1) = .inl a) := by
    rintro ⟨h1, h2⟩; exact no_inl_inl hlen hi h1 h2
  simp only [n1, n2, if_false]; rfl

lemma pcnt_diag (hp : Function.Injective B.p) (x : VH B G len) : pcnt B G len x x = 0 := by
  unfold pcnt
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  have : ¬ (pos B G len e i = x ∧ pos B G len e (i + 1) = x) := by
    rintro ⟨h1, h2⟩
    have := pos_inj hp e (by omega) (by omega) (h1.trans h2.symm); omega
  simp only [this, if_false]; rfl

lemma sum_single2 (f : Fin G.m → ℕ → ℤ) (e0 : Fin G.m) (i0 : ℕ) (hi0 : i0 < len e0)
    (hz : ∀ e i, i < len e → f e i ≠ 0 → e = e0 ∧ i = i0) :
    ∑ e, ∑ i ∈ range (len e), f e i = f e0 i0 := by
  rw [Finset.sum_eq_single e0]
  · rw [Finset.sum_eq_single i0]
    · intro i hi hne; by_contra h
      exact hne (hz e0 i (Finset.mem_range.mp hi) h).2
    · intro h; exact absurd (Finset.mem_range.mpr hi0) h
  · intro e _ hne
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra h; exact hne (hz e i (Finset.mem_range.mp hi) h).1
  · simp

lemma pcnt_inr_le (hp : Function.Injective B.p) (e0 : Fin G.m) (j : Fin (len e0 - 1))
    (y : VH B G len) : pcnt B G len (.inr ⟨e0, j⟩) y ≤ 1 := by
  have hj := j.isLt
  unfold pcnt
  simp only [Finset.sum_add_distrib]
  rw [sum_single2 (fun e i => if pos B G len e i = .inr ⟨e0, j⟩ ∧ pos B G len e (i + 1) = y
      then (1 : ℤ) else 0) e0 (j.val + 1) (by omega),
    sum_single2 (fun e i => if pos B G len e i = y ∧ pos B G len e (i + 1) = .inr ⟨e0, j⟩
      then (1 : ℤ) else 0) e0 j.val (by omega)]
  · by_cases h1 : pos B G len e0 (j.val + 1) = .inr ⟨e0, j⟩ ∧ pos B G len e0 (j.val + 1 + 1) = y
    · by_cases h2 : pos B G len e0 j.val = y ∧ pos B G len e0 (j.val + 1) = .inr ⟨e0, j⟩
      · have := pos_inj hp e0 (by omega) (by omega) (h1.2.trans h2.1.symm); omega
      · simp only [if_pos h1, if_neg h2]; norm_num
    · simp only [if_neg h1]; split_ifs <;> norm_num
  · intro e i _ h
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨-, h2⟩, -⟩ := h
    have := pos_inr h2; omega
  · intro e i _ h
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨h1, -⟩, -⟩ := h
    exact pos_inr h1

lemma pcnt_le_one (hp : Function.Injective B.p) (hlen : ∀ e, 2 ≤ len e) (x y : VH B G len) :
    pcnt B G len x y ≤ 1 := by
  rcases x with a | ⟨e0, j⟩
  · rcases y with b | ⟨e0, j⟩
    · rw [pcnt_inl_inl hlen]; norm_num
    · rw [pcnt_symm]; exact pcnt_inr_le hp e0 j _
  · exact pcnt_inr_le hp e0 j _

end pcnt

/-- `H(G)` is a signed graph when `B` is one (and a graph when `B` is unsigned). -/
theorem AH_signed (hB : IsingMinusTwo.Gap.IsSigned B.A) (hp : Function.Injective B.p)
    (hlen : ∀ e, 2 ≤ len e) : IsingMinusTwo.Gap.IsSigned (AH B G len) := by
  obtain ⟨hs, hd, he⟩ := hB
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_⟩
  · unfold AH; rw [pcnt_symm]
    congr 1
    rcases x with ⟨u, a⟩ | _ <;> rcases y with ⟨v, b⟩ | _ <;> simp only [gadOf]
    by_cases h : u = v
    · subst h; simp [hs a b]
    · simp [h, Ne.symm h]
  · unfold AH; rw [pcnt_diag hp]
    rcases x with ⟨u, a⟩ | _ <;> simp [gadOf, hd]
  · unfold AH
    rcases x with ⟨u, a⟩ | ⟨e0, j⟩
    · rcases y with ⟨v, b⟩ | ⟨e1, j1⟩
      · rw [pcnt_inl_inl hlen]; simp only [gadOf, add_zero]
        split_ifs
        · exact he a b
        · simp
      · simp only [gadOf, zero_add]
        have h1 := pcnt_nonneg (B := B) (G := G) (len := len) (.inl (u, a)) (.inr ⟨e1, j1⟩)
        have h2 := pcnt_le_one hp hlen (B := B) (G := G) (len := len) (.inl (u, a)) (.inr ⟨e1, j1⟩)
        omega
    · simp only [gadOf, zero_add]
      have h1 := pcnt_nonneg (B := B) (G := G) (len := len) (.inr ⟨e0, j⟩) y
      have h2 := pcnt_le_one hp hlen (B := B) (G := G) (len := len) (.inr ⟨e0, j⟩) y
      omega

theorem AH_unsigned (hB : ∀ a b, B.A a b = 0 ∨ B.A a b = 1) (hp : Function.Injective B.p)
    (hlen : ∀ e, 2 ≤ len e) (x y : VH B G len) : AH B G len x y = 0 ∨ AH B G len x y = 1 := by
  unfold AH
  rcases x with ⟨u, a⟩ | ⟨e0, j⟩
  · rcases y with ⟨v, b⟩ | ⟨e1, j1⟩
    · rw [pcnt_inl_inl hlen]; simp only [gadOf, add_zero]
      split_ifs
      · exact hB a b
      · simp
    · simp only [gadOf, zero_add]
      have h1 := pcnt_nonneg (B := B) (G := G) (len := len) (.inl (u, a)) (.inr ⟨e1, j1⟩)
      have h2 := pcnt_le_one hp hlen (B := B) (G := G) (len := len) (.inl (u, a)) (.inr ⟨e1, j1⟩)
      omega
  · simp only [gadOf, zero_add]
    have h1 := pcnt_nonneg (B := B) (G := G) (len := len) (.inr ⟨e0, j⟩) y
    have h2 := pcnt_le_one hp hlen (B := B) (G := G) (len := len) (.inr ⟨e0, j⟩) y
    omega

/-! ### Decompositions of the quadratic form and of the frustration -/

section decomp

variable {B G len}

lemma qf_AH {R : Type*} [CommRing R] (f : VH B G len → R) :
    ∑ x, ∑ y, f x * (AH B G len x y : R) * f y =
      ∑ u, ∑ a, ∑ b, f (.inl (u, a)) * (B.A a b : R) * f (.inl (u, b)) +
      ∑ e, ∑ i ∈ range (len e), 2 * (f (pos B G len e i) * f (pos B G len e (i + 1))) := by
  have : ∀ x y, f x * (AH B G len x y : R) * f y =
      (gadOf B G len B.A x y : R) * (f x * f y) + (pcnt B G len x y : R) * (f x * f y) := by
    intro x y; unfold AH; push_cast; ring
  simp only [this, Finset.sum_add_distrib]
  rw [sum_gad, sum_pcnt]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring

lemma abs_AH (hlen : ∀ e, 2 ≤ len e) (x y : VH B G len) :
    |AH B G len x y| = gadOf B G len (fun a b => |B.A a b|) x y + pcnt B G len x y := by
  unfold AH
  rcases x with ⟨u, a⟩ | ⟨e0, j⟩
  · rcases y with ⟨v, b⟩ | ⟨e1, j1⟩
    · rw [pcnt_inl_inl hlen]; simp only [gadOf, add_zero]
      split_ifs <;> simp
    · simp only [gadOf, zero_add]; exact abs_of_nonneg (pcnt_nonneg _ _)
  · simp only [gadOf, zero_add]; exact abs_of_nonneg (pcnt_nonneg _ _)

/-- `Fq A s = Σ_{i,j} (|A_ij| + A_ij s_i s_j)`; for a signed graph it is `2 frust2 = 4 fr`. -/
def Fq {V : Type*} [Fintype V] (A : V → V → ℤ) (s : V → ℤ) : ℤ :=
  ∑ i, ∑ j, (|A i j| + A i j * s i * s j)

lemma Fq_eq_frust2 {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℤ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (s : V → ℤ) (hs : IsSpin s) :
    Fq A s = 2 * (frust2 A s : ℤ) := by
  unfold Fq frust2
  rw [Finset.card_filter]; push_cast
  rw [Finset.mul_sum, ← Fintype.sum_prod_type' (fun i j => |A i j| + A i j * s i * s j)]
  refine Finset.sum_congr rfl fun ij _ => ?_
  obtain ⟨i, j⟩ := ij
  rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
    rcases hA i j with h | h | h <;> simp [hi, hj, h]

lemma Fq_neg {V : Type*} [Fintype V] (A : V → V → ℤ) (s : V → ℤ) :
    Fq A (fun i => -s i) = Fq A s := by
  unfold Fq; congr 1; ext i; congr 1; ext j; ring

lemma Fq_AH (hlen : ∀ e, 2 ≤ len e) (s : VH B G len → ℤ) :
    Fq (AH B G len) s = ∑ u, Fq B.A (fun a => s (.inl (u, a))) +
      ∑ e, pathF (len e) (fun i => s (pos B G len e i)) := by
  unfold Fq pathF
  simp only [Finset.sum_add_distrib, abs_AH hlen]
  have h1 := sum_gad (B := B) (G := G) (len := len) (R := ℤ) (fun a b => |B.A a b|) (fun _ _ => 1)
  have h2 := sum_pcnt (B := B) (G := G) (len := len) (R := ℤ) (fun _ _ => 1)
  have h3 := qf_AH (B := B) (G := G) (len := len) (R := ℤ) s
  simp only [Int.cast_id, mul_one] at h1 h2 h3
  have h3' : ∑ x, ∑ y, AH B G len x y * s x * s y =
      ∑ x, ∑ y, s x * AH B G len x y * s y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1, h2, h3', h3]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have : ∀ u a b, s (.inl (u, a)) * B.A a b * s (.inl (u, b)) =
      B.A a b * s (.inl (u, a)) * s (.inl (u, b)) := fun _ _ _ => by ring
  simp only [this]
  have e2 : ∀ e, ∑ i ∈ range (len e), (2 * (1 + s (pos B G len e i) * s (pos B G len e (i + 1)))) =
      ∑ i ∈ range (len e), ((1 : ℤ) + 1) +
      ∑ i ∈ range (len e), 2 * (s (pos B G len e i) * s (pos B G len e (i + 1))) := by
    intro e; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [e2, Finset.sum_add_distrib]
  ring

lemma sumsq_VH {R : Type*} [CommRing R] (z : VH B G len → R) :
    ∑ x, z x ^ 2 = ∑ u, ∑ a, z (.inl (u, a)) ^ 2 +
      ∑ e, ∑ i ∈ range (len e - 1), z (pos B G len e (i + 1)) ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pos_mid e (by omega) (by omega)]
  rfl

end decomp

/-! ### The spectral bound -/

lemma ends_sum {R : Type*} [AddCommMonoid R] (F : Fin G.n × Fin 3 → R) :
    ∑ e, (F (G.ends (e, 0)) + F (G.ends (e, 1))) = ∑ u, ∑ i, F (u, i) := by
  rw [← Fintype.sum_prod_type' (fun u i => F (u, i))]
  rw [← G.bij.sum_comp F, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

lemma sum_range_p' {V : Type*} [Fintype V] [DecidableEq V] (p : Fin 3 → V)
    (hp : Function.Injective p) (x : V → ℝ) :
    ∑ i, (if i ∈ Set.range p then x i ^ 2 else 0) = ∑ k, x (p k) ^ 2 := by
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun i => i ∈ Set.range p) = Finset.univ.image p := by
    ext i; simp
  rw [this, Finset.sum_image (fun a _ b _ h => hp h)]

lemma ports_le {V : Type*} [Fintype V] [DecidableEq V] (p : Fin 3 → V)
    (hp : Function.Injective p) (x : V → ℝ) : ∑ k, x (p k) ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [← sum_range_p' p hp]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; positivity]

/-- **`thm:hard`, spectral part.** Let `B` be a signed gadget with distinct ports and
`T > T_B`. There is `L₀` such that for every port-labelled cubic multigraph `G` and all path
lengths `len e ≥ L₀`, the matrix `TI + A_{H(G)}` is positive definite, i.e.
`λ_min(A_{H(G)}) > -T` (see `spectral_lmin`). -/
theorem spectral (hA : IsingMinusTwo.Gap.IsSigned B.A) (hp : Function.Injective B.p) {T : ℝ}
    (hT : 2 < T) (hTB : thresh B.A B.p < T) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ (G : Cubic) (len : Fin G.m → ℕ), (∀ e, L₀ ≤ len e) →
      ∀ z : VH B G len → ℝ, z ≠ 0 →
        0 < qf (fun x y => (AH B G len x y : ℝ)) z + T * ∑ x, z x ^ 2 := by
  classical
  -- a point `T' < T` with `g_B(T') > 0`
  have hne : {T | 2 < T ∧ gPos B.A B.p T}.Nonempty := ⟨Fintype.card B.V + 3, by
    refine ⟨by have : (0 : ℝ) ≤ Fintype.card B.V := by positivity
               linarith, gPos_large B.A hA.2.2 B.p (by linarith)⟩⟩
  obtain ⟨T', ⟨hT'2, hgT'⟩, hT'T⟩ := exists_lt_of_csInf_lt hne hTB
  -- the margin `δ = λ_min(T'I + A_B - r D_P) > 0`
  haveI : Nonempty B.V := ⟨B.p 0⟩
  set M := gMat B.A B.p T'
  obtain ⟨x0, hx0, hq0⟩ := IsingMinusTwo.Gap.lmin_attained M
  have hx00 : x0 ≠ 0 := by
    intro h; have := hx0.out; simp [h] at this
  set δ := IsingMinusTwo.Gap.lmin M
  have hδ : 0 < δ := by rw [← hq0]; exact hgT' x0 hx00
  have hr0 := rT_pos hT'2.le
  have hr1 := rT_lt_one hT'2
  set δ' := min δ ((1 - rT T') / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ (1 - rT T') / 2 := min_le_right _ _
  set b := rT T' + δ'
  obtain ⟨L₀, hL₀1, hL₀⟩ := path_eventually hT'2 (show rT T' < b by linarith)
    (show b ≤ 1 by linarith)
  refine ⟨max L₀ 2, le_max_right _ _, fun G len hlen z hz => ?_⟩
  have hlen2 : ∀ e, 2 ≤ len e := fun e => le_trans (le_max_right _ _) (hlen e)
  -- gadget terms
  have hgad : ∀ w : B.V → ℝ, 0 ≤ ∑ a, ∑ b', w a * (B.A a b' : ℝ) * w b' + T' * ∑ a, w a ^ 2 -
      b * ∑ k, w (B.p k) ^ 2 := by
    intro w
    have h1 := IsingMinusTwo.Gap.lmin_le M w
    have h2 := qf_gMat B.A B.p T' w
    rw [sum_range_p' B.p hp] at h2
    have h3 := ports_le B.p hp w
    have h4 : 0 ≤ ∑ k, w (B.p k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have key : qf M w = ∑ a, ∑ b', w a * (B.A a b' : ℝ) * w b' + T' * ∑ a, w a ^ 2 -
        rT T' * ∑ k, w (B.p k) ^ 2 := h2
    have hS : 0 ≤ ∑ a, w a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have m1 : δ' * ∑ k, w (B.p k) ^ 2 ≤ δ' * ∑ a, w a ^ 2 := mul_le_mul_of_nonneg_left h3 hδ'0.le
    have m2 : δ' * ∑ a, w a ^ 2 ≤ δ * ∑ a, w a ^ 2 := mul_le_mul_of_nonneg_right hδ'1 hS
    have hb : b = rT T' + δ' := rfl
    rw [hb]; linarith
  -- path terms
  have hpath : ∀ e, 0 ≤ b * z (pos B G len e 0) ^ 2 + PQ T' (len e) (fun i => z (pos B G len e i)) +
      b * z (pos B G len e (len e)) ^ 2 :=
    fun e => hL₀ (len e) (le_trans (le_max_left _ _) (hlen e)) _
  have hsum := Finset.sum_nonneg (fun e (_ : e ∈ univ) => hpath e)
  have hsumg := Finset.sum_nonneg (fun u (_ : u ∈ univ) => hgad (fun a => z (.inl (u, a))))
  -- the decomposition
  have hdec : qf (fun x y => (AH B G len x y : ℝ)) z + T' * ∑ x, z x ^ 2 =
      ∑ u, (∑ a, ∑ b', z (.inl (u, a)) * (B.A a b' : ℝ) * z (.inl (u, b')) +
        T' * ∑ a, z (.inl (u, a)) ^ 2 - b * ∑ k, z (.inl (u, B.p k)) ^ 2) +
      ∑ e, (b * z (pos B G len e 0) ^ 2 + PQ T' (len e) (fun i => z (pos B G len e i)) +
        b * z (pos B G len e (len e)) ^ 2) := by
    unfold qf
    rw [qf_AH, sumsq_VH]
    have hends := ends_sum G (fun ui => z (.inl (ui.1, B.p ui.2)) ^ 2)
    simp only at hends
    have e0 : ∀ e, z (pos B G len e 0) = z (.inl (endV B G e 0)) := fun e => by rw [pos_zero]
    have e1 : ∀ e, z (pos B G len e (len e)) = z (.inl (endV B G e 1)) := fun e => by
      rw [pos_len e (by have := hlen2 e; omega)]
    have A1 : ∑ u, (∑ a, ∑ b', z (.inl (u, a)) * (B.A a b' : ℝ) * z (.inl (u, b')) +
        T' * ∑ a, z (.inl (u, a)) ^ 2 - b * ∑ k, z (.inl (u, B.p k)) ^ 2) =
        ∑ u, ∑ a, ∑ b', z (.inl (u, a)) * (B.A a b' : ℝ) * z (.inl (u, b')) +
        T' * ∑ u, ∑ a, z (.inl (u, a)) ^ 2 - b * ∑ u, ∑ k, z (.inl (u, B.p k)) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have A2 : ∑ e, (b * z (pos B G len e 0) ^ 2 + PQ T' (len e) (fun i => z (pos B G len e i)) +
        b * z (pos B G len e (len e)) ^ 2) = ∑ e, PQ T' (len e) (fun i => z (pos B G len e i)) +
        b * ∑ e, (z (.inl (endV B G e 0)) ^ 2 + z (.inl (endV B G e 1)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [e0, e1]; ring
    have A3 : ∑ e, PQ T' (len e) (fun i => z (pos B G len e i)) =
        T' * ∑ e, ∑ i ∈ range (len e - 1), z (pos B G len e (i + 1)) ^ 2 +
        ∑ e, ∑ i ∈ range (len e), 2 * (z (pos B G len e i) * z (pos B G len e (i + 1))) := by
      simp only [PQ, Finset.mul_sum, Finset.sum_add_distrib]
    have A4 : ∑ e, (z (.inl (endV B G e 0)) ^ 2 + z (.inl (endV B G e 1)) ^ 2) =
        ∑ u, ∑ k, z (.inl (u, B.p k)) ^ 2 := hends
    rw [A1, A2, A3, A4]
    ring
  have hS : 0 < ∑ x, z x ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hi' : z i ≠ 0 := by simpa using hi
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => z i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have : 0 ≤ qf (fun x y => (AH B G len x y : ℝ)) z + T' * ∑ x, z x ^ 2 := by
    rw [hdec]; linarith
  nlinarith

/-! ### The cost of `H(G)` -/

lemma gadget_dev (a0 a1 a2 x0 x1 x2 : ℤ) (ha0 : a0 = 1 ∨ a0 = -1) (ha1 : a1 = 1 ∨ a1 = -1)
    (ha2 : a2 = 1 ∨ a2 = -1) (hx0 : x0 = 1 ∨ x0 = -1) (hx1 : x1 = 1 ∨ x1 = -1)
    (hx2 : x2 = 1 ∨ x2 = -1) :
    let σ : ℤ := if 0 < a0 * x0 + a1 * x1 + a2 * x2 then 1 else -1
    let d : ℤ := (if a0 = σ * x0 then 0 else 1) + (if a1 = σ * x1 then 0 else 1) +
      (if a2 = σ * x2 then 0 else 1)
    d ≤ 1 ∧ (d ≠ 0 → (a0 ≠ x0 ∨ a1 ≠ x1 ∨ a2 ≠ x2) ∧ (a0 ≠ -x0 ∨ a1 ≠ -x1 ∨ a2 ≠ -x2)) := by
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
    rcases hx0 with rfl | rfl <;> rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
    norm_num

lemma edge_ineq (y0 yL su sv xi xj : ℤ) (h0 : y0 = 1 ∨ y0 = -1) (hL : yL = 1 ∨ yL = -1)
    (hu : su = 1 ∨ su = -1) (hv : sv = 1 ∨ sv = -1) (hi : xi = 1 ∨ xi = -1)
    (hj : xj = 1 ∨ xj = -1) :
    (if su = sv then (1 : ℤ) else 0) - (if y0 = su * xi then 0 else 1) -
      (if yL = sv * xj then 0 else 1) ≤ (if yL = -(xi * xj) * y0 then 0 else 1) := by
  rcases h0 with rfl | rfl <;> rcases hL with rfl | rfl <;> rcases hu with rfl | rfl <;>
    rcases hv with rfl | rfl <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    norm_num

lemma edge_eq (su sv xi xj : ℤ) (hu : su = 1 ∨ su = -1) (hv : sv = 1 ∨ sv = -1)
    (hi : xi = 1 ∨ xi = -1) (hj : xj = 1 ∨ xj = -1) :
    (if sv * xj = -(xi * xj) * (su * xi) then (0 : ℤ) else 1) = if su = sv then 1 else 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hi with rfl | rfl <;>
    rcases hj with rfl | rfl <;> norm_num

section cost

variable {B G len}
variable (xs : Fin 3 → ℤ) (C0 : ℤ) (sst : B.V → ℤ)

/-- The back map: the cut of `G` read from a colouring of `H` (majority vote of the three ports
of each gadget against the pattern `x*`). -/
def backMap (s : VH B G len → ℤ) (u : Fin G.n) : ℤ :=
  if 0 < ∑ i : Fin 3, s (.inl (u, B.p i)) * xs i then 1 else -1

lemma uncut_eq (σ : Fin G.n → ℤ) :
    (G.uncut σ : ℤ) = ∑ e, if σ (G.ends (e, 0)).1 = σ (G.ends (e, 1)).1 then 1 else 0 := by
  unfold Cubic.uncut; rw [Finset.card_filter]; push_cast; rfl

/-- **`thm:hard`, cost, lower bound (with the back map).** For every colouring `s` of `H(G)`,
`Fq_H(s) ≥ n·C₀ + 4·uncut_G(σ(s))` where `σ = backMap s` (`Fq = 4 fr` for signed graphs). -/
theorem cost_lower (hp : Function.Injective B.p) (hlen : ∀ e, 2 ≤ len e)
    (hxs : ∀ i, xs i = 1 ∨ xs i = -1)
    (hmin : ∀ s, IsSpin s → C0 ≤ Fq B.A s)
    (hgap : ∀ s, IsSpin s → (∃ i, s (B.p i) ≠ xs i) → (∃ i, s (B.p i) ≠ -xs i) →
      C0 + 4 ≤ Fq B.A s)
    (hpar : ∀ e, (-1 : ℤ) ^ len e = -(xs (G.ends (e, 0)).2 * xs (G.ends (e, 1)).2))
    (s : VH B G len → ℤ) (hs : IsSpin s) :
    G.n * C0 + 4 * (G.uncut (backMap xs s) : ℤ) ≤ Fq (AH B G len) s := by
  set σ := backMap xs s with hσ
  have hσs : ∀ u, σ u = 1 ∨ σ u = -1 := fun u => by
    rw [hσ]; unfold backMap; split_ifs <;> simp
  let dv : Fin G.n × Fin 3 → ℤ := fun ui =>
    if s (.inl (ui.1, B.p ui.2)) = σ ui.1 * xs ui.2 then 0 else 1
  -- gadgets
  have hg : ∀ u, C0 + 4 * ∑ i, dv (u, i) ≤ Fq B.A (fun a => s (.inl (u, a))) := by
    intro u
    have hd := gadget_dev (s (.inl (u, B.p 0))) (s (.inl (u, B.p 1))) (s (.inl (u, B.p 2)))
      (xs 0) (xs 1) (xs 2) (hs _) (hs _) (hs _) (hxs 0) (hxs 1) (hxs 2)
    have hσu : σ u = if 0 < s (.inl (u, B.p 0)) * xs 0 + s (.inl (u, B.p 1)) * xs 1 +
        s (.inl (u, B.p 2)) * xs 2 then 1 else -1 := by
      rw [hσ]; unfold backMap; rw [Fin.sum_univ_three]
    simp only [← hσu] at hd
    have hsum : ∑ i, dv (u, i) = (if s (.inl (u, B.p 0)) = σ u * xs 0 then 0 else 1) +
        (if s (.inl (u, B.p 1)) = σ u * xs 1 then 0 else 1) +
        (if s (.inl (u, B.p 2)) = σ u * xs 2 then 0 else 1) := by
      rw [Fin.sum_univ_three]
    rw [hsum]
    obtain ⟨hd1, hd2⟩ := hd
    have hspin : IsSpin (fun a => s (.inl (u, a))) := fun a => hs _
    by_cases h0 : (if s (.inl (u, B.p 0)) = σ u * xs 0 then (0 : ℤ) else 1) +
        (if s (.inl (u, B.p 1)) = σ u * xs 1 then 0 else 1) +
        (if s (.inl (u, B.p 2)) = σ u * xs 2 then 0 else 1) = 0
    · rw [h0]; linarith [hmin _ hspin]
    · obtain ⟨hA, hB'⟩ := hd2 h0
      have := hgap _ hspin
        (by rcases hA with h | h | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩])
        (by rcases hB' with h | h | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩])
      have hnn : 0 ≤ (if s (.inl (u, B.p 0)) = σ u * xs 0 then (0 : ℤ) else 1) +
        (if s (.inl (u, B.p 1)) = σ u * xs 1 then 0 else 1) +
        (if s (.inl (u, B.p 2)) = σ u * xs 2 then 0 else 1) := by
        split_ifs <;> norm_num
      have : (if s (.inl (u, B.p 0)) = σ u * xs 0 then (0 : ℤ) else 1) +
        (if s (.inl (u, B.p 1)) = σ u * xs 1 then 0 else 1) +
        (if s (.inl (u, B.p 2)) = σ u * xs 2 then 0 else 1) = 1 := by omega
      rw [this]; linarith
  -- paths
  have hpath : ∀ e, 4 * ((if σ (G.ends (e, 0)).1 = σ (G.ends (e, 1)).1 then (1 : ℤ) else 0) -
      dv (G.ends (e, 0)) - dv (G.ends (e, 1))) ≤ pathF (len e) (fun i => s (pos B G len e i)) := by
    intro e
    have h1 := pathF_ge (len e) (fun i => s (pos B G len e i)) (fun i => hs _)
    simp only [pos_zero, pos_len e (show len e ≠ 0 by have := hlen e; omega)] at h1
    rw [hpar e] at h1
    have h2 := edge_ineq (s (.inl (endV B G e 0))) (s (.inl (endV B G e 1)))
      (σ (G.ends (e, 0)).1) (σ (G.ends (e, 1)).1) (xs (G.ends (e, 0)).2) (xs (G.ends (e, 1)).2)
      (hs _) (hs _) (hσs _) (hσs _) (hxs _) (hxs _)
    simp only [dv]
    unfold endV at h1 h2
    linarith
  rw [Fq_AH hlen]
  have hdev : ∑ e, (dv (G.ends (e, 0)) + dv (G.ends (e, 1))) = ∑ u, ∑ i, dv (u, i) :=
    ends_sum G dv
  have S1 := Finset.sum_le_sum (fun u (_ : u ∈ univ) => hg u)
  have S2 := Finset.sum_le_sum (fun e (_ : e ∈ univ) => hpath e)
  rw [uncut_eq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at S1 S2 hdev ⊢
  linarith

/-- The colouring of `H(G)` built from a cut `σ` of `G`: `σ_u s*` on `B_u`, alternating paths. -/
def liftMap (σ : Fin G.n → ℤ) : VH B G len → ℤ
  | .inl (u, a) => σ u * sst a
  | .inr ⟨e, j⟩ => (-1) ^ (j.val + 1) * (σ (G.ends (e, 0)).1 * xs (G.ends (e, 0)).2)

/-- **`thm:hard`, cost, upper bound.** For every cut `σ` of `G`, the colouring `liftMap σ`
of `H(G)` has `Fq_H = n·C₀ + 4·uncut_G(σ)`. -/
theorem cost_upper (hlen : ∀ e, 2 ≤ len e)
    (hxs : ∀ i, xs i = 1 ∨ xs i = -1) (hsst : IsSpin sst) (hsp : ∀ i, sst (B.p i) = xs i)
    (hC0 : Fq B.A sst = C0)
    (hpar : ∀ e, (-1 : ℤ) ^ len e = -(xs (G.ends (e, 0)).2 * xs (G.ends (e, 1)).2))
    (σ : Fin G.n → ℤ) (hσ : ∀ u, σ u = 1 ∨ σ u = -1) :
    IsSpin (liftMap (len := len) xs sst σ) ∧
    Fq (AH B G len) (liftMap xs sst σ) = G.n * C0 + 4 * (G.uncut σ : ℤ) := by
  have hspin : IsSpin (liftMap (len := len) xs sst σ) := by
    intro x
    rcases x with ⟨u, a⟩ | ⟨e, j⟩
    · rcases hσ u with h | h <;> rcases hsst a with h' | h' <;> simp [liftMap, h, h']
    · rcases hσ (G.ends (e, 0)).1 with h | h <;> rcases hxs (G.ends (e, 0)).2 with h' | h' <;>
        rcases neg_one_pow_eq_or ℤ (j.val + 1) with hp | hp <;> simp [liftMap, h, h', hp]
  refine ⟨hspin, ?_⟩
  rw [Fq_AH hlen, uncut_eq]
  have hg : ∀ u, Fq B.A (fun a => liftMap (len := len) xs sst σ (.inl (u, a))) = C0 := by
    intro u
    rcases hσ u with h | h
    · simp only [liftMap, h, one_mul]; exact hC0
    · simp only [liftMap, h, neg_one_mul]; rw [Fq_neg]; exact hC0
  have hp : ∀ e, pathF (len e) (fun i => liftMap (len := len) xs sst σ (pos B G len e i)) =
      4 * if σ (G.ends (e, 0)).1 = σ (G.ends (e, 1)).1 then 1 else 0 := by
    intro e
    have hL : len e ≠ 0 := by have := hlen e; omega
    rw [pathF_alt (len e) (by omega) _ (hspin _) (hspin _)]
    · simp only [pos_zero, pos_len e hL, liftMap, endV, hsp]
      rw [hpar e, edge_eq _ _ _ _ (hσ _) (hσ _) (hxs _) (hxs _)]
    · intro i hi0 hiL
      rw [pos_mid e hi0 hiL, pos_zero]
      simp only [liftMap, endV, hsp]
      congr 2; omega
  simp only [hg, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

end cost

/-! ### Rigidity in the form used above -/

lemma sum_symm_even {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → ℤ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∃ c, ∑ i, ∑ j, f i j = 2 * c := by
  classical
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine ⟨∑ i, ∑ j, if i < j then f i j else 0, ?_⟩
  have h1 : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hd]
    · simp [h, not_lt.mpr h.le]
  have h2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
  calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = _ := by simp only [Finset.sum_add_distrib]; rw [h2]; ring

lemma frust2_even {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℤ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) (s : V → ℤ) :
    ∃ c, (frust2 A s : ℤ) = 2 * c := by
  have : (frust2 A s : ℤ) = ∑ i, ∑ j, (if A i j * s i * s j = 1 then 1 else 0) := by
    unfold frust2; rw [Finset.card_filter]; push_cast
    rw [← Fintype.sum_prod_type' (fun i j => if A i j * s i * s j = 1 then (1 : ℤ) else 0)]
  rw [this]
  apply sum_symm_even
  · intro i j; rw [hs i j]; congr 2; ring
  · intro i; simp [hd]

/-- Spins as Boolean functions (to minimise over a finite type). -/
def ofBool {V : Type*} (b : V → Bool) : V → ℤ := fun v => if b v then 1 else -1

lemma ofBool_spin {V : Type*} (b : V → Bool) : IsSpin (ofBool b) := fun v => by
  unfold ofBool; split_ifs <;> simp

lemma spin_ofBool {V : Type*} {s : V → ℤ} (hs : IsSpin s) : ∃ b, s = ofBool b :=
  ⟨fun v => decide (s v = 1), funext fun v => by
    unfold ofBool; rcases hs v with h | h <;> simp [h]⟩

lemma frust2_neg {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℤ) (s : V → ℤ) :
    frust2 A (fun v => -s v) = frust2 A s := by
  unfold frust2; congr 1; ext ij; simp

/-- From `IsRigid` (`def:gadget`) to the data used by `cost_lower`/`cost_upper`: a pattern `x*`
of `±1`'s, an optimal colouring `s*` showing `x*`, `C₀ = Fq_B(s*) = min Fq_B`, and the gap
`Fq_B(s) ≥ C₀ + 4` (one more frustrated edge) for colourings with a mixed port pattern. -/
theorem rigid_data (hA : IsingMinusTwo.Gap.IsSigned B.A) (hrig : IsRigid B.A B.p) :
    ∃ (xs : Fin 3 → ℤ) (sst : B.V → ℤ), (∀ i, xs i = 1 ∨ xs i = -1) ∧ IsSpin sst ∧
      (∀ i, sst (B.p i) = xs i) ∧ (∀ s, IsSpin s → Fq B.A sst ≤ Fq B.A s) ∧
      (∀ s, IsSpin s → (∃ i, s (B.p i) ≠ xs i) → (∃ i, s (B.p i) ≠ -xs i) →
        Fq B.A sst + 4 ≤ Fq B.A s) := by
  obtain ⟨x, hx⟩ := hrig
  obtain ⟨b0, -, hb0⟩ := Finset.exists_min_image Finset.univ (fun b : B.V → Bool =>
    frust2 B.A (ofBool b)) Finset.univ_nonempty
  have hopt0 : ∀ s, IsSpin s → frust2 B.A (ofBool b0) ≤ frust2 B.A s := by
    intro s hs; obtain ⟨b, rfl⟩ := spin_ofBool hs; exact hb0 b (Finset.mem_univ _)
  -- choose the sign so that `s*` shows `x`
  have key : ∃ sst : B.V → ℤ, IsSpin sst ∧ (∀ i, sst (B.p i) = x i) ∧
      ∀ s, IsSpin s → frust2 B.A sst ≤ frust2 B.A s := by
    rcases hx (ofBool b0) (ofBool_spin b0) hopt0 with h | h
    · exact ⟨_, ofBool_spin b0, h, hopt0⟩
    · refine ⟨fun v => -ofBool b0 v, fun v => ?_, fun i => by simp [h i], ?_⟩
      · rcases ofBool_spin b0 v with h' | h' <;> simp [h']
      · intro s hs; rw [frust2_neg]; exact hopt0 s hs
  obtain ⟨sst, hsst, hsp, hopt⟩ := key
  have hFq : ∀ s, IsSpin s → Fq B.A s = 2 * (frust2 B.A s : ℤ) :=
    fun s hs => Fq_eq_frust2 B.A hA.2.2 s hs
  refine ⟨x, sst, fun i => by rw [← hsp i]; exact hsst _, hsst, hsp, ?_, ?_⟩
  · intro s hs; rw [hFq s hs, hFq sst hsst]; have := hopt s hs; omega
  · intro s hs ⟨i, hi⟩ ⟨j, hj⟩
    have hlt : frust2 B.A sst < frust2 B.A s := by
      rcases (hopt s hs).lt_or_eq with h | h
      · exact h
      · exfalso
        rcases hx s hs (fun s' hs' => h ▸ hopt s' hs') with h' | h'
        · exact hi (h' i)
        · exact hj (h' j)
    obtain ⟨c1, hc1⟩ := frust2_even B.A hA.1 hA.2.1 s
    obtain ⟨c2, hc2⟩ := frust2_even B.A hA.1 hA.2.1 sst
    rw [hFq s hs, hFq sst hsst]
    have : (frust2 B.A sst : ℤ) < frust2 B.A s := by exact_mod_cast hlt
    omega

/-! ### `thm:hard` -/

/-- Path lengths of `thm:hard`: `L₀` or `L₀ + 1`, odd iff `x*_p = x*_q`. -/
def lenOf (G : Cubic) (xs : Fin 3 → ℤ) (L₀ : ℕ) (e : Fin G.m) : ℕ :=
  if (L₀ % 2 = 1 ↔ xs (G.ends (e, 0)).2 = xs (G.ends (e, 1)).2) then L₀ else L₀ + 1

lemma lenOf_par (G : Cubic) (xs : Fin 3 → ℤ) (hxs : ∀ i, xs i = 1 ∨ xs i = -1) (L₀ : ℕ)
    (e : Fin G.m) :
    (-1 : ℤ) ^ lenOf G xs L₀ e = -(xs (G.ends (e, 0)).2 * xs (G.ends (e, 1)).2) ∧
    (lenOf G xs L₀ e % 2 = 1 ↔ xs (G.ends (e, 0)).2 = xs (G.ends (e, 1)).2) := by
  unfold lenOf
  rcases Nat.mod_two_eq_zero_or_one L₀ with h | h <;>
    rcases hxs (G.ends (e, 0)).2 with h1 | h1 <;> rcases hxs (G.ends (e, 1)).2 with h2 | h2 <;>
    simp [h, h1, h2, pow_succ, Nat.add_mod, neg_one_pow_eq_pow_mod_two (R := ℤ) (n := L₀)]

lemma card_VH (G : Cubic) (len : Fin G.m → ℕ) :
    Fintype.card (VH B G len) = G.n * Fintype.card B.V + ∑ e, (len e - 1) := by
  simp [VH, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]

lemma cubic_count (G : Cubic) : 2 * G.m = 3 * G.n := by
  have := Fintype.card_of_bijective G.bij
  simp [Fintype.card_prod] at this; linarith

/-- **`thm:hard`.** Let `B` be a rigid signed gadget with distinct ports and `T > T_B`. There is
`L₀ ≥ 2` such that for every port-labelled cubic multigraph `G` on `n` vertices, the graph
`H = H(G)` (copies of `B`, each edge replaced by a positive path of length `L₀` or `L₀+1`, odd
iff `x*_p = x*_q`) satisfies:
* `H` is a signed graph (a graph if `B` is unsigned, see `AH_unsigned`);
* `TI + A_H ≻ 0`, i.e. `λ_min(A_H) > -T`;
* with `m₀ = min frust2_B` (`= 2 c₀`; `frust2` counts ordered pairs, i.e. twice the edges):
  every colouring `s` of `H` has `frust2_H(s) ≥ n m₀ + 2·uncut_G(σ(s))` for the explicit back map
  `σ = backMap`, and every cut `σ` of `G` lifts to a colouring with
  `frust2_H = n m₀ + 2·uncut_G(σ)`; hence `min fr_H = n c₀ + c(G)`, and
  `uncut_G(σ(s)) - uncut_G(σ') ≤ fr_H(s) - fr_H(lift σ')` (the L-reduction inequality, `β = 1`);
* `|V(H)| = n|V(B)| + Σ_e (len e - 1) ≤ n|V(B)| + m L₀` with `2m = 3n` (linear size).
The degree bound `Δ(H) ≤ Δ*(B)` is in `I_ThmD`. -/
theorem thm_hard (hA : IsingMinusTwo.Gap.IsSigned B.A) (hp : Function.Injective B.p)
    (hrig : IsRigid B.A B.p) {T : ℝ} (hT : 2 < T) (hTB : thresh B.A B.p < T) :
    ∃ (xs : Fin 3 → ℤ) (m₀ L₀ : ℕ), 2 ≤ L₀ ∧ (∀ i, xs i = 1 ∨ xs i = -1) ∧
      (∃ s, IsSpin s ∧ frust2 B.A s = m₀) ∧ (∀ s, IsSpin s → m₀ ≤ frust2 B.A s) ∧
      ∀ G : Cubic,
        (∀ e, lenOf G xs L₀ e = L₀ ∨ lenOf G xs L₀ e = L₀ + 1) ∧
        (∀ e, (lenOf G xs L₀ e % 2 = 1 ↔ xs (G.ends (e, 0)).2 = xs (G.ends (e, 1)).2)) ∧
        IsingMinusTwo.Gap.IsSigned (AH B G (lenOf G xs L₀)) ∧
        (∀ z : VH B G (lenOf G xs L₀) → ℝ, z ≠ 0 →
          0 < qf (fun x y => (AH B G (lenOf G xs L₀) x y : ℝ)) z + T * ∑ x, z x ^ 2) ∧
        (∀ s, IsSpin s → G.n * m₀ + 2 * G.uncut (backMap xs s) ≤
          frust2 (AH B G (lenOf G xs L₀)) s) ∧
        (∀ σ : Fin G.n → ℤ, (∀ u, σ u = 1 ∨ σ u = -1) →
          ∃ s, IsSpin s ∧ frust2 (AH B G (lenOf G xs L₀)) s = G.n * m₀ + 2 * G.uncut σ) ∧
        Fintype.card (VH B G (lenOf G xs L₀)) ≤ G.n * Fintype.card B.V + G.m * L₀ ∧
        2 * G.m = 3 * G.n := by
  obtain ⟨xs, sst, hxs, hsst, hsp, hmin, hgap⟩ := rigid_data B hA hrig
  obtain ⟨L₁, hL₁, hspec⟩ := spectral B hA hp hT hTB
  have hFq : ∀ {V : Type} [Fintype V] [DecidableEq V] (A : V → V → ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) → ∀ s, IsSpin s →
      Fq A s = 2 * (frust2 A s : ℤ) := fun A hA s hs => Fq_eq_frust2 A hA s hs
  refine ⟨xs, frust2 B.A sst, L₁, hL₁, hxs, ⟨sst, hsst, rfl⟩, ?_, fun G => ?_⟩
  · intro s hs; have := hmin s hs; rw [hFq _ hA.2.2 s hs, hFq _ hA.2.2 sst hsst] at this
    exact_mod_cast (by linarith : (frust2 B.A sst : ℤ) ≤ frust2 B.A s)
  set len := lenOf G xs L₁
  have hlenL : ∀ e, L₁ ≤ len e := fun e => by
    show L₁ ≤ lenOf G xs L₁ e; unfold lenOf; split_ifs <;> omega
  have hlen2 : ∀ e, 2 ≤ len e := fun e => le_trans hL₁ (hlenL e)
  have hpar := fun e => (lenOf_par G xs hxs L₁ e)
  have hH := AH_signed B G len hA hp hlen2
  have hlo : ∀ e, len e = L₁ ∨ len e = L₁ + 1 := fun e => by
    show lenOf G xs L₁ e = L₁ ∨ lenOf G xs L₁ e = L₁ + 1
    unfold lenOf; split_ifs <;> simp
  refine ⟨hlo, fun e => (hpar e).2, hH,
    hspec G len hlenL, ?_, ?_, ?_, cubic_count G⟩
  · intro s hs
    have := cost_lower xs (Fq B.A sst) hp hlen2 hxs hmin hgap (fun e => (hpar e).1) s hs
    rw [hFq _ hH.2.2 s hs, hFq _ hA.2.2 sst hsst] at this
    have : ((G.n * frust2 B.A sst + 2 * G.uncut (backMap xs s) : ℕ) : ℤ) ≤
        frust2 (AH B G len) s := by push_cast; linarith
    exact_mod_cast this
  · intro σ hσ
    obtain ⟨hsp', hc⟩ := cost_upper (len := len) xs (Fq B.A sst) sst hlen2 hxs hsst hsp rfl
      (fun e => (hpar e).1) σ hσ
    refine ⟨_, hsp', ?_⟩
    rw [hFq _ hH.2.2 _ hsp', hFq _ hA.2.2 sst hsst] at hc
    have : (frust2 (AH B G len) (liftMap xs sst σ) : ℤ) =
        ((G.n * frust2 B.A sst + 2 * G.uncut σ : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · rw [card_VH]
    have : ∑ e, (len e - 1) ≤ ∑ _e : Fin G.m, L₁ := Finset.sum_le_sum fun e _ => by
      show lenOf G xs L₁ e - 1 ≤ L₁; unfold lenOf; split_ifs <;> omega
    simp at this; linarith

end IsingMinusTwo.Hard

#print axioms IsingMinusTwo.Hard.spectral
#print axioms IsingMinusTwo.Hard.cost_lower
#print axioms IsingMinusTwo.Hard.cost_upper
#print axioms IsingMinusTwo.Hard.thm_hard
