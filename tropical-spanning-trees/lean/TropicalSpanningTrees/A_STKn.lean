/-
# Article A1 — the complete graph `K_n`: edges, triangles, Hamiltonian paths, `lem:density`
-/
import TropicalSpanningTrees.A_STCirc

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace TropicalSpanningTrees.A

/-- Edges of `K_n`: unordered pairs of distinct vertices of `Fin n`. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

variable {n : ℕ}

/-- The edge `ab`. -/
def edge {a b : Fin n} (h : a ≠ b) : Edge n := ⟨s(a, b), by simpa using h⟩

theorem edge_comm {a b : Fin n} (h : a ≠ b) : edge h = edge (Ne.symm h) := by
  unfold edge; congr 1; exact Sym2.eq_swap

theorem edge_inj {a b c d : Fin n} (h : a ≠ b) (h' : c ≠ d) :
    edge h = edge h' ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edge; rw [Subtype.mk.injEq, Sym2.eq_iff]

theorem card_edge : Fintype.card (Edge n) = n.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Value of an edge function on the ordered pair `(a, b)` (`0` on the diagonal). -/
def pv (p : Edge n → ℝ) (a b : Fin n) : ℝ := if h : a = b then 0 else p (edge h)

theorem pv_comm (p : Edge n → ℝ) (a b : Fin n) : pv p a b = pv p b a := by
  unfold pv
  by_cases h : a = b
  · subst h; rfl
  · rw [dif_neg h, dif_neg (Ne.symm h), edge_comm]

/-- Ordered pairs of distinct vertices versus edges: `∑_{a ≠ b} f(ab) = 2 ∑_e f(e)`. -/
theorem sum_pairs (f : Edge n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, (if h : a = b then 0 else f (edge h)) = 2 * ∑ e : Edge n, f e := by
  have key : ∀ e : Edge n, ∑ a : Fin n, ∑ b : Fin n,
      (if h : a = b then 0 else (if edge h = e then f e else 0)) = 2 * f e := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa using he
      have hrow : ∀ a : Fin n, ∑ b : Fin n,
          (if h : a = b then 0 else (if edge h = ⟨s(x, y), he⟩ then f ⟨s(x, y), he⟩ else 0)) =
          (if a = x then f ⟨s(x, y), he⟩ else 0) + (if a = y then f ⟨s(x, y), he⟩ else 0) := by
        intro a
        have : ∀ b : Fin n, (if h : a = b then 0 else
            (if edge h = ⟨s(x, y), he⟩ then f ⟨s(x, y), he⟩ else 0)) =
            (if a = x ∧ b = y then f ⟨s(x, y), he⟩ else 0) +
              (if a = y ∧ b = x then f ⟨s(x, y), he⟩ else 0) := by
          intro b
          by_cases hab : a = b
          · subst hab
            have h1 : ¬ (a = x ∧ a = y) := fun h => hxy (h.1 ▸ h.2)
            have h2 : ¬ (a = y ∧ a = x) := fun h => hxy (h.2 ▸ h.1)
            simp [h1, h2]
          · rw [dif_neg hab]
            have : (edge hab = ⟨s(x, y), he⟩) ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
              unfold edge; rw [Subtype.mk.injEq, Sym2.eq_iff]
            by_cases h1 : a = x ∧ b = y
            · have h2 : ¬ (a = y ∧ b = x) := fun h => hxy (h1.1 ▸ h.1)
              rw [if_pos (this.2 (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
            · by_cases h2 : a = y ∧ b = x
              · rw [if_pos (this.2 (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
              · have h3 : ¬ edge hab = ⟨s(x, y), he⟩ := fun h => (this.1 h).elim h1 h2
                simp only [h3, h1, h2, if_false]; simp
        rw [sum_congr rfl fun b _ => this b, sum_add_distrib]
        have hs : ∀ (P : Prop) [Decidable P] (z : Fin n),
            ∑ b : Fin n, (if P ∧ b = z then f ⟨s(x, y), he⟩ else 0) =
              if P then f ⟨s(x, y), he⟩ else 0 := by
          intro P _ z; by_cases hP : P <;> simp [hP]
        rw [hs, hs]
      rw [sum_congr rfl fun a _ => hrow a, sum_add_distrib]
      simp; ring
  calc ∑ a : Fin n, ∑ b : Fin n, (if h : a = b then 0 else f (edge h))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ e : Edge n,
          (if h : a = b then 0 else (if edge h = e then f e else 0)) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        by_cases hab : a = b
        · simp [hab]
        · simp only [dif_neg hab]; rw [Fintype.sum_ite_eq]
    _ = ∑ e : Edge n, ∑ a : Fin n, ∑ b : Fin n,
          (if h : a = b then 0 else (if edge h = e then f e else 0)) := by
        conv_lhs => arg 2; ext a; rw [sum_comm]
        rw [sum_comm]
    _ = 2 * ∑ e : Edge n, f e := by rw [mul_sum]; exact sum_congr rfl fun e _ => key e


/-! ### Triangles and forbidden ordered triples -/

/-- `E(S)`: the edges with both ends in `S`. -/
def edgesIn (S : Finset (Fin n)) : Finset (Edge n) := univ.filter (fun e => ∀ v ∈ e.1, v ∈ S)

/-- An ordered triple `(a, b, c)` of distinct vertices is forbidden for the profile `(p, μ)` if
`p_{ab} + p_{bc} ≠ μ({ab, bc, ca})`. -/
def Forb (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) (a b c : Fin n) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ pv p a b + pv p b c ≠ μ (edgesIn {a, b, c})

/-- `[ab red, bc blue]` for distinct `a, b, c`. -/
def X3 (p : Edge n → ℝ) (a b c : Fin n) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ 0 < pv p a b ∧ ¬ 0 < pv p b c

open Classical in
noncomputable def ifb (P : Prop) : ℕ := if P then 1 else 0

theorem ifb_le_one (P : Prop) : ifb P ≤ 1 := by unfold ifb; split_ifs <;> simp

theorem ifb_pos {P : Prop} (h : P) : ifb P = 1 := by unfold ifb; simp [h]

theorem ifb_neg {P : Prop} (h : ¬ P) : ifb P = 0 := by unfold ifb; simp [h]

theorem six_real (P1 P2 P3 M : ℝ) :
    ifb (0 < P1 ∧ ¬0 < P2) + ifb (0 < P3 ∧ ¬0 < P2) + ifb (0 < P1 ∧ ¬0 < P3) +
      ifb (0 < P2 ∧ ¬0 < P3) + ifb (0 < P3 ∧ ¬0 < P1) + ifb (0 < P2 ∧ ¬0 < P1) ≤
    ifb (¬P1 + P2 = M) + ifb (¬P3 + P2 = M) + ifb (¬P1 + P3 = M) + ifb (¬P2 + P3 = M) +
      ifb (¬P3 + P1 = M) + ifb (¬P2 + P1 = M) := by
  have hle : ifb (0 < P1 ∧ ¬0 < P2) + ifb (0 < P3 ∧ ¬0 < P2) + ifb (0 < P1 ∧ ¬0 < P3) +
      ifb (0 < P2 ∧ ¬0 < P3) + ifb (0 < P3 ∧ ¬0 < P1) + ifb (0 < P2 ∧ ¬0 < P1) ≤ 2 := by
    by_cases r1 : 0 < P1 <;> by_cases r2 : 0 < P2 <;> by_cases r3 : 0 < P3 <;>
      simp [r1, r2, r3, ifb_pos, ifb_neg]
  by_cases h1 : P1 + P2 = M
  · by_cases h2 : P3 + P2 = M
    · by_cases h3 : P1 + P3 = M
      · -- no forbidden pair: `p` is constant on the triangle, so the left side vanishes
        have e1 : P1 = P3 := by linarith
        have e2 : P2 = P3 := by linarith
        subst e1; subst e2; simp [ifb_neg]
      · have := ifb_pos h3
        have : ifb (¬P3 + P1 = M) = 1 := ifb_pos (by rwa [add_comm])
        omega
    · have := ifb_pos h2
      have : ifb (¬P2 + P3 = M) = 1 := ifb_pos (by rwa [add_comm])
      omega
  · have := ifb_pos h1
    have : ifb (¬P2 + P1 = M) = 1 := ifb_pos (by rwa [add_comm])
    omega

/-- The pointwise inequality behind the count of forbidden triples: on the six orderings of
`{a, b, c}`, there are at least as many forbidden ones as orderings with `ab` red and `bc` blue
(a two-coloured triangle has exactly two of the latter and, by `lem:circuit`, at least two of the
former). -/
theorem six_le (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) (a b c : Fin n) :
    ifb (X3 p a b c) + ifb (X3 p a c b) + ifb (X3 p b a c) + ifb (X3 p b c a) + ifb (X3 p c a b) +
      ifb (X3 p c b a) ≤
    ifb (Forb p μ a b c) + ifb (Forb p μ a c b) + ifb (Forb p μ b a c) + ifb (Forb p μ b c a) +
      ifb (Forb p μ c a b) + ifb (Forb p μ c b a) := by
  by_cases hd : a ≠ b ∧ b ≠ c ∧ a ≠ c
  swap
  · rw [ifb_neg (fun h : X3 p a b c => hd ⟨h.1, h.2.1, h.2.2.1⟩),
      ifb_neg (fun h : X3 p a c b => hd ⟨h.2.2.1, Ne.symm h.2.1, h.1⟩),
      ifb_neg (fun h : X3 p b a c => hd ⟨Ne.symm h.1, h.2.2.1, h.2.1⟩),
      ifb_neg (fun h : X3 p b c a => hd ⟨Ne.symm h.2.2.1, h.1, Ne.symm h.2.1⟩),
      ifb_neg (fun h : X3 p c a b => hd ⟨h.2.1, Ne.symm h.2.2.1, Ne.symm h.1⟩),
      ifb_neg (fun h : X3 p c b a => hd ⟨Ne.symm h.2.1, Ne.symm h.1, Ne.symm h.2.2.1⟩)]
    simp
  obtain ⟨hab, hbc, hac⟩ := hd
  have e1 : edgesIn {a, c, b} = edgesIn {a, b, c} := by congr 1; ext; simp; tauto
  have e2 : edgesIn {b, a, c} = edgesIn {a, b, c} := by congr 1; ext; simp; tauto
  have e3 : edgesIn {b, c, a} = edgesIn {a, b, c} := by congr 1; ext; simp; tauto
  have e4 : edgesIn {c, a, b} = edgesIn {a, b, c} := by congr 1; ext; simp; tauto
  have e5 : edgesIn {c, b, a} = edgesIn {a, b, c} := by congr 1; ext; simp; tauto
  have q1 := pv_comm p b a
  have q2 := pv_comm p c b
  have q3 := pv_comm p c a
  simp only [X3, Forb, e1, e2, e3, e4, e5, q1, q2, q3, hab, hbc, hac, Ne.symm hab, Ne.symm hbc,
    Ne.symm hac, ne_eq, not_false_eq_true, true_and]
  exact six_real _ _ _ _

/-- Triple sums over `Fin n`. -/
def S3 (G : Fin n → Fin n → Fin n → ℕ) : ℕ := ∑ a, ∑ b, ∑ c, G a b c

theorem S3_swap23 (G : Fin n → Fin n → Fin n → ℕ) : S3 (fun a b c => G a c b) = S3 G := by
  unfold S3; exact sum_congr rfl fun a _ => sum_comm

theorem S3_swap12 (G : Fin n → Fin n → Fin n → ℕ) : S3 (fun a b c => G b a c) = S3 G := by
  unfold S3; exact sum_comm

theorem S3_add (G H : Fin n → Fin n → Fin n → ℕ) :
    S3 (fun a b c => G a b c + H a b c) = S3 G + S3 H := by
  unfold S3; simp only [sum_add_distrib]

theorem S3_le {G H : Fin n → Fin n → Fin n → ℕ} (h : ∀ a b c, G a b c ≤ H a b c) : S3 G ≤ S3 H :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => h a b c

theorem S3_six (G : Fin n → Fin n → Fin n → ℕ) :
    S3 (fun a b c => G a b c + G a c b + G b a c + G b c a + G c a b + G c b a) = 6 * S3 G := by
  simp only [S3_add]
  have h1 : S3 (fun a b c => G a c b) = S3 G := S3_swap23 G
  have h2 : S3 (fun a b c => G b a c) = S3 G := S3_swap12 G
  have h3 : S3 (fun a b c => G b c a) = S3 G := by
    rw [← S3_swap12 (fun a b c => G b c a)]; exact S3_swap23 G
  have h4 : S3 (fun a b c => G c a b) = S3 G := by
    rw [← S3_swap23 (fun a b c => G c a b)]; exact S3_swap12 G
  have h5 : S3 (fun a b c => G c b a) = S3 G := by
    rw [← S3_swap12 (fun a b c => G c b a)]; exact h4
  rw [h1, h2, h3, h4, h5]; ring

/-- Forbidden ordered triples are at least as many as ordered triples with `ab` red, `bc` blue. -/
theorem S3_X3_le_Forb (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) :
    S3 (fun a b c => ifb (X3 p a b c)) ≤ S3 (fun a b c => ifb (Forb p μ a b c)) := by
  have := S3_le (fun a b c => six_le p μ a b c)
  rw [S3_six (fun a b c => ifb (X3 p a b c)), S3_six (fun a b c => ifb (Forb p μ a b c))] at this
  omega


/-- Pointwise inequality behind `4 r b ≤ (n-1) X` in the proof of `lem:density`: an ordered pair
(red `ab`, blue `cd`) is charged to an ordered triple with consecutive edges of different colours. -/
theorem rb_le (p : Edge n → ℝ) (a b c d : Fin n) :
    ifb (a ≠ b ∧ 0 < pv p a b) * ifb (c ≠ d ∧ ¬ 0 < pv p c d) ≤
      ifb (b = c) * ifb (X3 p a b d) + ifb (a = c) * ifb (X3 p b a d) +
      ifb (b = d) * ifb (X3 p a b c) + ifb (a = d) * ifb (X3 p b a c) +
      ifb (d ≠ a ∧ d ≠ b ∧ d ≠ c) * ifb (X3 p a b c) +
      ifb (a ≠ b ∧ a ≠ c ∧ a ≠ d) * ifb (X3 p b c d) := by
  by_cases h1 : a ≠ b ∧ 0 < pv p a b
  swap
  · rw [ifb_neg h1]; simp
  by_cases h2 : c ≠ d ∧ ¬ 0 < pv p c d
  swap
  · rw [ifb_neg h2]; simp
  rw [ifb_pos h1, ifb_pos h2]
  obtain ⟨hab, hr⟩ := h1
  obtain ⟨hcd, hb⟩ := h2
  have pab := pv_comm p a b
  -- the two edges are different
  have hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hb hr
    · exact hb (by rwa [pv_comm])
  suffices ifb (b = c) * ifb (X3 p a b d) = 1 ∨ ifb (a = c) * ifb (X3 p b a d) = 1 ∨
      ifb (b = d) * ifb (X3 p a b c) = 1 ∨ ifb (a = d) * ifb (X3 p b a c) = 1 ∨
      ifb (d ≠ a ∧ d ≠ b ∧ d ≠ c) * ifb (X3 p a b c) = 1 ∨
      ifb (a ≠ b ∧ a ≠ c ∧ a ≠ d) * ifb (X3 p b c d) = 1 by omega
  by_cases hbc : b = c
  · subst hbc
    have hda : d ≠ a := fun h => hne (Or.inr ⟨h.symm, rfl⟩)
    left; rw [ifb_pos rfl, ifb_pos ⟨hab, hcd, Ne.symm hda, hr, hb⟩]
  by_cases hac : a = c
  · subst hac
    have hdb : d ≠ b := fun h => hne (Or.inl ⟨rfl, h.symm⟩)
    right; left
    rw [ifb_pos rfl, ifb_pos ⟨Ne.symm hab, hcd, Ne.symm hdb, by rwa [pv_comm], hb⟩]
  by_cases hbd : b = d
  · subst hbd
    right; right; left
    rw [ifb_pos rfl, ifb_pos ⟨hab, Ne.symm hcd, hac, hr, by rwa [pv_comm]⟩]
  by_cases had : a = d
  · subst had
    right; right; right; left
    rw [ifb_pos rfl, ifb_pos ⟨Ne.symm hab, hac, hbc, by rwa [pv_comm], by rwa [pv_comm]⟩]
  -- four distinct vertices
  by_cases hrbc : 0 < pv p b c
  · right; right; right; right; right
    rw [ifb_pos ⟨hab, hac, had⟩, ifb_pos ⟨hbc, hcd, hbd, hrbc, hb⟩]
  · right; right; right; right; left
    rw [ifb_pos ⟨Ne.symm had, Ne.symm hbd, Ne.symm hcd⟩, ifb_pos ⟨hab, hbc, hac, hr, hrbc⟩]


theorem sum_ifb_eq_mul (z : Fin n) (F : Fin n → ℕ) : ∑ c : Fin n, ifb (z = c) * F c = F z := by
  simp [ifb]

theorem sum_ifb_eq_mul' (z : Fin n) (F : Fin n → ℕ) : ∑ c : Fin n, ifb (c = z) * F c = F z := by
  simp [ifb]

theorem card_three_compl {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∑ d : Fin n, ifb (d ≠ a ∧ d ≠ b ∧ d ≠ c) = n - 3 := by
  have h : ∀ d, ifb (d ≠ a ∧ d ≠ b ∧ d ≠ c) = if d ∈ univ \ {a, b, c} then 1 else 0 := by
    intro d; unfold ifb; split_ifs <;> simp_all
  rw [sum_congr rfl (fun d _ => h d), sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
    card_singleton]

theorem X3_mul_count (p : Edge n → ℝ) (a b c : Fin n) :
    ifb (X3 p a b c) * ∑ d : Fin n, ifb (d ≠ a ∧ d ≠ b ∧ d ≠ c) = ifb (X3 p a b c) * (n - 3) := by
  by_cases h : X3 p a b c
  · rw [card_three_compl h.1 h.2.1 h.2.2.1]
  · rw [ifb_neg h]; simp

/-- `R₂ · B₂ ≤ (2n-2) X` where `R₂`, `B₂` count ordered pairs of distinct vertices spanning a red,
resp. blue, edge, and `X` counts ordered triples `(a,b,c)` with `ab` red and `bc` blue. -/
theorem rb_sum (p : Edge n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, ifb (a ≠ b ∧ 0 < pv p a b)) *
      (∑ c : Fin n, ∑ d : Fin n, ifb (c ≠ d ∧ ¬ 0 < pv p c d)) ≤
    (2 * n - 2) * S3 (fun a b c => ifb (X3 p a b c)) := by
  set x := fun a b c => ifb (X3 p a b c)
  have hexp : (∑ a : Fin n, ∑ b : Fin n, ifb (a ≠ b ∧ 0 < pv p a b)) *
      (∑ c : Fin n, ∑ d : Fin n, ifb (c ≠ d ∧ ¬ 0 < pv p c d)) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ifb (a ≠ b ∧ 0 < pv p a b) * ifb (c ≠ d ∧ ¬ 0 < pv p c d) := by
    rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
  rw [hexp]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
    sum_le_sum fun d _ => rb_le p a b c d).trans (le_of_eq ?_)
  have hsplit : ∀ (f1 f2 f3 f4 f5 f6 : Fin n → Fin n → Fin n → Fin n → ℕ),
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (f1 a b c d + f2 a b c d + f3 a b c d + f4 a b c d + f5 a b c d + f6 a b c d) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f1 a b c d) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f2 a b c d) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f3 a b c d) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f4 a b c d) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f5 a b c d) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f6 a b c d) := by
    intros; simp only [sum_add_distrib]
  rw [hsplit (fun a b c d => ifb (b = c) * x a b d) (fun a b c d => ifb (a = c) * x b a d)
    (fun a b c d => ifb (b = d) * x a b c) (fun a b c d => ifb (a = d) * x b a c)
    (fun a b c d => ifb (d ≠ a ∧ d ≠ b ∧ d ≠ c) * x a b c)
    (fun a b c d => ifb (a ≠ b ∧ a ≠ c ∧ a ≠ d) * x b c d)]
  have T1 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ifb (b = c) * x a b d = S3 x := by
    unfold S3; refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp_rw [← mul_sum]; exact sum_ifb_eq_mul b _
  have T2 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ifb (a = c) * x b a d = S3 x := by
    rw [← S3_swap12 x]; unfold S3
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp_rw [← mul_sum]; exact sum_ifb_eq_mul a _
  have T3 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ifb (b = d) * x a b c = S3 x := by
    unfold S3; refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    simp [ifb]
  have T4 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ifb (a = d) * x b a c = S3 x := by
    rw [← S3_swap12 x]; unfold S3
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    simp [ifb]
  have T5 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      ifb (d ≠ a ∧ d ≠ b ∧ d ≠ c) * x a b c = (n - 3) * S3 x := by
    unfold S3; rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, mul_comm, X3_mul_count, mul_comm]
  have T6 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      ifb (a ≠ b ∧ a ≠ c ∧ a ≠ d) * x b c d = (n - 3) * S3 x := by
    have : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ifb (a ≠ b ∧ a ≠ c ∧ a ≠ d) * x b c d =
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ifb (a ≠ b ∧ a ≠ c ∧ a ≠ d) * x b c d := by
      rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
    rw [this]; unfold S3; rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_mul, mul_comm, X3_mul_count, mul_comm]
  rw [T1, T2, T3, T4, T5, T6]
  rcases Nat.lt_or_ge n 3 with hn | hn
  · -- fewer than three vertices: no triple of distinct vertices
    have : S3 x = 0 := by
      unfold S3; apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _; apply sum_eq_zero
      intro c _
      apply ifb_neg; intro h
      have : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem (by simp [h.1, h.2.2.1]), card_insert_of_notMem (by simp [h.2.1]),
          card_singleton]
      have := card_le_univ ({a, b, c} : Finset (Fin n)); simp at this; omega
    rw [this]; simp
  · have : 2 * n - 2 = 4 + 2 * (n - 3) := by omega
    rw [this]; ring


theorem sum_pairs_ifb (P : ℝ → Prop) [DecidablePred P] (p : Edge n → ℝ) :
    ((∑ a : Fin n, ∑ b : Fin n, ifb (a ≠ b ∧ P (pv p a b)) : ℕ) : ℝ) =
      2 * ((univ.filter (fun e => P (p e))).card : ℝ) := by
  push_cast
  have : ∀ a b : Fin n, ((ifb (a ≠ b ∧ P (pv p a b)) : ℕ) : ℝ) =
      (if h : a = b then 0 else ((ifb (P (p (edge h))) : ℕ) : ℝ)) := by
    intro a b
    by_cases h : a = b
    · rw [dif_pos h, ifb_neg (fun h' => h'.1 h)]; simp
    · rw [dif_neg h]; unfold pv; rw [dif_neg h]
      by_cases hP : P (p (edge h))
      · rw [ifb_pos ⟨h, hP⟩, ifb_pos hP]
      · rw [ifb_neg (fun h' => hP h'.2), ifb_neg hP]
  simp_rw [this]
  rw [sum_pairs (fun e => ((ifb (P (p e)) : ℕ) : ℝ))]
  congr 1
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hP : P (p e)
  · rw [ifb_pos hP, if_pos hP]
  · rw [ifb_neg hP, if_neg hP]; simp

/-- The density `ρ = |{e : p_e > 0}| / C(n,2)` of an edge function on `K_n`. -/
noncomputable def rho (p : Edge n → ℝ) : ℝ :=
  (univ.filter (fun e => 0 < p e)).card / (n.choose 2 : ℝ)

/-- The number of forbidden ordered triples of the profile `(p, μ)`. -/
noncomputable def nForb (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) : ℕ :=
  S3 (fun a b c => ifb (Forb p μ a b c))

/-- **`lem:density`** (integer form).  With `r` red edges (`p_e > 0`) among the `M = C(n,2)` edges
of `K_n`, the number `Y` of forbidden ordered triples satisfies `2 r (M - r) ≤ (n-1) Y`. -/
theorem density_nat (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) :
    2 * (univ.filter (fun e => 0 < p e)).card * (n.choose 2 - (univ.filter (fun e => 0 < p e)).card) ≤
      (n - 1) * nForb p μ := by
  set r := (univ.filter (fun e => 0 < p e)).card
  have hR : ((∑ a : Fin n, ∑ b : Fin n, ifb (a ≠ b ∧ 0 < pv p a b) : ℕ) : ℝ) = 2 * r :=
    sum_pairs_ifb (fun t => 0 < t) p
  have hB : ((∑ a : Fin n, ∑ b : Fin n, ifb (a ≠ b ∧ ¬ 0 < pv p a b) : ℕ) : ℝ) =
      2 * (univ.filter (fun e => ¬ 0 < p e)).card :=
    sum_pairs_ifb (fun t => ¬ 0 < t) p
  have hcompl : (univ.filter (fun e => ¬ 0 < p e)).card = n.choose 2 - r := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, card_edge]
  rw [hcompl] at hB
  have hR' : ∑ a : Fin n, ∑ b : Fin n, ifb (a ≠ b ∧ 0 < pv p a b) = 2 * r := by exact_mod_cast hR
  have hB' : ∑ a : Fin n, ∑ b : Fin n, ifb (a ≠ b ∧ ¬ 0 < pv p a b) = 2 * (n.choose 2 - r) := by
    exact_mod_cast hB
  have h1 := rb_sum p
  rw [hR', hB'] at h1
  have h2 := S3_X3_le_Forb p μ
  have h3 : (2 * r) * (2 * (n.choose 2 - r)) ≤ (2 * n - 2) * nForb p μ :=
    h1.trans (Nat.mul_le_mul_left _ h2)
  have h4 : 2 * n - 2 = 2 * (n - 1) := by omega
  rw [h4] at h3
  nlinarith [h3]

/-- **`lem:density`.** For a profile of density `ρ` on `K_n` (`n ≥ 3`), the number of forbidden
ordered triples is at least `ρ(1-ρ) · n/(2(n-2)) · n(n-1)(n-2) ≥ ρ(1-ρ)/2 · n(n-1)(n-2)`. -/
theorem density (p : Edge n → ℝ) (μ : Finset (Edge n) → ℝ) (hn : 3 ≤ n) :
    rho p * (1 - rho p) * (n / (2 * (n - 2))) * (n * (n - 1) * (n - 2)) ≤ nForb p μ ∧
      rho p * (1 - rho p) / 2 * (n * (n - 1) * (n - 2)) ≤ nForb p μ := by
  set r := (univ.filter (fun e => 0 < p e)).card
  have hrM : r ≤ n.choose 2 := by
    rw [← card_edge]; exact card_le_univ _
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hMpos : (0 : ℝ) < n.choose 2 := by rw [hM]; nlinarith
  have hd := density_nat p μ
  have hd' : (2 * r * (n.choose 2 - r) : ℝ) ≤ (n - 1) * (nForb p μ : ℝ) := by
    have : ((2 * r * (n.choose 2 - r) : ℕ) : ℝ) ≤ (((n - 1) * nForb p μ : ℕ) : ℝ) := by
      exact_mod_cast hd
    push_cast [Nat.cast_sub hrM, Nat.cast_sub (by omega : 1 ≤ n)] at this
    exact this
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1' : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2' : (n : ℝ) - 2 ≠ 0 := by linarith
  have hrho : rho p = r / (n * (n - 1) / 2) := by unfold rho; rw [hM]
  have key : rho p * (1 - rho p) * (n / (2 * (n - 2))) * (n * (n - 1) * (n - 2)) =
      2 * r * (n * (n - 1) / 2 - r) / (n - 1) := by
    rw [hrho]; field_simp
  rw [hM] at hd'
  have hY : 2 * r * (n * (n - 1) / 2 - r) / (n - 1) ≤ (nForb p μ : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hρ0 : 0 ≤ rho p := div_nonneg (by positivity) hMpos.le
  have hρ1 : rho p ≤ 1 := by
    unfold rho; rw [div_le_one hMpos]; exact_mod_cast hrM
  refine ⟨key ▸ hY, le_trans ?_ (key ▸ hY)⟩
  have e1 : 0 ≤ rho p * (1 - rho p) := mul_nonneg hρ0 (by linarith)
  have e2 : (1 : ℝ) / 2 ≤ n / (2 * (n - 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have e3 : 0 ≤ (n : ℝ) * (n - 1) * (n - 2) := by
    apply mul_nonneg (mul_nonneg _ _) <;> linarith
  calc rho p * (1 - rho p) / 2 * (n * (n - 1) * (n - 2))
      = rho p * (1 - rho p) * (1 / 2) * (n * (n - 1) * (n - 2)) := by ring
    _ ≤ rho p * (1 - rho p) * (n / (2 * (n - 2))) * (n * (n - 1) * (n - 2)) := by gcongr

end TropicalSpanningTrees.A

#print axioms TropicalSpanningTrees.A.density_nat
#print axioms TropicalSpanningTrees.A.density
