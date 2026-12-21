/-
# Part I — localisation, graded normal form, graded sandwich
(`lem:local`, `prop:graded`, `lem:gsandwich`)
-/
import BoundedCoefficients.L_Circuit

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

namespace Circ

variable {E : Type}

/-! ### `lem:local` -/

/-- The localised circuit `C_c`: at every `max` gate, delete the arguments with `a_i(c) < g(c)`. -/
noncomputable def loc (c : E → ℝ) : Circ E → Circ E
  | var e => var e
  | max a b =>
    if eval c a < eval c b then loc c b
    else if eval c b < eval c a then loc c a
    else max (loc c a) (loc c b)
  | add a b => add (loc c a) (loc c b)
  | neg a => neg (loc c a)

/-- **`lem:local`**: for every `y` there is `ε₀ > 0` with `g(c + εy) = g(c) + ε g_c(y)` for
`0 ≤ ε ≤ ε₀` (for every gate `g`, i.e. every term). -/
theorem lem_local (c y : E → ℝ) (C : Circ E) :
    ∃ ε₀ > 0, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → eval (c + ε • y) C = eval c C + ε * eval y (loc c C) := by
  induction C with
  | var e => exact ⟨1, one_pos, fun ε _ _ => by simp [eval, loc, mul_comm]⟩
  | add a b ha hb =>
    obtain ⟨ε1, h1, ha⟩ := ha
    obtain ⟨ε2, h2, hb⟩ := hb
    refine ⟨Min.min ε1 ε2, lt_min h1 h2, fun ε h0 hε => ?_⟩
    simp only [eval, loc, ha ε h0 (hε.trans (min_le_left _ _)), hb ε h0 (hε.trans (min_le_right _ _))]
    ring
  | neg a ha =>
    obtain ⟨ε1, h1, ha⟩ := ha
    exact ⟨ε1, h1, fun ε h0 hε => by simp only [eval, loc, ha ε h0 hε]; ring⟩
  | max a b ha hb =>
    obtain ⟨ε1, h1, ha⟩ := ha
    obtain ⟨ε2, h2, hb⟩ := hb
    set A := eval c a
    set B := eval c b
    set α := eval y (loc c a)
    set β := eval y (loc c b)
    have key : ∀ (A B α β : ℝ), A < B → ∃ ε₃ > 0, ∀ ε, 0 ≤ ε → ε ≤ ε₃ → A + ε * α < B + ε * β := by
      intro A B α β hAB
      refine ⟨(B - A) / (|α - β| + 1), div_pos (by linarith) (by positivity), fun ε h0 hε => ?_⟩
      have hpos : 0 < |α - β| + 1 := by positivity
      have : ε * (|α - β| + 1) ≤ B - A := (le_div_iff₀ hpos).1 hε
      have : ε * (α - β) ≤ ε * |α - β| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
      nlinarith
    rcases lt_trichotomy A B with hAB | hAB | hAB
    · obtain ⟨ε3, h3, hk⟩ := key A B α β hAB
      refine ⟨Min.min (Min.min ε1 ε2) ε3, by positivity, fun ε h0 hε => ?_⟩
      have e1 : ε ≤ ε1 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
      have e2 : ε ≤ ε2 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
      have e3 : ε ≤ ε3 := hε.trans (min_le_right _ _)
      simp only [eval, loc, ha ε h0 e1, hb ε h0 e2]
      rw [if_pos hAB, max_eq_right (hk ε h0 e3).le, max_eq_right hAB.le]
    · refine ⟨Min.min ε1 ε2, lt_min h1 h2, fun ε h0 hε => ?_⟩
      have e1 : ε ≤ ε1 := hε.trans (min_le_left _ _)
      have e2 : ε ≤ ε2 := hε.trans (min_le_right _ _)
      simp only [eval, loc, ha ε h0 e1, hb ε h0 e2]
      rw [if_neg (not_lt.2 hAB.ge), if_neg (not_lt.2 hAB.le)]
      show Max.max (A + ε*α) (B+ε*β) = Max.max A B + ε * Max.max α β
      rw [← hAB, max_self, max_add_add_left, mul_max_of_nonneg _ _ h0]
    · obtain ⟨ε3, h3, hk⟩ := key B A β α hAB
      refine ⟨Min.min (Min.min ε1 ε2) ε3, by positivity, fun ε h0 hε => ?_⟩
      have e1 : ε ≤ ε1 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
      have e2 : ε ≤ ε2 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
      have e3 : ε ≤ ε3 := hε.trans (min_le_right _ _)
      simp only [eval, loc, ha ε h0 e1, hb ε h0 e2]
      rw [if_neg (not_lt.2 hAB.le), if_pos hAB, max_eq_left (hk ε h0 e3).le, max_eq_left hAB.le]

/-- `g_c(c) = g(c)`. -/
theorem eval_loc_self (c : E → ℝ) (C : Circ E) : eval c (loc c C) = eval c C := by
  induction C with
  | var e => rfl
  | add a b ha hb => simp [loc, eval, ha, hb]
  | neg a ha => simp [loc, eval, ha]
  | max a b ha hb =>
    simp only [loc]
    split_ifs with h1 h2
    · rw [hb]; simp [eval, max_eq_right h1.le]
    · rw [ha]; simp [eval, max_eq_left h2.le]
    · simp [eval, ha, hb]

/-! ### Localisation does not increase the measures -/

theorem deg_loc (c : E → ℝ) (C : Circ E) :
    deg (loc c C) ≤ deg C ∧ (pn (loc c C)).1 ≤ (pn C).1 ∧ (pn (loc c C)).2 ≤ (pn C).2 ∧
    depth (loc c C) ≤ depth C ∧ negDepth (loc c C) ≤ negDepth C := by
  induction C with
  | var e => simp [loc]
  | add a b ha hb => simp only [loc, deg, pn, depth, negDepth]; omega
  | neg a ha => simp only [loc, deg, pn, depth, negDepth]; omega
  | max a b ha hb =>
    simp only [loc]
    split_ifs
    · simp only [deg, pn, depth, negDepth]; omega
    · simp only [deg, pn, depth, negDepth]; omega
    · simp only [deg, pn, depth, negDepth]; omega

variable [DecidableEq E]

theorem subs_loc_sub (c : E → ℝ) (C : Circ E) :
    ∀ u ∈ subs (loc c C), ∃ t ∈ subs C, loc c t = u ∧ arity u ≤ arity t := by
  induction C with
  | var e => intro u hu; simp [loc, subs] at hu; subst hu; exact ⟨var e, by simp [subs], rfl, le_rfl⟩
  | add a b ha hb =>
    intro u hu
    simp only [loc, subs, mem_insert, mem_union] at hu
    rcases hu with rfl | hu | hu
    · exact ⟨add a b, by simp [subs], rfl, le_rfl⟩
    · obtain ⟨t, ht, h1, h2⟩ := ha u hu; exact ⟨t, by simp [subs, ht], h1, h2⟩
    · obtain ⟨t, ht, h1, h2⟩ := hb u hu; exact ⟨t, by simp [subs, ht], h1, h2⟩
  | neg a ha =>
    intro u hu
    simp only [loc, subs, mem_insert] at hu
    rcases hu with rfl | hu
    · exact ⟨neg a, by simp [subs], rfl, le_rfl⟩
    · obtain ⟨t, ht, h1, h2⟩ := ha u hu; exact ⟨t, by simp [subs, ht], h1, h2⟩
  | max a b ha hb =>
    intro u hu
    have sa : subs a ⊆ subs (max a b) := by intro t ht; simp [subs, ht]
    have sb : subs b ⊆ subs (max a b) := by intro t ht; simp [subs, ht]
    simp only [loc] at hu
    split_ifs at hu with h1 h2
    · obtain ⟨t, ht, h1, h2⟩ := hb u hu; exact ⟨t, sb ht, h1, h2⟩
    · obtain ⟨t, ht, h1, h2⟩ := ha u hu; exact ⟨t, sa ht, h1, h2⟩
    · simp only [subs, mem_insert, mem_union] at hu
      rcases hu with rfl | hu | hu
      · refine ⟨max a b, by simp [subs], ?_, le_rfl⟩
        simp [loc, h1, h2]
      · obtain ⟨t, ht, h1, h2⟩ := ha u hu; exact ⟨t, sa ht, h1, h2⟩
      · obtain ⟨t, ht, h1, h2⟩ := hb u hu; exact ⟨t, sb ht, h1, h2⟩

theorem size_wires_loc (c : E → ℝ) (C : Circ E) :
    size (loc c C) ≤ size C ∧ wires (loc c C) ≤ wires C := by
  classical
  have h := subs_loc_sub c C
  choose! φ hφ1 hφ2 hφ3 using h
  have inj : Set.InjOn φ (subs (loc c C) : Set (Circ E)) := by
    intro u hu v hv huv
    rw [← hφ2 u hu, ← hφ2 v hv, huv]
  have himg : (subs (loc c C)).image φ ⊆ subs C := by
    intro t ht; obtain ⟨u, hu, rfl⟩ := mem_image.1 ht; exact hφ1 u hu
  constructor
  · unfold size
    rw [← card_image_of_injOn inj]; exact card_le_card himg
  · unfold wires
    calc ∑ u ∈ subs (loc c C), arity u ≤ ∑ u ∈ subs (loc c C), arity (φ u) :=
          sum_le_sum fun u hu => hφ3 u hu
      _ = ∑ t ∈ (subs (loc c C)).image φ, arity t := (sum_image inj).symm
      _ ≤ ∑ t ∈ subs C, arity t := sum_le_sum_of_subset himg

end Circ

/-! ### The assignment function and covariance -/

/-- `f_n(w) = max_π ∑_i w_{iπ(i)}`. -/
noncomputable def assign (n : ℕ) (w : Fin n × Fin n → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun σ : Equiv.Perm (Fin n) => ∑ i, w (i, σ i))

/-- `(a ⊕ b)_{ij} = a_i + b_j`. -/
def oplus {n : ℕ} (a b : Fin n → ℝ) : Fin n × Fin n → ℝ := fun p => a p.1 + b p.2

theorem sup'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (k : ℝ) :
    s.sup' hs (fun i => f i + k) = s.sup' hs f + k := by
  apply le_antisymm
  · exact sup'_le _ _ fun i hi => by linarith [le_sup' f hi]
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' hs f
    rw [he]; exact le_sup' (fun i => f i + k) hi

theorem assign_covariant {n : ℕ} (w : Fin n × Fin n → ℝ) (a b : Fin n → ℝ) :
    assign n (w + oplus a b) = assign n w + ∑ i, a i + ∑ j, b j := by
  unfold assign
  have : ∀ σ : Equiv.Perm (Fin n), ∑ i, (w + oplus a b) (i, σ i) = ∑ i, w (i, σ i) + (∑ i, a i + ∑ j, b j) := by
    intro σ
    simp only [Pi.add_apply, oplus, sum_add_distrib]
    rw [Equiv.sum_comp σ b]
  simp_rw [this]
  rw [sup'_add_const]; ring

theorem assign_oplus_add_smul {n : ℕ} (a b : Fin n → ℝ) (y : Fin n × Fin n → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    assign n (oplus a b + ε • y) = assign n (oplus a b) + ε * assign n y := by
  have h1 : oplus a b + ε • y = ε • y + oplus a b := add_comm _ _
  have h0 : oplus a b = (0 : Fin n × Fin n → ℝ) + oplus a b := by simp
  rw [h1, assign_covariant, h0, assign_covariant]
  have hsm : assign n (ε • y) = ε * assign n y := by
    unfold assign
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    apply le_antisymm
    · exact sup'_le _ _ fun σ _ => mul_le_mul_of_nonneg_left (le_sup' (fun σ : Equiv.Perm (Fin n) => ∑ i, y (i, σ i)) (mem_univ σ)) hε
    · obtain ⟨σ, -, he⟩ := exists_mem_eq_sup' (univ_nonempty (α := Equiv.Perm (Fin n))) (fun σ : Equiv.Perm (Fin n) => ∑ i, y (i, σ i))
      rw [he]; exact le_sup' (fun σ : Equiv.Perm (Fin n) => ε * ∑ i, y (i, σ i)) (mem_univ σ)
  have hz : assign n 0 = 0 := by simp [assign]
  rw [hsm, hz]; ring

/-! ### Bidegrees and graded circuits -/

namespace Circ

variable {n : ℕ}

/-- Syntactic bidegree `m_g = (r_g, s_g)`. -/
def bideg : Circ (Fin n × Fin n) → (Fin n → ℤ) × (Fin n → ℤ)
  | var e => (Pi.single e.1 1, Pi.single e.2 1)
  | max a _ => bideg a
  | add a b => bideg a + bideg b
  | neg a => -bideg a

/-- A circuit is *graded* if all arguments of every `max` gate have the same bidegree. -/
def Graded : Circ (Fin n × Fin n) → Prop
  | var _ => True
  | max a b => Graded a ∧ Graded b ∧ bideg a = bideg b
  | add a b => Graded a ∧ Graded b
  | neg a => Graded a

/-- `τ_g = ∑_i (r_g)_i`. -/
def tau (C : Circ (Fin n × Fin n)) : ℤ := ∑ i, (bideg C).1 i

/-- Row and column sums `ρ(v)` of an integer matrix. -/
def rho (v : Fin n × Fin n → ℤ) : (Fin n → ℤ) × (Fin n → ℤ) :=
  (fun i => ∑ j, v (i, j), fun j => ∑ i, v (i, j))

/-- Covariance: `g(w + a⊕b) = g(w) + ⟨r_g,a⟩ + ⟨s_g,b⟩` for graded `g`. -/
theorem covariant (C : Circ (Fin n × Fin n)) (hC : Graded C) (w : Fin n × Fin n → ℝ) (a b : Fin n → ℝ) :
    eval (w + oplus a b) C = eval w C + ∑ i, ((bideg C).1 i : ℝ) * a i + ∑ j, ((bideg C).2 j : ℝ) * b j := by
  induction C with
  | var e =>
    simp only [eval, bideg, Pi.add_apply, oplus]
    simp [Pi.single_apply]; ring
  | max a' b' ha hb =>
    obtain ⟨g1, g2, g3⟩ := hC
    simp only [eval, bideg, ha g1, hb g2, g3]
    rw [max_add_add_right, max_add_add_right]
  | add a' b' ha hb =>
    obtain ⟨g1, g2⟩ := hC
    simp only [eval, bideg, ha g1, hb g2, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add,
      add_mul, sum_add_distrib]
    ring
  | neg a' ha =>
    simp only [eval, bideg, ha hC, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Int.cast_neg, neg_mul,
      sum_neg_distrib]
    ring

theorem abs_tau_le (C : Circ (Fin n × Fin n)) (hC : Graded C) : |tau C| ≤ deg C := by
  unfold tau
  induction C with
  | var e => simp [bideg, deg, Pi.single_apply]
  | max a b ha hb =>
    simp only [bideg, deg]
    exact (ha hC.1).trans (by exact_mod_cast le_max_left _ _)
  | add a b ha hb =>
    simp only [bideg, deg, Prod.fst_add, Pi.add_apply, sum_add_distrib, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (ha hC.1) (hb hC.2))
  | neg a ha =>
    simp only [bideg, deg, Prod.fst_neg, Pi.neg_apply, sum_neg_distrib, abs_neg]
    exact ha hC

/-- **`lem:gsandwich`**: in a graded circuit, for `x ∈ [0,1]^E`,
`g(x) ≥ g⁺(x,0) - (deg g - τ_g)/2` and `-g(x) ≥ g⁻(x,0) - (deg g + τ_g)/2`. -/
theorem lem_gsandwich {x : Fin n × Fin n → ℝ} (hx : InCube x) (C : Circ (Fin n × Fin n)) (hC : Graded C) :
    (rail x 0 C).1 - ((deg C : ℝ) - tau C) / 2 ≤ eval x C ∧
    (rail x 0 C).2 - ((deg C : ℝ) + tau C) / 2 ≤ -eval x C := by
  unfold tau
  induction C with
  | var e =>
    simp [rail, eval, deg, bideg, Pi.single_apply]
    linarith [(hx e).2]
  | add a b ha hb =>
    obtain ⟨h1, h2⟩ := ha hC.1
    obtain ⟨h3, h4⟩ := hb hC.2
    simp only [rail, eval, deg, bideg, Prod.fst_add, Pi.add_apply, sum_add_distrib, Nat.cast_add,
      Int.cast_add] at *
    constructor <;> linarith
  | neg a ha =>
    obtain ⟨h1, h2⟩ := ha hC
    simp only [rail, eval, deg, bideg, Prod.fst_neg, Pi.neg_apply, sum_neg_distrib, Int.cast_neg,
      neg_neg] at *
    constructor <;> linarith
  | max a b ha hb =>
    obtain ⟨g1, g2, g3⟩ := hC
    obtain ⟨h1, h2⟩ := ha g1
    obtain ⟨h3, h4⟩ := hb g2
    have hτ : (∑ i, (bideg b).1 i : ℤ) = ∑ i, (bideg a).1 i := by rw [g3]
    simp only [rail, eval, deg, bideg] at *
    rw [hτ] at h3 h4
    have da : ((deg a : ℕ) : ℝ) ≤ ((Max.max (deg a) (deg b) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have db : ((deg b : ℕ) : ℝ) ≤ ((Max.max (deg a) (deg b) : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    constructor
    · rcases le_total (rail x 0 a).1 (rail x 0 b).1 with h | h
      · rw [max_eq_right h]; linarith [le_max_right (eval x a) (eval x b)]
      · rw [max_eq_left h]; linarith [le_max_left (eval x a) (eval x b)]
    · rw [neg_max_eq_min_neg_aux]
      refine le_min ?_ ?_
      · linarith [min_le_left (rail x 0 a).2 (rail x 0 b).2]
      · linarith [min_le_right (rail x 0 a).2 (rail x 0 b).2]

end Circ

end BoundedCoefficients

#print axioms BoundedCoefficients.Circ.lem_local
#print axioms BoundedCoefficients.Circ.lem_gsandwich
