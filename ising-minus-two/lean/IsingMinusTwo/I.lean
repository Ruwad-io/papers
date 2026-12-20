import Mathlib

/-!
# Paper I: Lean 4 + Mathlib formalisation (complete proofs)

Formalised statements (LaTeX labels of `paper/main.tex`):
* `lem:fold`: `fold_min` (minimum over `s_v = ±1` = `c + β s_u`), `fold_beta_clamp` (the form
  `β = -sign(w) max(-2|w|, min(2|w|, h_v))`), `fold_argmin`, and the full statement at the level of
  the energy, `fold_energy`: `min E_{A,h} = min E_{A',h'} + c` (stated as (i) a lower bound for every
  `s` and (ii) the optimal extension `s_v = -sign(2ws'_u+h_v)`). Differences: real matrix (the paper:
  integer), folded vertex indexed by `none` in `Option κ`; `w = 0` is also allowed.
* `lem:relay`, first step of the proof: `card_uncut`, `K6_uncut`, `K5_uncut`. A bipartition
  of `K_n` leaves `C(a,2)+C(n-a,2)` edges uncut; `≥ 6` (equality iff `a = 3`) for `n = 6`,
  `≥ 4` (equality iff `a ∈ {2,3}`) for `n = 5`. Edges of `K_n` = 2-element subsets.
* `prop:distance`(b), algebraic identity: `distance_identity`, `distance_iff`
  (`φ₀ < t ↔ ϱ³ > ϱ+1`), `psi_identity`, `psi_maps`.
* `prop:closed`, lower bound: `closed_lower` (`Σ S_u² ≥ #{u : d_u odd}`) and
  `closed_lower_even` (if every `d_u` is even and `∏(-a_i b_i) = -1`, then `Σ S_u² ≥ 4`).
  Case `h = 0`; connectedness and `u_i ≠ w_i` are not used for the lower bound (a more general
  statement). The upper bound (Eulerian circuit) is not formalised.
-/

namespace IsingMinusTwo

/-! ### `lem:fold` -/

theorem fold_min (w h u : ℝ) (hu : u = 1 ∨ u = -1) :
    min (2 * w * u * 1 + h * 1) (2 * w * u * (-1) + h * (-1)) =
      -(|h + 2 * w| + |h - 2 * w|) / 2 + ((|h - 2 * w| - |h + 2 * w|) / 2) * u := by
  rcases hu with rfl | rfl <;>
  rcases abs_cases (h + 2*w) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (h - 2*w) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  · rw [h1, h2]
    first
    | (rw [min_eq_left (by linarith)]; ring)
    | (rw [min_eq_right (by linarith)]; ring)

theorem fold_beta_clamp (w h : ℝ) (hw : w ≠ 0) :
    (|h - 2 * w| - |h + 2 * w|) / 2 =
      -(SignType.sign w : ℝ) * max (-2 * |w|) (min (2 * |w|) h) := by
  rcases lt_or_gt_of_ne hw with hw | hw
  · rw [sign_neg hw, abs_of_neg hw]
    simp only [SignType.coe_neg, SignType.coe_one, neg_neg, one_mul]
    rcases abs_cases (h + 2*w) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (h - 2*w) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith
  · rw [sign_pos hw, abs_of_pos hw]
    simp only [SignType.coe_one, neg_mul, one_mul]
    rcases abs_cases (h + 2*w) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (h - 2*w) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- The choice `s = -sign(2wu+h)` attains `-|2wu+h|`, the minimum of `(2wu+h)·s` over `s = ±1`. -/
theorem fold_argmin (a : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    -|a| ≤ a * s ∧ (a * (if 0 ≤ a then -1 else 1) = -|a|) := by
  constructor
  · rcases hs with rfl | rfl <;> cases abs_cases a <;> linarith
  · split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring


/-! ### `lem:fold`, full statement at the level of the energy -/

section foldfull

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `E_{A,h}(s) = Σ_{i,j} A_{ij} s_i s_j + Σ_i h_i s_i`. -/
def energy {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (h : ι → ℝ) (s : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * s i * s j + ∑ i, h i * s i

/-- Folded field: `h'_u = h_u - sign(w) max(-2|w|, min(2|w|, h_v))`, written with `β`. -/
noncomputable def foldField (h : Option κ → ℝ) (u : κ) (w : ℝ) : κ → ℝ :=
  fun i => h (some i) + if i = u then (|h none - 2 * w| - |h none + 2 * w|) / 2 else 0

theorem energy_fold_identity (A : Option κ → Option κ → ℝ) (h : Option κ → ℝ) (u : κ) (w : ℝ)
    (hsymm : ∀ i j, A i j = A j i) (hdiag : A none none = 0)
    (hrow : ∀ j, A none (some j) = if j = u then w else 0) (s : Option κ → ℝ) :
    energy A h s = energy (fun i j => A (some i) (some j)) (foldField h u w) (s ∘ some) +
      (2 * w * s (some u) * s none + h none * s none -
        (|h none - 2 * w| - |h none + 2 * w|) / 2 * s (some u)) := by
  have hcol : ∀ j, A (some j) none = if j = u then w else 0 := fun j => by rw [hsymm, hrow]
  simp only [energy, foldField, Fintype.sum_option, hdiag, hrow, hcol, Function.comp]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_mul,
    Finset.sum_add_distrib]
  ring

/-- `lem:fold`. Let `A` be symmetric with zero diagonal, indexed by `Option κ`, whose row `v = none`
has only the entry `w = A_{vu}` (possibly zero entries elsewhere are required to vanish). For
spins `s ∈ {±1}`, (i) every configuration has energy `≥ E_{A',h'}(s|_κ) + c`, and (ii) every
configuration `s'` of the folded problem extends, with `s_v = -sign(2 w s'_u + h_v)`, to one of
energy exactly `E_{A',h'}(s') + c`. Hence `min E_{A,h} = min E_{A',h'} + c`. -/
theorem fold_energy (A : Option κ → Option κ → ℝ) (h : Option κ → ℝ) (u : κ) (w : ℝ)
    (hsymm : ∀ i j, A i j = A j i) (hdiag : A none none = 0)
    (hrow : ∀ j, A none (some j) = if j = u then w else 0) :
    let c := -(|h none + 2 * w| + |h none - 2 * w|) / 2
    let A' : κ → κ → ℝ := fun i j => A (some i) (some j)
    (∀ s : Option κ → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
        energy A' (foldField h u w) (s ∘ some) + c ≤ energy A h s) ∧
    (∀ s' : κ → ℝ, (∀ i, s' i = 1 ∨ s' i = -1) →
        ∃ s : Option κ → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ s ∘ some = s' ∧
          s none = (if 0 ≤ 2 * w * s' u + h none then -1 else 1) ∧
          energy A h s = energy A' (foldField h u w) s' + c) := by
  intro c A'
  constructor
  · intro s hs
    rw [energy_fold_identity A h u w hsymm hdiag hrow s]
    have hm := fold_min w (h none) (s (some u)) (hs (some u))
    have hle : min (2 * w * s (some u) * 1 + h none * 1)
        (2 * w * s (some u) * (-1) + h none * (-1)) ≤
        2 * w * s (some u) * s none + h none * s none := by
      rcases hs none with e | e <;> rw [e]
      · exact min_le_left _ _
      · exact min_le_right _ _
    simp only [c, A']
    linarith
  · intro s' hs'
    let sv : ℝ := if 0 ≤ 2 * w * s' u + h none then -1 else 1
    refine ⟨fun o => o.elim sv s', ?_, rfl, rfl, ?_⟩
    · intro i; cases i with
      | none => simp only [Option.elim, sv]; split_ifs <;> simp
      | some i => exact hs' i
    · rw [energy_fold_identity A h u w hsymm hdiag hrow]
      simp only [Option.elim, Function.comp_def]
      have hm := fold_min w (h none) (s' u) (hs' u)
      have ha := (fold_argmin (2 * w * s' u + h none) 1 (Or.inl rfl)).2
      have : 2 * w * s' u * sv + h none * sv = -|2 * w * s' u + h none| := by
        rw [← ha]; simp only [sv]; ring
      have hmin : min (2 * w * s' u * 1 + h none * 1) (2 * w * s' u * (-1) + h none * (-1)) =
          -|2 * w * s' u + h none| := by
        rw [min_def]; split_ifs <;> cases abs_cases (2 * w * s' u + h none) <;> linarith
      simp only [c, A']
      linarith

end foldfull

/-! ### `lem:relay`, first step: uncut edges of a clique -/

/-- Edges of the complete graph on `α` are the 2-subsets; under a colouring `f`, the uncut edges are the
monochromatic ones. -/
def uncut {α : Type*} [Fintype α] [DecidableEq α] (f : α → Bool) : Finset (Finset α) :=
  (Finset.univ.powersetCard 2).filter (fun e => ∀ x ∈ e, ∀ y ∈ e, f x = f y)

theorem uncut_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → Bool) :
    uncut f = (Finset.univ.filter (fun x => f x = true)).powersetCard 2 ∪
      (Finset.univ.filter (fun x => f x = false)).powersetCard 2 := by
  ext e
  simp only [uncut, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hc, hm⟩
    obtain ⟨x, hx⟩ : e.Nonempty := by rw [← Finset.card_pos, hc]; norm_num
    cases hfx : f x
    · right; refine ⟨fun y hy => ?_, hc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hfx]; exact hm y hy x hx
    · left; refine ⟨fun y hy => ?_, hc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hfx]; exact hm y hy x hx
  · rintro (⟨hs, hc⟩ | ⟨hs, hc⟩) <;> refine ⟨hc, fun x hx y hy => ?_⟩
    · have := hs hx; have := hs hy; simp_all
    · have := hs hx; have := hs hy; simp_all

/-- Number of uncut edges of `K_n` under a bipartition with `a` vertices on one side:
`C(a,2) + C(n-a,2)`. -/
theorem card_uncut {α : Type*} [Fintype α] [DecidableEq α] (f : α → Bool) :
    (uncut f).card = (Finset.univ.filter (fun x => f x = true)).card.choose 2 +
      (Fintype.card α - (Finset.univ.filter (fun x => f x = true)).card).choose 2 := by
  rw [uncut_eq, Finset.card_union_of_disjoint, Finset.card_powersetCard, Finset.card_powersetCard]
  · congr 2
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun x => f x = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at h
    omega
  · rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    obtain ⟨x, hx⟩ : e.Nonempty := by rw [← Finset.card_pos, h1.2]; norm_num
    have := h1.1 hx; have := h2.1 hx; simp_all

theorem K6_uncut {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α = 6)
    (f : α → Bool) :
    6 ≤ (uncut f).card ∧
      ((uncut f).card = 6 ↔ (Finset.univ.filter (fun x => f x = true)).card = 3) := by
  rw [card_uncut, hα]
  have hle : (Finset.univ.filter (fun x => f x = true)).card ≤ 6 :=
    hα ▸ Finset.card_le_univ _
  generalize (Finset.univ.filter (fun x => f x = true)).card = a at hle ⊢
  interval_cases a <;> decide

theorem K5_uncut {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α = 5)
    (f : α → Bool) :
    4 ≤ (uncut f).card ∧
      ((uncut f).card = 4 ↔ (Finset.univ.filter (fun x => f x = true)).card ∈ ({2, 3} : Finset ℕ)) := by
  rw [card_uncut, hα]
  have hle : (Finset.univ.filter (fun x => f x = true)).card ≤ 5 :=
    hα ▸ Finset.card_le_univ _
  generalize (Finset.univ.filter (fun x => f x = true)).card = a at hle ⊢
  interval_cases a <;> decide

/-! ### `prop:distance`(b): the algebraic identity -/

theorem distance_identity (t : ℝ) (ht : 1 < t) :
    let T := t + 1 / t
    let ρ := t ^ 2
    let φ₀ := 1 / T + 1 / (T - 1 / T)
    (ρ + 1) * (ρ ^ 2 + ρ + 1) * (t - φ₀) = t * (ρ ^ 3 - ρ - 1) := by
  intro T ρ φ₀
  have ht0 : 0 < t := by linarith
  have hT : T = (t ^ 2 + 1) / t := by simp only [T]; field_simp
  have hT' : T - 1 / T = (t ^ 4 + t ^ 2 + 1) / (t * (t ^ 2 + 1)) := by
    rw [hT]; field_simp; ring
  have h1 : (0:ℝ) < t ^ 2 + 1 := by positivity
  have h2 : (0:ℝ) < t ^ 4 + t ^ 2 + 1 := by positivity
  simp only [φ₀, ρ]
  rw [hT', hT]
  field_simp
  ring

theorem distance_iff (t : ℝ) (ht : 1 < t) :
    let T := t + 1 / t
    let φ₀ := 1 / T + 1 / (T - 1 / T)
    (φ₀ < t ↔ t ^ 2 + 1 < (t ^ 2) ^ 3) := by
  intro T φ₀
  have key := distance_identity t ht
  simp only at key
  have hpos : (0:ℝ) < (t ^ 2 + 1) * ((t ^ 2) ^ 2 + t ^ 2 + 1) := by positivity
  have ht0 : 0 < t := by linarith
  constructor
  · intro h
    have : 0 < (t ^ 2 + 1) * ((t ^ 2) ^ 2 + t ^ 2 + 1) * (t - φ₀) :=
      mul_pos hpos (by linarith)
    rw [key] at this
    have := (pos_iff_pos_of_mul_pos this).mp ht0
    linarith
  · intro h
    have : 0 < t * ((t ^ 2) ^ 3 - t ^ 2 - 1) := mul_pos ht0 (by linarith)
    rw [← key] at this
    have := (pos_iff_pos_of_mul_pos this).mp hpos
    linarith

/-- Companion: `ψ(x) - x = (x - 1/t)(x - t)/(T - x)` for `ψ(x) = 1/(T - x)`. -/
theorem psi_identity (t x : ℝ) (ht : 1 < t) (hx : x ≠ t + 1 / t) :
    1 / (t + 1 / t - x) - x = (x - 1 / t) * (x - t) / (t + 1 / t - x) := by
  have ht0 : t ≠ 0 := by positivity
  have h1 : t + 1 / t - x = (t ^ 2 + 1 - t * x) / t := by field_simp
  have h2 : t ^ 2 + 1 - t * x ≠ 0 := by
    intro h; apply hx; field_simp; linarith
  rw [h1]
  field_simp
  ring

theorem psi_maps (t x : ℝ) (ht : 1 < t) (_hx0 : 0 ≤ x) (hxt : x < t) :
    0 < 1 / (t + 1 / t - x) ∧ 1 / (t + 1 / t - x) < t ∧
      (x < 1 / t → x < 1 / (t + 1 / t - x)) ∧ (1 / t < x → 1 / (t + 1 / t - x) < x) := by
  have ht0 : 0 < t := by linarith
  have hit : 0 < 1 / t := by positivity
  have hD : 0 < t + 1 / t - x := by linarith
  have hid := psi_identity t x ht (by linarith)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hD]
    have : 1 / t * t = 1 := by field_simp
    nlinarith
  · intro h
    have : 0 < (x - 1 / t) * (x - t) / (t + 1 / t - x) :=
      div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hD
    linarith
  · intro h
    have : (x - 1 / t) * (x - t) / (t + 1 / t - x) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hD
    linarith

/-! ### `prop:closed`, lower bound (parity) -/

section closed

variable {I U : Type*} [Fintype I] [DecidableEq U]

/-- `S_x = Σ_{i : u i = x} a_i s_i + Σ_{i : w i = x} b_i s_i`. -/
def S (u w : I → U) (a b s : I → ℤ) (x : U) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => u i = x), a i * s i +
    ∑ i ∈ Finset.univ.filter (fun i => w i = x), b i * s i

/-- Degree of an axis: number of incidences. -/
def deg (u w : I → U) (x : U) : ℕ :=
  (Finset.univ.filter (fun i => u i = x)).card + (Finset.univ.filter (fun i => w i = x)).card

lemma pm_one_cast {z : ℤ} (hz : z = 1 ∨ z = -1) : ((z : ZMod 2)) = 1 := by
  rcases hz with rfl | rfl <;> decide

theorem S_mod_two (u w : I → U) (a b s : I → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hb : ∀ i, b i = 1 ∨ b i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1) (x : U) :
    ((S u w a b s x : ℤ) : ZMod 2) = (deg u w x : ZMod 2) := by
  have hm : ∀ z y : ℤ, (z = 1 ∨ z = -1) → (y = 1 ∨ y = -1) → (((z * y : ℤ)) : ZMod 2) = 1 := by
    intro z y hz hy
    rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  simp only [S, deg, Int.cast_add, Int.cast_sum, Nat.cast_add]
  rw [Finset.sum_congr rfl (fun i _ => hm _ _ (ha i) (hs i)),
    Finset.sum_congr rfl (fun i _ => hm _ _ (hb i) (hs i))]
  simp

lemma sq_ge_one_of_odd {z : ℤ} (hz : (z : ZMod 2) = 1) : 1 ≤ z ^ 2 := by
  have : z ≠ 0 := by rintro rfl; simp at hz
  nlinarith [sq_nonneg z, Int.one_le_abs this, sq_abs z]

/-- `prop:closed`, lower bound: `Σ_u S_u² ≥ #{u : d_u odd}`. -/
theorem closed_lower [Fintype U] (u w : I → U) (a b s : I → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hb : ∀ i, b i = 1 ∨ b i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ((Finset.univ.filter (fun x => Odd (deg u w x))).card : ℤ) ≤
      ∑ x, (S u w a b s x) ^ 2 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with hodd
  · apply sq_ge_one_of_odd
    rw [S_mod_two u w a b s ha hb hs x]
    obtain ⟨k, hk⟩ := hodd
    rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
  · positivity

omit [Fintype I] in
lemma prod_sign_aux (x y : I → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (t : Finset I) :
    (∏ i ∈ t, (-(x i * y i)) = 1 ∧ (∑ i ∈ t, (x i + y i)) % 4 = 0) ∨
      (∏ i ∈ t, (-(x i * y i)) = -1 ∧ (∑ i ∈ t, (x i + y i)) % 4 = 2) := by
  classical
  induction t using Finset.induction_on with
  | empty => left; exact ⟨Finset.prod_empty, by rw [Finset.sum_empty]; rfl⟩
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    rcases hx j with h1 | h1 <;> rcases hy j with h2 | h2 <;> rw [h1, h2] <;>
      rcases ih with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;> rw [hp] <;> omega

/-- `prop:closed`, second term of the lower bound: if all degrees are even and
`∏ (-a_i b_i) = -1`, then `Σ_u S_u² ≥ 4`. -/
theorem closed_lower_even [Fintype U] (u w : I → U) (a b s : I → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hb : ∀ i, b i = 1 ∨ b i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (heven : ∀ x, Even (deg u w x)) (hprod : ∏ i, (-(a i * b i)) = -1) :
    4 ≤ ∑ x, (S u w a b s x) ^ 2 := by
  have hmul : ∀ z y : ℤ, (z = 1 ∨ z = -1) → (y = 1 ∨ y = -1) → (z * y = 1 ∨ z * y = -1) := by
    intro z y hz hy; rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  have hSeven : ∀ x, ((S u w a b s x : ℤ) : ZMod 2) = 0 := by
    intro x
    rw [S_mod_two u w a b s ha hb hs x]
    obtain ⟨k, hk⟩ := heven x
    rw [hk]; push_cast; rw [← two_mul, show (2 : ZMod 2) = 0 from rfl]; ring
  by_cases hall : ∀ x, S u w a b s x = 0
  · exfalso
    have htot : ∑ i, ((a i * s i) + (b i * s i)) = 0 := by
      have : ∑ x, S u w a b s x = ∑ i, ((a i * s i) + (b i * s i)) := by
        simp only [S, Finset.sum_add_distrib]
        rw [Finset.sum_fiberwise, Finset.sum_fiberwise]
      rw [← this]; simp [hall]
    have hp : ∏ i, (-((a i * s i) * (b i * s i))) = ∏ i, (-(a i * b i)) := by
      apply Finset.prod_congr rfl
      intro i _
      have : s i * s i = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
      calc -((a i * s i) * (b i * s i)) = -(a i * b i) * (s i * s i) := by ring
        _ = -(a i * b i) := by rw [this, mul_one]
    rcases prod_sign_aux (fun i => a i * s i) (fun i => b i * s i)
        (fun i => hmul _ _ (ha i) (hs i)) (fun i => hmul _ _ (hb i) (hs i)) Finset.univ with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hp, hprod] at h1; norm_num at h1
    · rw [htot] at h2; norm_num at h2
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    have h2 : (2 : ℤ) ∣ S u w a b s x := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hSeven x); exact_mod_cast this
    obtain ⟨k, hk⟩ := h2
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hx hk
    have : 4 ≤ (S u w a b s x) ^ 2 := by
      rw [hk]; nlinarith [Int.one_le_abs hk0, sq_abs k]
    calc (4 : ℤ) ≤ (S u w a b s x) ^ 2 := this
      _ ≤ ∑ y, (S u w a b s y) ^ 2 :=
        Finset.single_le_sum (f := fun y => (S u w a b s y) ^ 2) (fun y _ => sq_nonneg _)
          (Finset.mem_univ x)

end closed

end IsingMinusTwo

#print axioms IsingMinusTwo.fold_energy
#print axioms IsingMinusTwo.fold_min
#print axioms IsingMinusTwo.fold_beta_clamp
#print axioms IsingMinusTwo.card_uncut
#print axioms IsingMinusTwo.K6_uncut
#print axioms IsingMinusTwo.K5_uncut
#print axioms IsingMinusTwo.distance_identity
#print axioms IsingMinusTwo.distance_iff
#print axioms IsingMinusTwo.psi_maps
#print axioms IsingMinusTwo.closed_lower
#print axioms IsingMinusTwo.closed_lower_even
