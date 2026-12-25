/-
# Article D — `sec:algT`: the analysis of Algorithm T as a bound on resolution width

The search tree of Algorithm T (`sec:algT`) and `lem:width` are replaced by a direct induction that
builds the refutation: unit propagation (`up_exists`), the branching step of `lem:width`
(`Der.branch`) and the analysis of a phase (`lem:phase`, with the marks of its proof kept as a ghost
state and the counting of its proof turned into a potential function).
-/
import CompleteInstances.D_Res
import CompleteInstances.D_Count
import CompleteInstances.D_Lines

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace CompleteInstances

section Formula

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The clause `C_ℓ` of an instance `Φ` (`def:ls`): the literal at `x ∈ ℓ` is `(x, Φ ℓ x)`. -/
def clauseOf (Φ : Finset G → G → Bool) (ℓ : Finset G) : Clause G := ℓ.image (fun x => (x, Φ ℓ x))

/-- The CNF `⋀_ℓ C_ℓ` of an instance of `LS_p` on `G` (all lines of `G`). -/
noncomputable def cnf (Φ : Finset G → G → Bool) : Finset (Clause G) :=
  (linesIn (univ : Finset G)).image (clauseOf Φ)

lemma mem_clauseOf {Φ : Finset G → G → Bool} {ℓ : Finset G} {l : G × Bool} :
    l ∈ clauseOf Φ ℓ ↔ l.1 ∈ ℓ ∧ l.2 = Φ ℓ l.1 := by
  unfold clauseOf
  constructor
  · intro h; obtain ⟨x, hx, rfl⟩ := mem_image.1 h; exact ⟨hx, rfl⟩
  · intro h; exact mem_image.2 ⟨l.1, h.1, by ext <;> simp [h.2]⟩

lemma card_clauseOf (Φ : Finset G → G → Bool) (ℓ : Finset G) : (clauseOf Φ ℓ).card = ℓ.card :=
  card_image_of_injective _ (fun a b h => congrArg Prod.fst h)

lemma cnf_card_le (Φ : Finset G → G → Bool) : ∀ C ∈ cnf Φ, C.card ≤ 3 := by
  intro C hC
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hC
  rw [card_clauseOf, (mem_linesIn.1 hℓ).2.card_eq]

lemma lssat_iff (Φ : Finset G → G → Bool) (v : G → Bool) : LSSat Φ v ↔ CSat (cnf Φ) v := by
  constructor
  · intro h C hC
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hC
    obtain ⟨x, hx, hv⟩ := h ℓ (mem_linesIn.1 hℓ).2
    exact ⟨(x, Φ ℓ x), mem_clauseOf.2 ⟨hx, rfl⟩, hv⟩
  · intro h ℓ hl
    obtain ⟨l, hl', hv⟩ := h _ (mem_image_of_mem _ (mem_linesIn.2 ⟨subset_univ _, hl⟩))
    rw [mem_clauseOf] at hl'
    exact ⟨l.1, hl'.1, hv.trans hl'.2⟩

/-- The free set `S(ρ)`. -/
def freeSet (ρ : G → Option Bool) : Finset G := univ.filter (fun x => ρ x = none)

lemma mem_freeSet {ρ : G → Option Bool} {x : G} : x ∈ freeSet ρ ↔ ρ x = none := by
  simp [freeSet]

lemma freeSet_mono {ρ ρ' : G → Option Bool} (h : Ext ρ ρ') : freeSet ρ' ⊆ freeSet ρ := by
  intro x hx; rw [mem_freeSet] at hx ⊢; exact h.free hx

/-- `C_ℓ` is not satisfied by `ρ`. -/
def Unsat (Φ : Finset G → G → Bool) (ρ : G → Option Bool) (ℓ : Finset G) : Prop :=
  ∀ x ∈ ℓ, ρ x ≠ some (Φ ℓ x)

/-- The residual clause of `C_ℓ`. -/
def resid (Φ : Finset G → G → Bool) (ρ : G → Option Bool) (ℓ : Finset G) : Clause G :=
  (ℓ ∩ freeSet ρ).image (fun x => (x, Φ ℓ x))

lemma mem_resid {Φ : Finset G → G → Bool} {ρ : G → Option Bool} {ℓ : Finset G} {l : G × Bool} :
    l ∈ resid Φ ρ ℓ ↔ l.1 ∈ ℓ ∧ ρ l.1 = none ∧ l.2 = Φ ℓ l.1 := by
  unfold resid
  constructor
  · intro h; obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    rw [mem_inter, mem_freeSet] at hx; exact ⟨hx.1, hx.2, rfl⟩
  · intro h; exact mem_image.2 ⟨l.1, by rw [mem_inter, mem_freeSet]; exact ⟨h.1, h.2.1⟩,
      by ext <;> simp [h.2.2]⟩

lemma card_resid (Φ : Finset G → G → Bool) (ρ : G → Option Bool) (ℓ : Finset G) :
    (resid Φ ρ ℓ).card = (ℓ ∩ freeSet ρ).card :=
  card_image_of_injective _ (fun a b h => congrArg Prod.fst h)

lemma vars_resid (Φ : Finset G → G → Bool) (ρ : G → Option Bool) (ℓ : Finset G) :
    (resid Φ ρ ℓ).image Prod.fst = ℓ ∩ freeSet ρ := by
  ext x; simp [resid]

lemma mem_restr_cnf {Φ : Finset G → G → Bool} {ρ : G → Option Bool} {R : Clause G} :
    R ∈ restr (cnf Φ) ρ ↔ ∃ ℓ, IsLine ℓ ∧ Unsat Φ ρ ℓ ∧ R = resid Φ ρ ℓ := by
  rw [mem_restr]
  constructor
  · rintro ⟨C, hC, hns, rfl⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hC
    refine ⟨ℓ, (mem_linesIn.1 hℓ).2, fun x hx => hns (x, Φ ℓ x) (mem_clauseOf.2 ⟨hx, rfl⟩), ?_⟩
    ext l; simp only [mem_filter, mem_clauseOf, mem_resid]; tauto
  · rintro ⟨ℓ, hl, hns, rfl⟩
    refine ⟨clauseOf Φ ℓ, mem_image_of_mem _ (mem_linesIn.2 ⟨subset_univ _, hl⟩), ?_, ?_⟩
    · intro l hl'; rw [mem_clauseOf] at hl'; rw [hl'.2]; exact hns _ hl'.1
    · ext l; simp only [mem_filter, mem_clauseOf, mem_resid]; tauto

/-- A residual clause with at least two literals determines its line. -/
lemma resid_line_unique {Φ : Finset G → G → Bool} {ρ : G → Option Bool} {ℓ ℓ' : Finset G}
    (hl : IsLine ℓ) (hl' : IsLine ℓ') (h2 : 2 ≤ (ℓ ∩ freeSet ρ).card)
    (hsub : ℓ ∩ freeSet ρ ⊆ ℓ') : ℓ = ℓ' := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < (ℓ ∩ freeSet ρ).card)
  exact hl.eq_of_two hl' (mem_inter.1 ha).1 (mem_inter.1 hb).1 (hsub ha) (hsub hb) hab

end Formula

/-! ## Real algebra of the end of the proof of `lem:phase` -/

lemma bracket {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u / max 1 (Real.sqrt (u / v)) + max 1 (Real.sqrt (u / v)) * v ≤
      2 * Real.sqrt (u * v) + 2 * v := by
  have hsq := Real.sq_sqrt (div_nonneg hu hv.le)
  have hs0 := Real.sqrt_nonneg (u * v)
  rcases le_total (Real.sqrt (u / v)) 1 with h | h
  · rw [max_eq_left h]
    have h1 : u / v ≤ 1 := by nlinarith [Real.sqrt_nonneg (u / v)]
    have : u ≤ v := by rwa [div_le_one hv] at h1
    rw [div_one]; linarith
  · rw [max_eq_right h]
    set r := Real.sqrt (u / v) with hr
    have hr0 : 0 < r := by linarith
    have hu' : u = r ^ 2 * v := by rw [hsq]; field_simp
    have huv : Real.sqrt (u * v) = r * v := by
      rw [hu', show r ^ 2 * v * v = (r * v) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [huv, hu']; field_simp; nlinarith

/-- The algebra of the end of the proof of `lem:phase`. -/
lemma psi_alg {E T D1 D2 D3 τ k1 k2 : ℝ} (hE : 0 < E) (hT : 0 < T) (hD1 : 1 ≤ D1)
    (hD12 : D1 ≤ D2) (hD23 : D2 ≤ D3) (hτ : 1 ≤ τ) (hET : E ≤ τ * T)
    (hk1 : k1 ≤ 3 * E / D1) (hk2 : k2 ≤ 3 * E / D2) (hk1' : 0 ≤ k1) (hk2' : 0 ≤ k2) :
    1 + k2 / max 1 (Real.sqrt (3 * E / D2 * (T * D3 / (12 * E)) / (3 * (3 * E / D1)))) +
      k1 / max 1 (Real.sqrt (3 * E / D1 * (T * D3 / (12 * E)) / (3 * (3 * E / D2)))) +
      (3 * max 1 (Real.sqrt (3 * E / D2 * (T * D3 / (12 * E)) / (3 * (3 * E / D1)))) * k1 +
        3 * max 1 (Real.sqrt (3 * E / D1 * (T * D3 / (12 * E)) / (3 * (3 * E / D2)))) * k2 - 0) /
        (T * D3 / (12 * E)) ≤
      1 + 504 * τ ^ 2 * (T / Real.sqrt (D1 * D2 * D3)) := by
  have hD2 : 0 < D2 := by linarith
  have hD3 : 0 < D3 := by linarith
  set s1 := 3 * E / D1 with hs1
  set s2 := 3 * E / D2 with hs2
  set g := T * D3 / (12 * E) with hg
  have hgp : 0 < g := by positivity
  have hs1p : 0 < s1 := by positivity
  have hs2p : 0 < s2 := by positivity
  have hs21 : s2 ≤ s1 := by rw [hs1, hs2]; exact div_le_div_of_nonneg_left (by positivity) (by linarith) hD12
  set h1 := max 1 (Real.sqrt (s2 * g / (3 * s1)))
  set h2 := max 1 (Real.sqrt (s1 * g / (3 * s2)))
  have hh1 : 1 ≤ h1 := le_max_left _ _
  have hh2 : 1 ≤ h2 := le_max_left _ _
  have e1 : s2 * g / (3 * s1) = s2 / (3 * s1 / g) := by field_simp
  have e2 : s1 * g / (3 * s2) = s1 / (3 * s2 / g) := by field_simp
  have b1 := bracket hs2p.le (show 0 < 3 * s1 / g by positivity)
  have b2 := bracket hs1p.le (show 0 < 3 * s2 / g by positivity)
  rw [← e1] at b1; rw [← e2] at b2
  -- monotonicity in `k1, k2`
  have m1 : 1 + k2 / h1 + k1 / h2 + (3 * h1 * k1 + 3 * h2 * k2 - 0) / g ≤
      1 + (s2 / h1 + h1 * (3 * s1 / g)) + (s1 / h2 + h2 * (3 * s2 / g)) := by
    have a1 : k2 / h1 ≤ s2 / h1 := div_le_div_of_nonneg_right hk2 (by linarith)
    have a2 : k1 / h2 ≤ s1 / h2 := div_le_div_of_nonneg_right hk1 (by linarith)
    have a3 : (3 * h1 * k1 + 3 * h2 * k2 - 0) / g ≤ h1 * (3 * s1 / g) + h2 * (3 * s2 / g) := by
      rw [show h1 * (3 * s1 / g) + h2 * (3 * s2 / g) = (3 * h1 * s1 + 3 * h2 * s2) / g by ring]
      apply div_le_div_of_nonneg_right _ hgp.le
      nlinarith
    linarith
  -- the two square roots
  have hPi : 0 < D1 * D2 * D3 := by positivity
  have hsPi := Real.sqrt_pos.2 hPi
  have hsqPi := Real.sq_sqrt hPi.le
  set Y := 18 * τ ^ 2 * (T / Real.sqrt (D1 * D2 * D3)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hE3 : E ^ 3 ≤ τ ^ 4 * T ^ 3 := by
    have : E ^ 3 ≤ (τ * T) ^ 3 := pow_le_pow_left₀ hE.le hET 3
    have : (τ * T) ^ 3 ≤ τ ^ 4 * T ^ 3 := by
      rw [mul_pow]; have : τ ^ 3 ≤ τ ^ 4 := pow_le_pow_right₀ hτ (by norm_num)
      nlinarith [pow_pos hT 3]
    linarith
  have r1 : Real.sqrt (s2 * (3 * s1 / g)) ≤ Y := by
    rw [← Real.sqrt_sq hY0]; apply Real.sqrt_le_sqrt
    rw [hY, mul_pow, div_pow, hsqPi, hs1, hs2, hg]
    field_simp
    nlinarith [hE3]
  have r2 : Real.sqrt (s1 * (3 * s2 / g)) ≤ Y := by
    rw [show s1 * (3 * s2 / g) = s2 * (3 * s1 / g) by ring]; exact r1
  have r3 : 2 * (3 * s1 / g) + 2 * (3 * s2 / g) ≤ 432 * τ ^ 2 * (T / Real.sqrt (D1 * D2 * D3)) := by
    have : 2 * (3 * s1 / g) + 2 * (3 * s2 / g) ≤ 12 * s1 / g := by
      rw [show 12 * s1 / g = 2 * (3 * s1 / g) + 2 * (3 * s1 / g) by ring]
      have : 3 * s2 / g ≤ 3 * s1 / g := div_le_div_of_nonneg_right (by linarith) hgp.le
      linarith
    refine this.trans ?_
    have hDD : Real.sqrt (D1 * D2 * D3) ≤ D1 * D3 := by
      rw [show D1 * D2 * D3 = D1 * D3 * D2 by ring]
      calc Real.sqrt (D1 * D3 * D2) ≤ Real.sqrt ((D1 * D3) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have h21 : D2 ≤ D1 * D3 := by nlinarith
            have : D1 * D3 * D2 ≤ D1 * D3 * (D1 * D3) :=
              mul_le_mul_of_nonneg_left h21 (by positivity)
            nlinarith
        _ = D1 * D3 := Real.sqrt_sq (by positivity)
    have hE2 : E ^ 2 ≤ τ ^ 2 * T ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hE.le hET 2
    calc 12 * s1 / g = 432 * E ^ 2 / (T * (D1 * D3)) := by
          rw [hs1, hg]; field_simp; ring
      _ ≤ 432 * (τ ^ 2 * T ^ 2) / (T * (D1 * D3)) := by gcongr
      _ = 432 * τ ^ 2 * (T / (D1 * D3)) := by field_simp
      _ ≤ 432 * τ ^ 2 * (T / Real.sqrt (D1 * D2 * D3)) := by
          gcongr
  have := m1.trans (add_le_add (add_le_add le_rfl b1) b2)
  have hfin : 1 + (2 * Real.sqrt (s2 * (3 * s1 / g)) + 2 * (3 * s1 / g)) +
      (2 * Real.sqrt (s1 * (3 * s2 / g)) + 2 * (3 * s2 / g)) ≤
      1 + 504 * τ ^ 2 * (T / Real.sqrt (D1 * D2 * D3)) := by
    rw [hY] at r1 r2; nlinarith
  linarith

/-! ## The parameters of a phase, the marks and the potential -/

/-- The parameters of a phase (step 3 of `Solve`): the free set `S₀`, the type `(c₁, c₂, c₃)` and
the set `𝒯` of lines of that type. -/
structure Phase (G : Type*) where
  S0 : Finset G
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  T : Finset (Finset G)

namespace Phase

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (P : Phase G)
  (Φ : Finset G → G → Bool)

/-- The points of `S₀` of class `c` (`d_{S₀}(x) ≥ 1`, `⌊log₂ d_{S₀}(x)⌋ = c`). -/
noncomputable def K (c : ℕ) : Finset G :=
  P.S0.filter (fun x => 1 ≤ deg P.S0 x ∧ Nat.log 2 (deg P.S0 x) = c)

noncomputable def E : ℝ := (linesIn P.S0).card
noncomputable def TT : ℝ := P.T.card
noncomputable def s (c : ℕ) : ℝ := 3 * P.E / 2 ^ c
noncomputable def g : ℝ := P.TT * 2 ^ P.c3 / (12 * P.E)
noncomputable def h1 : ℝ := max 1 (Real.sqrt (P.s P.c2 * P.g / (3 * P.s P.c1)))
noncomputable def h2 : ℝ := max 1 (Real.sqrt (P.s P.c1 * P.g / (3 * P.s P.c2)))

/-- Live marks: marks both of whose points are free. -/
def live (ρ : G → Option Bool) (Mk : Finset (Finset G)) : Finset (Finset G) :=
  Mk.filter (· ⊆ freeSet ρ)

def liveAt (ρ : G → Option Bool) (Mk : Finset (Finset G)) (y : G) : Finset (Finset G) :=
  (live ρ Mk).filter (y ∈ ·)

/-- The potential: `1 + |K₂ ∩ S|/h₁ + |K₁ ∩ S|/h₂ + (3h₁|K₁ ∩ S| + 3h₂|K₂ ∩ S| - #live marks)/g`.
It bounds the number of costly children still to come in the phase (proof of `lem:phase`). -/
noncomputable def Phic (ρ : G → Option Bool) (Mk : Finset (Finset G)) : ℝ :=
  (3 * P.h1 * (P.K P.c1 ∩ freeSet ρ).card + 3 * P.h2 * (P.K P.c2 ∩ freeSet ρ).card -
      (live ρ Mk).card) / P.g

noncomputable def Psi (ρ : G → Option Bool) (Mk : Finset (Finset G)) : ℝ :=
  1 + ((P.K P.c2 ∩ freeSet ρ).card : ℝ) / P.h1 + ((P.K P.c1 ∩ freeSet ρ).card : ℝ) / P.h2 +
    P.Phic ρ Mk

/-- The invariant of the marks: each mark is the residual pair `ℓ ∖ {z}` of a line whose point `z`
is assigned so as to falsify its literal, with points of classes `c₁, c₂`; and a free point of class
`c_a` lies in fewer than `2h_a + 1` live marks. -/
def Inv (ρ : G → Option Bool) (Mk : Finset (Finset G)) : Prop :=
  (∀ e ∈ Mk, ∃ ℓ z, IsLine ℓ ∧ z ∈ ℓ ∧ e = ℓ.erase z ∧ ρ z = some (!Φ ℓ z) ∧
    ∃ u v, e = {u, v} ∧ u ≠ v ∧ u ∈ P.K P.c1 ∧ v ∈ P.K P.c2) ∧
  ∀ y ∈ freeSet ρ, (y ∈ P.K P.c1 → ((liveAt ρ Mk y).card : ℝ) < 2 * P.h1 + 1) ∧
    (y ∈ P.K P.c2 → ((liveAt ρ Mk y).card : ℝ) < 2 * P.h2 + 1)

lemma one_le_h1 : 1 ≤ P.h1 := le_max_left _ _
lemma one_le_h2 : 1 ≤ P.h2 := le_max_left _ _

lemma K_sub (c : ℕ) : P.K c ⊆ P.S0 := filter_subset _ _

lemma mem_K {c : ℕ} {x : G} : x ∈ P.K c ↔ x ∈ P.S0 ∧ 1 ≤ deg P.S0 x ∧ Nat.log 2 (deg P.S0 x) = c := by
  simp [K]

lemma K_disj {c c' : ℕ} (h : c ≠ c') : Disjoint (P.K c) (P.K c') := by
  rw [disjoint_left]; intro x h1 h2
  exact h ((P.mem_K.1 h1).2.2.symm.trans (P.mem_K.1 h2).2.2)

/-- `|K_c| ≤ s_c = 3E/2^c`. -/
lemma card_K_le (c : ℕ) : ((P.K c).card : ℝ) ≤ P.s c := by
  unfold s E
  rw [le_div_iff₀ (by positivity)]
  have hsum := sum_deg P.S0
  have h1 : ∑ x ∈ P.K c, 2 ^ c ≤ ∑ x ∈ P.K c, deg P.S0 x := by
    refine sum_le_sum (fun x hx => ?_)
    obtain ⟨-, h1, h2⟩ := P.mem_K.1 hx
    rw [← h2]; exact Nat.pow_log_le_self 2 (by omega)
  have h2 : ∑ x ∈ P.K c, deg P.S0 x ≤ ∑ x ∈ P.S0, deg P.S0 x :=
    sum_le_sum_of_subset (P.K_sub c)
  rw [sum_const, smul_eq_mul] at h1
  have : (P.K c).card * 2 ^ c ≤ 3 * (linesIn P.S0).card := by omega
  exact_mod_cast this

/-- Monotonicity of the invariant and of the potential under extension of the assignment. -/
lemma mono {ρ ρ' : G → Option Bool} {Mk : Finset (Finset G)} (hext : Ext ρ ρ')
    (hinv : P.Inv Φ ρ Mk) (hg : 0 < P.g) :
    P.Inv Φ ρ' Mk ∧ P.Phic ρ' Mk ≤ P.Phic ρ Mk ∧ P.Psi ρ' Mk ≤ P.Psi ρ Mk := by
  have hS := freeSet_mono hext
  have hlive : live ρ' Mk ⊆ live ρ Mk := by
    intro e he; simp only [live, mem_filter] at he ⊢; exact ⟨he.1, he.2.trans hS⟩
  have hliveAt : ∀ y, liveAt ρ' Mk y ⊆ liveAt ρ Mk y := by
    intro y e he; simp only [liveAt, mem_filter] at he ⊢; exact ⟨hlive he.1, he.2⟩
  refine ⟨⟨fun e he => ?_, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨ℓ, z, hl, hz, he', hρ, rest⟩ := hinv.1 e he
    exact ⟨ℓ, z, hl, hz, he', hext _ _ hρ, rest⟩
  · obtain ⟨a1, a2⟩ := hinv.2 y (hS hy)
    have c := card_le_card (hliveAt y)
    refine ⟨fun h => lt_of_le_of_lt (by exact_mod_cast c) (a1 h),
      fun h => lt_of_le_of_lt (by exact_mod_cast c) (a2 h)⟩
  · -- the potential
    set S := freeSet ρ
    set S' := freeSet ρ'
    have hh1 := P.one_le_h1
    have hh2 := P.one_le_h2
    have k1 : ((P.K P.c1 ∩ S').card : ℝ) + (P.K P.c1 ∩ (S \ S')).card = (P.K P.c1 ∩ S).card := by
      have : P.K P.c1 ∩ S = (P.K P.c1 ∩ S') ∪ (P.K P.c1 ∩ (S \ S')) := by
        ext x; simp only [mem_inter, mem_union, mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩; by_cases h : x ∈ S' <;> simp_all
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, by first | exact hS h2 | exact h2⟩
      rw [this, card_union_of_disjoint]; · push_cast; ring
      rw [disjoint_left]; intro x h1 h2
      exact (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).2
    have k2 : ((P.K P.c2 ∩ S').card : ℝ) + (P.K P.c2 ∩ (S \ S')).card = (P.K P.c2 ∩ S).card := by
      have : P.K P.c2 ∩ S = (P.K P.c2 ∩ S') ∪ (P.K P.c2 ∩ (S \ S')) := by
        ext x; simp only [mem_inter, mem_union, mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩; by_cases h : x ∈ S' <;> simp_all
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, by first | exact hS h2 | exact h2⟩
      rw [this, card_union_of_disjoint]; · push_cast; ring
      rw [disjoint_left]; intro x h1 h2
      exact (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).2
    -- dying marks
    have hdie : ((live ρ Mk).card : ℝ) ≤ (live ρ' Mk).card +
        (3 * P.h1 * (P.K P.c1 ∩ (S \ S')).card + 3 * P.h2 * (P.K P.c2 ∩ (S \ S')).card) := by
      have hsub : live ρ Mk \ live ρ' Mk ⊆ (S \ S').biUnion (liveAt ρ Mk) := by
        intro e he
        rw [mem_sdiff] at he
        simp only [live, mem_filter, not_and] at he
        obtain ⟨⟨heM, heS⟩, hn⟩ := he
        have : ¬ e ⊆ S' := hn heM
        obtain ⟨y, hye, hyS'⟩ := not_subset.1 this
        exact mem_biUnion.2 ⟨y, mem_sdiff.2 ⟨heS hye, hyS'⟩,
          mem_filter.2 ⟨mem_filter.2 ⟨heM, heS⟩, hye⟩⟩
      have c1 : (live ρ Mk).card ≤ (live ρ' Mk).card + (live ρ Mk \ live ρ' Mk).card := by
        rw [card_sdiff_of_subset hlive]; omega
      have c2 : ((live ρ Mk \ live ρ' Mk).card : ℝ) ≤ ∑ y ∈ S \ S', ((liveAt ρ Mk y).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      have c3 : ∀ y ∈ S \ S', ((liveAt ρ Mk y).card : ℝ) ≤
          (if y ∈ P.K P.c1 then 3 * P.h1 else 0) + (if y ∈ P.K P.c2 then 3 * P.h2 else 0) := by
        intro y hy
        have hyS := (mem_sdiff.1 hy).1
        obtain ⟨a1, a2⟩ := hinv.2 y hyS
        by_cases y1 : y ∈ P.K P.c1
        · have := a1 y1; simp only [y1, ite_true]; split_ifs <;> linarith
        · by_cases y2 : y ∈ P.K P.c2
          · have := a2 y2; simp only [y1, y2, ite_true, ite_false]; linarith
          · simp only [y1, y2, ite_false, add_zero]
            have : liveAt ρ Mk y = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro e he
              simp only [liveAt, live, mem_filter] at he
              obtain ⟨⟨heM, -⟩, hye⟩ := he
              obtain ⟨-, -, -, -, -, -, u, v, rfl, -, hu, hv⟩ := hinv.1 e heM
              simp only [mem_insert, mem_singleton] at hye
              rcases hye with rfl | rfl
              · exact y1 hu
              · exact y2 hv
            simp [this]
      have c4 := sum_le_sum c3
      simp only [sum_add_distrib, sum_ite, sum_const, smul_zero, add_zero,
        nsmul_eq_mul] at c4
      have e1 : (S \ S').filter (· ∈ P.K P.c1) = P.K P.c1 ∩ (S \ S') := by
        ext x; simp [and_comm]
      have e2 : (S \ S').filter (· ∈ P.K P.c2) = P.K P.c2 ∩ (S \ S') := by
        ext x; simp [and_comm]
      rw [e1, e2] at c4
      have : ((live ρ Mk).card : ℝ) ≤ (live ρ' Mk).card + (live ρ Mk \ live ρ' Mk).card := by
        exact_mod_cast c1
      linarith
    unfold Psi Phic
    have hb1 : ((P.K P.c2 ∩ S').card : ℝ) / P.h1 ≤ ((P.K P.c2 ∩ S).card : ℝ) / P.h1 := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact_mod_cast card_le_card (inter_subset_inter_left hS)
    have hb2 : ((P.K P.c1 ∩ S').card : ℝ) / P.h2 ≤ ((P.K P.c1 ∩ S).card : ℝ) / P.h2 := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact_mod_cast card_le_card (inter_subset_inter_left hS)
    have hc : (3 * P.h1 * (P.K P.c1 ∩ S').card + 3 * P.h2 * (P.K P.c2 ∩ S').card -
        (live ρ' Mk).card) / P.g ≤ (3 * P.h1 * (P.K P.c1 ∩ S).card +
        3 * P.h2 * (P.K P.c2 ∩ S).card - (live ρ Mk).card) / P.g := by
      apply div_le_div_of_nonneg_right _ hg.le
      rw [← k1, ← k2]; nlinarith
    exact ⟨hc, by linarith⟩

/-- The potential is at least `1`. -/
lemma one_le_Psi {ρ : G → Option Bool} {Mk : Finset (Finset G)} (hinv : P.Inv Φ ρ Mk)
    (hg : 0 < P.g) : 1 ≤ P.Psi ρ Mk := by
  have hh1 := P.one_le_h1
  have hh2 := P.one_le_h2
  -- every live mark has a point of `K₁ ∩ S`
  have hsub : live ρ Mk ⊆ (P.K P.c1 ∩ freeSet ρ).biUnion (liveAt ρ Mk) := by
    intro e he
    have he' := he
    simp only [live, mem_filter] at he'
    obtain ⟨-, -, -, -, -, -, u, v, rfl, -, hu, -⟩ := hinv.1 e he'.1
    have huS : u ∈ freeSet ρ := he'.2 (by simp)
    exact mem_biUnion.2 ⟨u, mem_inter.2 ⟨hu, huS⟩, mem_filter.2 ⟨he, by simp⟩⟩
  have c1 : ((live ρ Mk).card : ℝ) ≤ ∑ y ∈ P.K P.c1 ∩ freeSet ρ, ((liveAt ρ Mk y).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have c2 : ∑ y ∈ P.K P.c1 ∩ freeSet ρ, ((liveAt ρ Mk y).card : ℝ) ≤
      ∑ y ∈ P.K P.c1 ∩ freeSet ρ, 3 * P.h1 := by
    refine sum_le_sum (fun y hy => ?_)
    have := (hinv.2 y (mem_inter.1 hy).2).1 (mem_inter.1 hy).1
    linarith
  rw [sum_const, nsmul_eq_mul] at c2
  unfold Psi Phic
  have : 0 ≤ (3 * P.h1 * (P.K P.c1 ∩ freeSet ρ).card + 3 * P.h2 * (P.K P.c2 ∩ freeSet ρ).card -
      (live ρ Mk).card) / P.g := by
    apply div_nonneg _ hg.le
    have : (0 : ℝ) ≤ 3 * P.h2 * (P.K P.c2 ∩ freeSet ρ).card := by positivity
    linarith
  have : (0 : ℝ) ≤ ((P.K P.c2 ∩ freeSet ρ).card : ℝ) / P.h1 := by positivity
  have : (0 : ℝ) ≤ ((P.K P.c1 ∩ freeSet ρ).card : ℝ) / P.h2 := by positivity
  linarith

/-- Relevant residual clauses (step 2 of `Phase`): width `2`, points of classes `c₁` and `c₂`. -/
def Rel (ρ : G → Option Bool) (R : Clause G) : Prop :=
  R ∈ restr (cnf Φ) ρ ∧ ∃ u v, R.image Prod.fst = {u, v} ∧ u ≠ v ∧ u ∈ P.K P.c1 ∧ v ∈ P.K P.c2

/-- The number of relevant clauses in which the literal `l` occurs. -/
noncomputable def occ (ρ : G → Option Bool) (l : G × Bool) : ℕ := by
  classical exact ((restr (cnf Φ) ρ).filter (fun R => P.Rel Φ ρ R ∧ l ∈ R)).card

lemma pair_three {u v w y p : G} (hw : w ∈ ({u, v} : Finset G)) (hy : y ∈ ({u, v} : Finset G))
    (hp : p ∈ ({u, v} : Finset G)) (hyp : y ≠ p) : w = y ∨ w = p := by
  simp only [mem_insert, mem_singleton] at hw hy hp
  rcases hw with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hp with rfl | rfl <;> simp_all

lemma K_eq_of_mem {c c' : ℕ} {y : G} (h : y ∈ P.K c) (h' : y ∈ P.K c') : P.K c = P.K c' := by
  rw [(P.mem_K.1 h).2.2.symm.trans (P.mem_K.1 h').2.2]

/-- Rule (b), costly child: the partners of the `≥ h_a` relevant clauses of `λ` get assigned by unit
propagation, so the potential drops by at least `1`. -/
lemma ruleB_costly {ρ ρ'' : G → Option Bool} {Mk : Finset (Finset G)} {y : G} {β : Bool}
    (hy : ρ y = none) (hext : Ext (upd ρ y (!β)) ρ'') (hcl : Closed (cnf Φ) ρ'')
    (hinv : P.Inv Φ ρ Mk) (hg : 0 < P.g)
    (hb : (y ∈ P.K P.c1 ∧ P.h1 ≤ P.occ Φ ρ (y, β)) ∨ (y ∈ P.K P.c2 ∧ P.h2 ≤ P.occ Φ ρ (y, β))) :
    P.Inv Φ ρ'' Mk ∧ P.Psi ρ'' Mk ≤ P.Psi ρ Mk - 1 := by
  classical
  have hext' : Ext ρ ρ'' := (ext_upd hy _).trans hext
  obtain ⟨hinv'', hphic, -⟩ := P.mono Φ hext' hinv hg
  refine ⟨hinv'', ?_⟩
  set S := freeSet ρ
  set S'' := freeSet ρ''
  have hS : S'' ⊆ S := freeSet_mono hext'
  set 𝓡 := (restr (cnf Φ) ρ).filter (fun R => P.Rel Φ ρ R ∧ (y, β) ∈ R)
  have hocc : (P.occ Φ ρ (y, β) : ℝ) = 𝓡.card := by
    simp only [occ, 𝓡]
  set Pt := 𝓡.biUnion (fun R => (R.image Prod.fst).erase y)
  -- the structure of a clause of `𝓡`
  have hstr : ∀ R ∈ 𝓡, ∃ ℓ u v, IsLine ℓ ∧ Unsat Φ ρ ℓ ∧ R = resid Φ ρ ℓ ∧
      R.image Prod.fst = {u, v} ∧ u ≠ v ∧ u ∈ P.K P.c1 ∧ v ∈ P.K P.c2 ∧ y ∈ R.image Prod.fst := by
    intro R hR
    rw [mem_filter] at hR
    obtain ⟨hRr, ⟨-, u, v, huv, hne, hu, hv⟩, hyR⟩ := hR
    obtain ⟨ℓ, hl, hun, rfl⟩ := mem_restr_cnf.1 hRr
    exact ⟨ℓ, u, v, hl, hun, rfl, huv, hne, hu, hv, mem_image_of_mem _ hyR⟩
  have hk1 : ∀ R ∈ 𝓡, ((R.image Prod.fst).erase y).card = 1 := by
    intro R hR
    obtain ⟨ℓ, u, v, -, -, -, huv, hne, -, -, hyR⟩ := hstr R hR
    rw [card_erase_of_mem hyR, huv, card_pair hne]
  have hk2 : ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R ≠ R' →
      Disjoint ((R.image Prod.fst).erase y) ((R'.image Prod.fst).erase y) := by
    intro R hR R' hR' hne
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨ℓ, -, -, hl, -, rfl, -, -, -, -, hyR⟩ := hstr R hR
    obtain ⟨ℓ', -, -, hl', -, rfl, -, -, -, -, hyR'⟩ := hstr R' hR'
    rw [vars_resid] at hp hp' hyR hyR'
    apply hne
    rw [hl.eq_of_two hl' (mem_inter.1 hyR).1 (mem_inter.1 (mem_of_mem_erase hp)).1
      (mem_inter.1 hyR').1 (mem_inter.1 (mem_of_mem_erase hp')).1 (ne_of_mem_erase hp).symm]
  have hPt : Pt.card = 𝓡.card := by
    rw [card_biUnion hk2, sum_congr rfl hk1, sum_const, smul_eq_mul, mul_one]
  have hk3 : Pt ⊆ S \ S'' := by
    intro p hp
    obtain ⟨R, hR, hpR⟩ := mem_biUnion.1 hp
    obtain ⟨ℓ, u, v, hl, hun, rfl, -, -, -, -, hyR⟩ := hstr R hR
    rw [vars_resid] at hpR hyR
    have hpy := ne_of_mem_erase hpR
    have hpℓ := (mem_inter.1 (mem_of_mem_erase hpR)).1
    have hpS := (mem_inter.1 (mem_of_mem_erase hpR)).2
    refine mem_sdiff.2 ⟨hpS, fun hpS'' => ?_⟩
    -- otherwise `C_ℓ` has the residual clause `{μ}` under `ρ''`
    have hℓS : ∀ w ∈ ℓ ∩ S, w = y ∨ w = p := by
      intro w hw
      obtain ⟨-, u', v', -, -, -, huv', -⟩ := hstr _ hR
      have hw2 : w ∈ ({u', v'} : Finset G) := by rw [← huv', vars_resid]; exact hw
      have hpuv : p ∈ ({u', v'} : Finset G) := by
        rw [← huv', vars_resid]; exact mem_of_mem_erase hpR
      have hyuv : y ∈ ({u', v'} : Finset G) := by rw [← huv', vars_resid]; exact hyR
      exact pair_three hw2 hyuv hpuv hpy.symm
    have hβ : β = Φ ℓ y := (mem_resid.1 (mem_filter.1 hR).2.2).2.2
    have hρ''y : ρ'' y = some (!β) := hext y (!β) (by simp [upd])
    have hun'' : Unsat Φ ρ'' ℓ := by
      intro x hx
      by_cases hxS : x ∈ S
      · rcases hℓS x (mem_inter.2 ⟨hx, hxS⟩) with rfl | rfl
        · rw [hρ''y, hβ]; cases Φ ℓ x <;> simp
        · rw [mem_freeSet.1 hpS'']; simp
      · have hρx : ρ x ≠ none := fun h => hxS (mem_freeSet.2 h)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hρx
        rw [hext' x b hb]
        have := hun x hx; rw [hb] at this; exact this
    have hmem : resid Φ ρ'' ℓ ∈ restr (cnf Φ) ρ'' := mem_restr_cnf.2 ⟨ℓ, hl, hun'', rfl⟩
    have hc := hcl _ hmem
    rw [card_resid] at hc
    change 2 ≤ (ℓ ∩ S'').card at hc
    have : ℓ ∩ S'' ⊆ {p} := by
      intro w hw
      rw [mem_inter] at hw
      rcases hℓS w (mem_inter.2 ⟨hw.1, hS hw.2⟩) with rfl | rfl
      · have := mem_freeSet.1 hw.2; rw [hρ''y] at this; cases this
      · exact mem_singleton_self _
    have := card_le_card this
    rw [card_singleton] at this
    omega
  -- partners lie in the other class
  have hpart : ∀ p ∈ Pt, (y ∈ P.K P.c1 → p ∈ P.K P.c2) ∧ (y ∈ P.K P.c2 → p ∈ P.K P.c1) := by
    intro p hp
    obtain ⟨R, hR, hpR⟩ := mem_biUnion.1 hp
    obtain ⟨ℓ, u, v, -, -, -, huv, hne, hu, hv, hyR⟩ := hstr R hR
    have hpy := ne_of_mem_erase hpR
    have hpuv := mem_of_mem_erase hpR
    rw [huv] at hpuv hyR
    simp only [mem_insert, mem_singleton] at hpuv hyR
    constructor
    · intro hy1
      rcases hpuv with rfl | rfl
      · rcases hyR with rfl | rfl
        · exact absurd rfl hpy
        · rw [← P.K_eq_of_mem hy1 hv]; exact hu
      · exact hv
    · intro hy2
      rcases hpuv with rfl | rfl
      · exact hu
      · rcases hyR with rfl | rfl
        · rw [← P.K_eq_of_mem hy2 hu]; exact hv
        · exact absurd rfl hpy
  have hcount : ∀ c, (∀ p ∈ Pt, p ∈ P.K c) →
      ((P.K c ∩ S'').card : ℝ) + 𝓡.card ≤ (P.K c ∩ S).card := by
    intro c hc
    have hdisj : Disjoint (P.K c ∩ S'') Pt := by
      rw [disjoint_left]; intro w hw hwP
      exact (mem_sdiff.1 (hk3 hwP)).2 (mem_inter.1 hw).2
    have hsub : (P.K c ∩ S'') ∪ Pt ⊆ P.K c ∩ S := by
      intro w hw
      rcases mem_union.1 hw with hw | hw
      · exact mem_inter.2 ⟨(mem_inter.1 hw).1, hS (mem_inter.1 hw).2⟩
      · exact mem_inter.2 ⟨hc w hw, (mem_sdiff.1 (hk3 hw)).1⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hPt] at this
    exact_mod_cast this
  have hh1 := P.one_le_h1
  have hh2 := P.one_le_h2
  have m1 : ((P.K P.c1 ∩ S'').card : ℝ) ≤ (P.K P.c1 ∩ S).card := by
    exact_mod_cast card_le_card (inter_subset_inter_left hS)
  have m2 : ((P.K P.c2 ∩ S'').card : ℝ) ≤ (P.K P.c2 ∩ S).card := by
    exact_mod_cast card_le_card (inter_subset_inter_left hS)
  unfold Psi
  rcases hb with ⟨hy1, hocc1⟩ | ⟨hy2, hocc2⟩
  · have := hcount P.c2 (fun p hp => (hpart p hp).1 hy1)
    rw [hocc] at hocc1
    have e1 : ((P.K P.c2 ∩ S'').card : ℝ) / P.h1 ≤ ((P.K P.c2 ∩ S).card : ℝ) / P.h1 - 1 := by
      rw [le_sub_iff_add_le, div_add_one (by linarith), div_le_div_iff_of_pos_right (by linarith)]
      linarith
    have e2 : ((P.K P.c1 ∩ S'').card : ℝ) / P.h2 ≤ ((P.K P.c1 ∩ S).card : ℝ) / P.h2 :=
      div_le_div_of_nonneg_right m1 (by linarith)
    linarith
  · have := hcount P.c1 (fun p hp => (hpart p hp).2 hy2)
    rw [hocc] at hocc2
    have e1 : ((P.K P.c1 ∩ S'').card : ℝ) / P.h2 ≤ ((P.K P.c1 ∩ S).card : ℝ) / P.h2 - 1 := by
      rw [le_sub_iff_add_le, div_add_one (by linarith), div_le_div_iff_of_pos_right (by linarith)]
      linarith
    have e2 : ((P.K P.c2 ∩ S'').card : ℝ) / P.h1 ≤ ((P.K P.c2 ∩ S).card : ℝ) / P.h1 :=
      div_le_div_of_nonneg_right m2 (by linarith)
    linarith

/-- The hypotheses on the parameters of a phase. -/
structure Good : Prop where
  hT : P.T ⊆ linesIn P.S0
  hord : ∀ ℓ ∈ P.T, ∃ x y z, ℓ = {x, y, z} ∧ x + y + z = 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x ∈ P.K P.c1 ∧ y ∈ P.K P.c2 ∧ z ∈ P.K P.c3
  hc12 : P.c1 ≤ P.c2
  hc23 : P.c2 ≤ P.c3
  hE : 0 < P.E
  hTpos : 0 < P.TT

lemma Good.g_pos {P : Phase G} (hG : P.Good) : 0 < P.g := by
  have := hG.hE; have := hG.hTpos; unfold g; positivity

lemma IsLine.sum_zero' {ℓ : Finset G} (h : IsLine ℓ) : ℓ.sum id = 0 := by
  obtain ⟨x, y, z, h1, h2, h3, rfl, hs⟩ := h
  rw [sum_insert (by simp [h1, h2]), sum_insert (by simp [h3]), sum_singleton]
  simpa [add_assoc] using hs

/-- The line through a mark `e = ℓ ∖ {z}`. -/
def lineOf (e : Finset G) : Finset G := insert (-(e.sum id)) e

lemma lineOf_eq {ℓ : Finset G} (hl : IsLine ℓ) {z : G} (hz : z ∈ ℓ) : lineOf (ℓ.erase z) = ℓ := by
  have hs := IsLine.sum_zero' hl
  rw [← add_sum_erase _ _ hz] at hs
  have : -((ℓ.erase z).sum id) = z := by
    simp only [id] at hs ⊢; rw [neg_eq_iff_add_eq_zero, add_comm]; exact hs
  unfold lineOf; rw [this, insert_erase hz]

/-- A live mark at `y` gives a relevant clause containing a literal on `y`. -/
lemma liveAt_le_occ {ρ : G → Option Bool} {Mk : Finset (Finset G)} (hinv : P.Inv Φ ρ Mk) (y : G) :
    (liveAt ρ Mk y).card ≤ P.occ Φ ρ (y, true) + P.occ Φ ρ (y, false) := by
  classical
  let f := fun e : Finset G => resid Φ ρ (lineOf e)
  have key : ∀ e ∈ liveAt ρ Mk y, (f e).image Prod.fst = e ∧ P.Rel Φ ρ (f e) ∧
      (y, Φ (lineOf e) y) ∈ f e := by
    intro e he
    simp only [liveAt, live, mem_filter] at he
    obtain ⟨⟨heM, heS⟩, hye⟩ := he
    obtain ⟨ℓ, z, hl, hz, rfl, hρz, u, v, huv, hne, hu, hv⟩ := hinv.1 _ heM
    have hL := lineOf_eq hl hz
    have hzS : z ∉ freeSet ρ := by rw [mem_freeSet, hρz]; simp
    have hvars : (f (ℓ.erase z)).image Prod.fst = ℓ.erase z := by
      simp only [f, hL, vars_resid]
      ext w; simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨hw, hwS⟩; exact ⟨fun e => hzS (e ▸ hwS), hw⟩
      · rintro ⟨hw, hwℓ⟩; exact ⟨hwℓ, heS (mem_erase.2 ⟨hw, hwℓ⟩)⟩
    have hun : Unsat Φ ρ ℓ := by
      intro w hw
      by_cases hwz : w = z
      · subst hwz; rw [hρz]; cases Φ ℓ w <;> simp
      · rw [mem_freeSet.1 (heS (mem_erase.2 ⟨hwz, hw⟩))]; simp
    refine ⟨hvars, ⟨mem_restr_cnf.2 ⟨ℓ, hl, hun, by simp [f, hL]⟩, u, v, hvars.trans huv, hne, hu, hv⟩, ?_⟩
    simp only [f, hL]
    rw [mem_resid]
    exact ⟨mem_of_mem_erase hye, mem_freeSet.1 (heS hye), rfl⟩
  have hinj : Set.InjOn f (liveAt ρ Mk y) := by
    intro e he e' he' h
    rw [← (key e he).1, ← (key e' he').1]; rw [show f e = f e' from h]
  have hmaps : ∀ e ∈ liveAt ρ Mk y, f e ∈
      ((restr (cnf Φ) ρ).filter (fun R => P.Rel Φ ρ R ∧ (y, true) ∈ R)) ∪
      ((restr (cnf Φ) ρ).filter (fun R => P.Rel Φ ρ R ∧ (y, false) ∈ R)) := by
    intro e he
    obtain ⟨-, hrel, hmem⟩ := key e he
    cases hb : Φ (lineOf e) y
    · rw [hb] at hmem; exact mem_union_right _ (mem_filter.2 ⟨hrel.1, hrel, hmem⟩)
    · rw [hb] at hmem; exact mem_union_left _ (mem_filter.2 ⟨hrel.1, hrel, hmem⟩)
  have := card_le_card_of_injOn f hmaps hinj
  refine this.trans ((card_union_le _ _).trans ?_)
  simp only [occ]; exact le_rfl

lemma erase_three {a b c : G} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset G).erase a = {b, c} ∧ ({a, b, c} : Finset G).erase b = {a, c} ∧
      ({a, b, c} : Finset G).erase c = {a, b} := by
  have hba := Ne.symm hab; have hca := Ne.symm hac; have hcb := Ne.symm hbc
  refine ⟨?_, ?_, ?_⟩ <;> ext w <;> simp only [mem_erase, mem_insert, mem_singleton] <;>
    constructor <;> intro h
  all_goals first
    | (rcases h with ⟨hw, rfl | rfl | rfl⟩ <;> simp_all)
    | (rcases h with rfl | rfl <;> simp_all)

/-- The lines of `𝒯(S)`, `S` the free set of `ρ`. -/
noncomputable def TS (ρ : G → Option Bool) : Finset (Finset G) := P.T ∩ linesIn (freeSet ρ)

/-- The lines of `𝒯(S)` whose clause contains the literal `(x, β)`. -/
noncomputable def TSx (ρ : G → Option Bool) (x : G) (β : Bool) : Finset (Finset G) :=
  (P.TS ρ).filter (fun ℓ => x ∈ ℓ ∧ Φ ℓ x = β)

/-- The new marks created by the costly child of rule (c) at the literal `(x, β)`. -/
noncomputable def NM (ρ : G → Option Bool) (x : G) (β : Bool) : Finset (Finset G) :=
  (P.TSx Φ ρ x β).image (fun ℓ => ℓ.erase x)

lemma mem_TSx {ρ : G → Option Bool} {x : G} {β : Bool} {ℓ : Finset G} :
    ℓ ∈ P.TSx Φ ρ x β ↔ ℓ ∈ P.T ∧ ℓ ⊆ freeSet ρ ∧ IsLine ℓ ∧ x ∈ ℓ ∧ Φ ℓ x = β := by
  simp [TSx, TS, mem_linesIn, and_assoc]

lemma card_NM (ρ : G → Option Bool) (x : G) (β : Bool) :
    (P.NM Φ ρ x β).card = (P.TSx Φ ρ x β).card := by
  apply card_image_of_injOn
  intro ℓ hℓ ℓ' hℓ' h
  have a := (P.mem_TSx Φ).1 hℓ; have b := (P.mem_TSx Φ).1 hℓ'
  rw [← lineOf_eq a.2.2.1 a.2.2.2.1, ← lineOf_eq b.2.2.1 b.2.2.2.1]
  exact congrArg lineOf h

/-- Rule (c), existence of the literal: if `|𝒯(S)| > T/2`, some literal on a free point of `K₃`
occurs in at least `g` clauses `C_ℓ`, `ℓ ∈ 𝒯(S)`. -/
lemma ruleC_exists (hG : P.Good) {ρ : G → Option Bool}
    (hT2 : P.TT / 2 < ((P.TS ρ).card : ℝ)) :
    ∃ x ∈ P.K P.c3, ρ x = none ∧ ∃ β, P.g ≤ (P.NM Φ ρ x β).card := by
  classical
  by_contra hcon
  push Not at hcon
  set X := (P.K P.c3 ∩ freeSet ρ) ×ˢ (univ : Finset Bool)
  have hcov : P.TS ρ ⊆ X.biUnion (fun q => P.TSx Φ ρ q.1 q.2) := by
    intro ℓ hℓ
    have hℓ' := hℓ
    simp only [TS, mem_inter, mem_linesIn] at hℓ'
    obtain ⟨a, b, c, rfl, -, -, -, -, -, -, hc⟩ := hG.hord _ hℓ'.1
    have hcS : c ∈ freeSet ρ := hℓ'.2.1 (by simp)
    refine mem_biUnion.2 ⟨(c, Φ {a, b, c} c), mem_product.2 ⟨mem_inter.2 ⟨hc, hcS⟩, mem_univ _⟩, ?_⟩
    exact (P.mem_TSx Φ).2 ⟨hℓ'.1, hℓ'.2.1, hℓ'.2.2, by simp, rfl⟩
  have h1 : ((P.TS ρ).card : ℝ) ≤ ∑ q ∈ X, ((P.TSx Φ ρ q.1 q.2).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  have hX : (X.card : ℝ) ≤ 2 * P.s P.c3 := by
    have : X.card = 2 * (P.K P.c3 ∩ freeSet ρ).card := by
      simp [X, card_product, mul_comm]
    rw [this]; push_cast
    have := P.card_K_le P.c3
    have := card_le_card (inter_subset_left (s₁ := P.K P.c3) (s₂ := freeSet ρ))
    have : ((P.K P.c3 ∩ freeSet ρ).card : ℝ) ≤ (P.K P.c3).card := by exact_mod_cast this
    linarith
  have h2 : ∑ q ∈ X, ((P.TSx Φ ρ q.1 q.2).card : ℝ) ≤ ∑ q ∈ X, P.g := by
    refine sum_le_sum (fun q hq => ?_)
    obtain ⟨hq1, -⟩ := mem_product.1 hq
    have := hcon q.1 (mem_inter.1 hq1).1 (mem_freeSet.1 (mem_inter.1 hq1).2) q.2
    rw [card_NM] at this; exact this.le
  rw [sum_const, nsmul_eq_mul] at h2
  have hg := hG.g_pos
  have hE := hG.hE
  have : (X.card : ℝ) * P.g ≤ P.TT / 2 := by
    calc (X.card : ℝ) * P.g ≤ 2 * P.s P.c3 * P.g := by gcongr
      _ = P.TT / 2 := by
        unfold s g; field_simp; ring
  linarith

/-- Rule (c), costly child: the `≥ g` clauses of `𝒯(S)` containing `λ` become relevant clauses of
width `2`, which are marked; the potential drops by at least `1`. -/
lemma ruleC_costly {ρ ρ'' : G → Option Bool} {Mk : Finset (Finset G)} {x : G} {β : Bool}
    (hG : P.Good) (hx : x ∈ P.K P.c3) (hxf : ρ x = none) (hext : Ext (upd ρ x (!β)) ρ'')
    (hinv : P.Inv Φ ρ Mk)
    (hnb : ∀ y ∈ freeSet ρ, ∀ b, (y ∈ P.K P.c1 → (P.occ Φ ρ (y, b) : ℝ) < P.h1) ∧
      (y ∈ P.K P.c2 → (P.occ Φ ρ (y, b) : ℝ) < P.h2))
    (hcnt : P.g ≤ (P.NM Φ ρ x β).card) :
    P.Inv Φ ρ'' (Mk ∪ P.NM Φ ρ x β) ∧ P.Psi ρ'' (Mk ∪ P.NM Φ ρ x β) ≤ P.Psi ρ Mk - 1 := by
  classical
  have hg := hG.g_pos
  set ρ1 := upd ρ x (!β) with hρ1
  set N := P.NM Φ ρ x β with hN_def
  have he1 : Ext ρ ρ1 := ext_upd hxf _
  have hS1 : freeSet ρ1 = (freeSet ρ).erase x := by
    ext y; simp only [mem_freeSet, mem_erase, ρ1, upd]
    by_cases h : y = x
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hN : ∀ e ∈ N, ∃ ℓ, ℓ ∈ P.T ∧ ℓ ⊆ freeSet ρ ∧ IsLine ℓ ∧ x ∈ ℓ ∧ Φ ℓ x = β ∧
      e = ℓ.erase x := by
    intro e he
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 he
    obtain ⟨a, b, c, d, f⟩ := (P.mem_TSx Φ).1 hℓ
    exact ⟨ℓ, a, b, c, d, f, rfl⟩
  have hNlive : ∀ e ∈ N, e ⊆ freeSet ρ1 := by
    intro e he; obtain ⟨ℓ, -, hS, -, -, -, rfl⟩ := hN e he
    rw [hS1]; exact erase_subset_erase _ hS
  have hdisj : Disjoint Mk N := by
    rw [disjoint_left]; intro e hM hNe
    obtain ⟨ℓ, -, hS, hl, hxl, -, rfl⟩ := hN e hNe
    obtain ⟨ℓ', z, hl', hz, he', hρz, -⟩ := hinv.1 _ hM
    have : ℓ = ℓ' := by rw [← lineOf_eq hl hxl, he', lineOf_eq hl' hz]
    subst this
    have := mem_freeSet.1 (hS hz); rw [this] at hρz; simp at hρz
  -- the invariant after the costly assignment, before unit propagation
  have hinv1 : P.Inv Φ ρ1 (Mk ∪ N) := by
    refine ⟨fun e he => ?_, fun y hy => ?_⟩
    · rcases mem_union.1 he with he | he
      · obtain ⟨ℓ, z, hl, hz, he', hρ, rest⟩ := hinv.1 e he
        exact ⟨ℓ, z, hl, hz, he', he1 _ _ hρ, rest⟩
      · obtain ⟨ℓ, hT, -, hl, hxl, hβ, rfl⟩ := hN e he
        refine ⟨ℓ, x, hl, hxl, rfl, by simp [ρ1, upd, hβ], ?_⟩
        obtain ⟨a, b, c, rfl, -, hab, hac, hbc, ha, hb, hc⟩ := hG.hord ℓ hT
        obtain ⟨e1, e2, e3⟩ := erase_three hab hac hbc
        have h12 := hG.hc12; have h23 := hG.hc23
        simp only [mem_insert, mem_singleton] at hxl
        rcases hxl with rfl | rfl | rfl
        · have h13 : P.c1 = P.c3 := (P.mem_K.1 ha).2.2.symm.trans (P.mem_K.1 hx).2.2
          have h12' : P.c1 = P.c2 := by omega
          refine ⟨b, c, e1, hbc, by rw [h12']; exact hb, by rw [← h12', h13]; exact hc⟩
        · have h23' : P.c2 = P.c3 := (P.mem_K.1 hb).2.2.symm.trans (P.mem_K.1 hx).2.2
          exact ⟨a, c, e2, hac, ha, by rw [h23']; exact hc⟩
        · exact ⟨a, b, e3, hab, ha, hb⟩
    · have hyS : y ∈ freeSet ρ := freeSet_mono he1 hy
      have hyx : y ≠ x := by rw [hS1] at hy; exact ne_of_mem_erase hy
      have hsub : liveAt ρ1 (Mk ∪ N) y ⊆ liveAt ρ Mk y ∪ N.filter (y ∈ ·) := by
        intro e he
        simp only [liveAt, live, mem_filter, mem_union] at he ⊢
        obtain ⟨⟨hM | hM, hsub⟩, hye⟩ := he
        · exact Or.inl ⟨⟨hM, hsub.trans (freeSet_mono he1)⟩, hye⟩
        · exact Or.inr ⟨hM, hye⟩
      have hone : (N.filter (y ∈ ·)).card ≤ 1 := by
        rw [card_le_one]
        intro e he e' he'
        rw [mem_filter] at he he'
        obtain ⟨ℓ, -, -, hl, hxl, -, rfl⟩ := hN e he.1
        obtain ⟨ℓ', -, -, hl', hxl', -, rfl⟩ := hN e' he'.1
        rw [hl.eq_of_two hl' hxl (mem_of_mem_erase he.2) hxl' (mem_of_mem_erase he'.2) hyx.symm]
      have hocc := P.liveAt_le_occ Φ hinv y
      have hc := card_le_card hsub
      have hcu := card_union_le (liveAt ρ Mk y) (N.filter (y ∈ ·))
      have key : ((liveAt ρ1 (Mk ∪ N) y).card : ℝ) ≤
          (P.occ Φ ρ (y, true) : ℝ) + P.occ Φ ρ (y, false) + 1 := by
        exact_mod_cast (hc.trans hcu).trans (by omega)
      constructor
      · intro hy1
        have := (hnb y hyS true).1 hy1; have := (hnb y hyS false).1 hy1; linarith
      · intro hy2
        have := (hnb y hyS true).2 hy2; have := (hnb y hyS false).2 hy2; linarith
  -- the live marks
  have hlive : (live ρ1 (Mk ∪ N)).card = (live ρ1 Mk).card + N.card := by
    have : live ρ1 (Mk ∪ N) = live ρ1 Mk ∪ N := by
      unfold live; rw [filter_union, filter_true_of_mem hNlive]
    rw [this]
    have hd : Disjoint (live ρ1 Mk) N := disjoint_of_subset_left (filter_subset _ _) hdisj
    exact card_union_of_disjoint hd
  have hpsi : P.Psi ρ1 (Mk ∪ N) = P.Psi ρ1 Mk - N.card / P.g := by
    unfold Psi Phic; rw [hlive]; push_cast; ring
  obtain ⟨-, -, hm1⟩ := P.mono Φ he1 hinv hg
  obtain ⟨hinv'', -, hm2⟩ := P.mono Φ hext hinv1 hg
  refine ⟨hinv'', ?_⟩
  have : 1 ≤ (N.card : ℝ) / P.g := by rw [le_div_iff₀ hg]; linarith
  linarith

/-- `lem:phase`, as a statement on resolution width (with `lem:width`): inside a phase, from a closed
assignment `ρ` with ghost marks `Mk` satisfying the invariant, `F|_ρ` has a refutation of width `W`
as soon as `W ≥ A + Ψ(ρ, Mk)`, where every exit (`|𝒯(S)| ≤ T/2`) is refutable in width `≥ A`.
Rule (b) and rule (c) are the two branchings; each costly child lowers `Ψ` by `1`
(`ruleB_costly`, `ruleC_costly`), the ordinary children do not raise it (`mono`). -/
theorem phase_claim (hG : P.Good) {A : ℝ} (hA : 3 ≤ A)
    (hexit : ∀ ρ : G → Option Bool, Closed (cnf Φ) ρ → freeSet ρ ⊆ P.S0 →
      ((P.TS ρ).card : ℝ) ≤ P.TT / 2 → ∀ W : ℕ, ⌊A⌋₊ ≤ W → Der (restr (cnf Φ) ρ) W ∅) :
    ∀ (ρ : G → Option Bool) (Mk : Finset (Finset G)), Closed (cnf Φ) ρ → freeSet ρ ⊆ P.S0 →
      P.Inv Φ ρ Mk → ∀ W : ℕ, ⌊A + P.Psi ρ Mk⌋₊ ≤ W → Der (restr (cnf Φ) ρ) W ∅ := by
  classical
  have hg := hG.g_pos
  have hF3 := cnf_card_le Φ
  intro ρ
  induction' hn : nfree ρ using Nat.strong_induction_on with n ih generalizing ρ
  intro Mk hcl hS0 hinv W hW
  have hPsi := P.one_le_Psi Φ hinv hg
  by_cases hex : ((P.TS ρ).card : ℝ) ≤ P.TT / 2
  · exact hexit ρ hcl hS0 hex W ((Nat.floor_le_floor (by linarith)).trans hW)
  push Not at hex
  have hW4' : 4 ≤ W := by
    have : ⌊(4:ℝ)⌋₊ ≤ ⌊A + P.Psi ρ Mk⌋₊ := Nat.floor_le_floor (by linarith)
    simp at this; omega
  have hW3 : 3 ≤ W := by omega
  have hcost : ∀ x : ℝ, x ≤ P.Psi ρ Mk - 1 → ⌊A + x⌋₊ ≤ W - 1 := by
    intro x hx
    have : ⌊A + x⌋₊ ≤ ⌊(A + P.Psi ρ Mk) - 1⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.floor_sub_one] at this; omega
  have child : ∀ (ρ0 : G → Option Bool) (Mk' : Finset (Finset G)) (W' : ℕ), Ext ρ ρ0 →
      nfree ρ0 < n → 3 ≤ W' →
      (∀ ρ', Ext ρ0 ρ' → Closed (cnf Φ) ρ' → P.Inv Φ ρ' Mk' ∧ ⌊A + P.Psi ρ' Mk'⌋₊ ≤ W') →
      Der (restr (cnf Φ) ρ0) W' ∅ := by
    intro ρ0 Mk' W' h0 hlt hW' hgood
    rcases up_exists hF3 ρ0 with h | ⟨ρ', hext, hcl', htr⟩
    · exact h.mono hW'
    · obtain ⟨hi, hb⟩ := hgood ρ' hext hcl'
      exact htr W' hW' (ih _ (lt_of_le_of_lt (nfree_le_of_ext hext) hlt) ρ' rfl Mk' hcl'
        ((freeSet_mono (h0.trans hext)).trans hS0) hi W' hb)
  have ordinary : ∀ y, ρ y = none → ∀ b, Der (restr (cnf Φ) (upd ρ y b)) W ∅ := by
    intro y hy b
    refine child _ Mk W (ext_upd hy b) (hn ▸ nfree_upd_lt hy b) hW3 (fun ρ' hext hcl' => ?_)
    obtain ⟨hi, -, hm⟩ := P.mono Φ ((ext_upd hy b).trans hext) hinv hg
    exact ⟨hi, (Nat.floor_le_floor (by linarith)).trans hW⟩
  by_cases hB : ∃ y ∈ freeSet ρ, ∃ β, (y ∈ P.K P.c1 ∧ P.h1 ≤ P.occ Φ ρ (y, β)) ∨
      (y ∈ P.K P.c2 ∧ P.h2 ≤ P.occ Φ ρ (y, β))
  · -- rule (b)
    obtain ⟨y, hyS, β, hb⟩ := hB
    have hy := mem_freeSet.1 hyS
    refine Der.branch hy hW3 hF3 ?_ (ordinary y hy β)
    refine child _ Mk (W - 1) (ext_upd hy _) (hn ▸ nfree_upd_lt hy _) (by omega)
      (fun ρ' hext hcl' => ?_)
    obtain ⟨hi, hm⟩ := P.ruleB_costly Φ hy hext hcl' hinv hg hb
    exact ⟨hi, hcost _ hm⟩
  · -- rule (c)
    have hnb : ∀ y ∈ freeSet ρ, ∀ b, (y ∈ P.K P.c1 → (P.occ Φ ρ (y, b) : ℝ) < P.h1) ∧
        (y ∈ P.K P.c2 → (P.occ Φ ρ (y, b) : ℝ) < P.h2) := by
      intro y hy b
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra h' <;> push Not at h' <;>
        exact hB ⟨y, hy, b, by tauto⟩
    obtain ⟨x, hx, hxf, β, hcnt⟩ := P.ruleC_exists Φ hG hex
    refine Der.branch hxf hW3 hF3 ?_ (ordinary x hxf β)
    refine child _ (Mk ∪ P.NM Φ ρ x β) (W - 1) (ext_upd hxf _) (hn ▸ nfree_upd_lt hxf _)
      (by omega) (fun ρ' hext hcl' => ?_)
    obtain ⟨hi, hm⟩ := P.ruleC_costly Φ hG hx hxf hext hinv hnb hcnt
    exact ⟨hi, hcost _ hm⟩

/-- `Ψ` at the start of the phase (no marks, `S = S₀`) is at most `1 + 504 τ² T/√Π`: the proof of
`lem:phase` up to the display with `72τ^{3/2}T/√Π` and `432τ²T/√Π` (no counting hypothesis). -/
lemma Psi_init_le (hG : P.Good) {ρ : G → Option Bool} (hS : freeSet ρ = P.S0) {τ : ℝ}
    (hτ : 1 ≤ τ) (hET : P.E ≤ τ * P.TT) :
    P.Psi ρ ∅ ≤ 1 + 504 * τ ^ 2 *
      (P.TT / Real.sqrt ((2:ℝ) ^ P.c1 * (2:ℝ) ^ P.c2 * (2:ℝ) ^ P.c3)) := by
  have hk : ∀ c, ((P.K c ∩ freeSet ρ).card : ℝ) ≤ 3 * P.E / (2:ℝ) ^ c := by
    intro c; rw [hS, inter_eq_left.2 (P.K_sub c)]; exact P.card_K_le c
  have hlive : (live ρ (∅ : Finset (Finset G))).card = 0 := by simp [live]
  have h12 : (2:ℝ) ^ P.c1 ≤ 2 ^ P.c2 := pow_le_pow_right₀ (by norm_num) hG.hc12
  have h23 : (2:ℝ) ^ P.c2 ≤ 2 ^ P.c3 := pow_le_pow_right₀ (by norm_num) hG.hc23
  have := psi_alg (E := P.E) (T := P.TT) hG.hE hG.hTpos (one_le_pow₀ (by norm_num)) h12 h23 hτ hET
    (hk P.c1) (hk P.c2) (by positivity) (by positivity)
  unfold Psi Phic h1 h2 g s
  rw [hlive]; push_cast
  convert this using 4 <;> ring_nf

/-- The second statement of `lem:phase`: an exit has at most `E - T/2` lines in its free set. -/
lemma exit_lines (hG : P.Good) {ρ : G → Option Bool} (hS : freeSet ρ ⊆ P.S0)
    (hex : ((P.TS ρ).card : ℝ) ≤ P.TT / 2) :
    ((linesIn (freeSet ρ)).card : ℝ) ≤ P.E - P.TT / 2 := by
  classical
  have hsub : linesIn (freeSet ρ) ∪ (P.T \ P.TS ρ) ⊆ linesIn P.S0 :=
    union_subset (linesIn_mono hS) (sdiff_subset.trans hG.hT)
  have hdisj : Disjoint (linesIn (freeSet ρ)) (P.T \ P.TS ρ) := by
    rw [disjoint_left]; intro ℓ h1 h2
    rw [mem_sdiff] at h2; exact h2.2 (mem_inter.2 ⟨h2.1, h1⟩)
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at h1
  have h2 : (P.T \ P.TS ρ).card + (P.TS ρ).card = P.T.card :=
    card_sdiff_add_card_eq_card inter_subset_left
  unfold E TT
  have h1' : ((linesIn (freeSet ρ)).card : ℝ) + (P.T \ P.TS ρ).card ≤ (linesIn P.S0).card := by
    exact_mod_cast h1
  have h2' : ((P.T \ P.TS ρ).card : ℝ) + (P.TS ρ).card = P.T.card := by exact_mod_cast h2
  unfold TT at hex
  linarith

end Phase

end CompleteInstances

#print axioms CompleteInstances.Phase.phase_claim
#print axioms CompleteInstances.Phase.Psi_init_le
#print axioms CompleteInstances.Phase.exit_lines
