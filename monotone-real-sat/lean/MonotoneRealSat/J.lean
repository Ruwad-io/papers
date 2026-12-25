import Mathlib

/-!
# Article J — formalisation Lean 4 + Mathlib (preuves complètes) : `lem:accumulation`, `prop:upper`(a)

* `lem:accumulation` — `accumulation`. Points `Fin B → Fin D → Bool`, ordre produit,
  `⊥ = 0`, `⊤ = 1`. L'hypothèse « pas de seuil » est écrite `∃ a ∈ H₁, ∃ b ∈ H₀, P_i(a) ≤ P_i(b)`
  (équivalent à `min_{H₁} P_i ≤ max_{H₀} P_i`, ensembles finis). Les hypothèses « `H₀, H₁`
  disjoints », « `H₁ ≠ ∅` » et « `P` croissante » ne servent pas : l'énoncé Lean est plus général.
* `prop:upper`(a) — `upper_a`, pour toute fonction booléenne croissante `f` avec `f(0)=0`,
  `f(1)=1` (l'article l'applique à `f = SAT_n`, dont la monotonie n'est pas formalisée ici) :
  `P = |x|`, `Q = P - [f]` croissantes, `P - Q = [f]`, `Q(1) - Q(0) = M - 1`.
* `lem:dc`, identité du max — `max_sub_identity` ; le lemme complet est dans `J_dc.lean`.
-/

namespace MonotoneRealSat

/-! ### `lem:accumulation` -/

section accumulation

variable {D B : ℕ}

/-- `lem:accumulation`. Points are `x : Fin B → Fin D → Bool` (B blocks of D bits), ordered
coordinatewise; `⊥` is the all-zero input and `⊤` the all-one input. -/
theorem accumulation (H₁ H₀ : Set (Fin D → Bool)) (h0 : (⊥ : Fin D → Bool) ∈ H₀)
    (P Q : (Fin B → Fin D → Bool) → ℝ) (hQ : Monotone Q) (α β : ℝ)
    (hU : ∀ x i, x i ∈ H₁ → (∀ j, j ≠ i → x j ∈ H₀) → α ≤ P x - Q x)
    (hV : ∀ x, (∀ j, x j ∈ H₀) → P x - Q x ≤ β)
    (hstep : ∀ (i : Fin B) (y : Fin B → Fin D → Bool), (∀ j, j < i → y j ∈ H₀) →
      (∀ j, i ≤ j → y j = ⊥) →
      ∃ a ∈ H₁, ∃ b ∈ H₀, P (Function.update y i a) ≤ P (Function.update y i b)) :
    Q ⊤ - Q ⊥ ≥ B * (α - β) := by
  have key : ∀ k ≤ B, ∃ y : Fin B → Fin D → Bool, (∀ j : Fin B, j.val < k → y j ∈ H₀) ∧
      (∀ j : Fin B, k ≤ j.val → y j = ⊥) ∧ Q ⊥ + k * (α - β) ≤ Q y := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨⊥, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, hy0, hybot, hyQ⟩ := ih (by omega)
      let i : Fin B := ⟨k, by omega⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hstep i y (fun j hj => hy0 j hj)
        (fun j hj => hybot j hj)
      set u := Function.update y i a
      set v := Function.update y i b
      have hu : α ≤ P u - Q u := by
        apply hU u i (by simp [u, ha])
        intro j hj
        simp only [u, Function.update_of_ne hj]
        rcases lt_or_ge j.val k with h | h
        · exact hy0 j h
        · rw [hybot j h]; exact h0
      have hv : P v - Q v ≤ β := by
        apply hV v
        intro j
        by_cases hj : j = i
        · subst hj; simp [v, hb]
        · simp only [v, Function.update_of_ne hj]
          rcases lt_or_ge j.val k with h | h
          · exact hy0 j h
          · rw [hybot j h]; exact h0
      have hyu : y ≤ u := by
        intro j
        by_cases hj : j = i
        · subst hj; simp only [u, Function.update_self]; rw [hybot i le_rfl]; exact bot_le
        · simp [u, Function.update_of_ne hj]
      have := hQ hyu
      refine ⟨v, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp [v, hb]
        · simp only [v, Function.update_of_ne hji]
          apply hy0
          have : j.val ≠ k := fun h => hji (Fin.ext h)
          omega
      · intro j hj
        have hji : j ≠ i := fun h => by subst h; simp [i] at hj
        simp only [v, Function.update_of_ne hji]
        exact hybot j (by omega)
      · push_cast
        linarith
  obtain ⟨y, -, -, hy⟩ := key B le_rfl
  have := hQ (le_top : y ≤ ⊤)
  linarith

end accumulation

/-! ### `prop:upper`(a) -/

/-- `prop:upper`(a), for any monotone Boolean function `f` with `f 0 = 0`, `f 1 = 1`
(the article applies it to `f = SAT_n`): `P = |x|` (number of ones), `Q = P - [f]`. -/
theorem upper_a {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) (hf : Monotone f)
    (h0 : f ⊥ = false) (h1 : f ⊤ = true) :
    let P : (ι → Bool) → ℝ := fun x => ((Finset.univ.filter (fun i => x i = true)).card : ℝ)
    let Q : (ι → Bool) → ℝ := fun x => P x - (if f x then 1 else 0)
    Monotone P ∧ Monotone Q ∧ (∀ x, P x - Q x = if f x then 1 else 0) ∧
      Q ⊤ - Q ⊥ = Fintype.card ι - 1 := by
  intro P Q
  have hsub : ∀ x y : ι → Bool, x ≤ y →
      Finset.univ.filter (fun i => x i = true) ⊆ Finset.univ.filter (fun i => y i = true) := by
    intro x y hxy i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hx
    have := hxy i; rw [hx] at this; exact top_le_iff.mp this
  have hP : Monotone P := by
    intro x y hxy
    simp only [P]
    exact_mod_cast Finset.card_le_card (hsub x y hxy)
  refine ⟨hP, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [Q]
    have hfxy := hf hxy
    cases hfx : f x <;> cases hfy : f y
    · simp; exact hP hxy
    · -- `f x = false`, `f y = true`: then `x ≠ y`, so `P y ≥ P x + 1`.
      have hne : x ≠ y := by rintro rfl; rw [hfx] at hfy; exact absurd hfy (by simp)
      have hss : Finset.univ.filter (fun i => x i = true) ⊂
          Finset.univ.filter (fun i => y i = true) := by
        refine (Finset.ssubset_iff_subset_ne).mpr ⟨hsub x y hxy, ?_⟩
        intro heq
        apply hne
        funext i
        have := Finset.ext_iff.mp heq i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases hx : x i <;> cases hy : y i <;> simp_all
      have := Finset.card_lt_card hss
      simp only [P, ite_false, ite_true, Bool.false_eq_true]
      have : ((Finset.univ.filter (fun i => x i = true)).card : ℝ) + 1 ≤
          (Finset.univ.filter (fun i => y i = true)).card := by exact_mod_cast this
      linarith
    · rw [hfx, hfy] at hfxy; exact absurd hfxy (by decide)
    · simp; exact hP hxy
  · intro x; simp only [Q]; ring
  · simp only [Q, P, h0, h1]
    simp

/-! ### `lem:dc` -/

/-- The identity behind `lem:dc`. -/
theorem max_sub_identity (g₁ h₁ g₂ h₂ : ℝ) :
    max (g₁ - h₁) (g₂ - h₂) = max (g₁ + h₂) (g₂ + h₁) - (h₁ + h₂) := by
  rw [← max_sub_sub_right]; congr 1 <;> ring

end MonotoneRealSat

#print axioms MonotoneRealSat.accumulation
#print axioms MonotoneRealSat.upper_a
#print axioms MonotoneRealSat.max_sub_identity
