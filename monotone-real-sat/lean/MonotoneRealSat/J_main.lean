import MonotoneRealSat.J_template

/-!
# Article J — `thm:main` (circuits réels monotones pour Unique-3-SAT par suppressions)

* `projC` : la projection monotone d'un circuit sur les clauses vers un circuit sur les points
  `K × K` d'un gabarit (`gval_projC`).
* `main_core` : pour tout gabarit dont le nombre de modèles est `#{P : Γ(P) ⊆ X}`, tout circuit
  randomisé de taille `≤ L` séparant `#=1` de `#=0` avec succès `2/3` vérifie
  `1/3 - 2^{-q/2} ≤ 2L·16^{-s}` (via `lem:graphbound`, sous `CKRHalf`).
* `thm_main` : l'énoncé de `thm:main` avec constantes explicites (fonction de la constante `B` de
  `lem:sunflower`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace MonotoneRealSat

open Finset

noncomputable section

/-! ### Monotone projection of circuits -/

section projection

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open Classical in
/-- A source of the projected circuit: fixed clauses become `0`, the optional clause of `p` becomes
the input `p`, the other clauses become `1`. -/
def projW (F : Finset (Clause3 n)) (O : E → Clause3 n) : Wire (Clause3 n) → Wire E
  | .input C => if C ∈ F then .const 0 else if h : ∃ p, O p = C then .input h.choose else .const 1
  | .const c => .const c
  | .gate i => .gate i

/-- The projected gate. -/
def projG (F : Finset (Clause3 n)) (O : E → Clause3 n) (g : MGate (Clause3 n)) : MGate E :=
  ⟨g.k, fun i => projW F O (g.args i), g.φ, g.mono⟩

/-- The projected circuit (same size, same fan-in). -/
def projC (F : Finset (Clause3 n)) (O : E → Clause3 n) (C : List (MGate (Clause3 n))) :
    List (MGate E) := C.map (projG F O)

lemma projC_length (F : Finset (Clause3 n)) (O : E → Clause3 n) (C : List (MGate (Clause3 n))) :
    (projC F O C).length = C.length := by simp [projC]

lemma projC_circuit (F : Finset (Clause3 n)) (O : E → Clause3 n) (r : ℕ)
    (C : List (MGate (Clause3 n))) (hC : IsCircuit r C) : IsCircuit r (projC F O C) := by
  intro j hj'
  have hj : j < C.length := by rw [projC_length] at hj'; exact hj'
  have := hC j hj
  have e : (projC F O C)[j] = projG F O C[j] := by simp [projC]
  rw [e]
  refine ⟨this.1, fun i i' hi => ?_⟩
  apply this.2 i i'
  simp only [projG] at hi
  cases h : C[j].args i with
  | input u => rw [h] at hi; simp only [projW] at hi; split_ifs at hi
  | const c => rw [h] at hi; simp [projW] at hi
  | gate i'' => rw [h] at hi; simp only [projW, Wire.gate.injEq] at hi; rw [hi]

lemma wval_projW (F : Finset (Clause3 n)) (O : E → Clause3 n) (hO : Function.Injective O)
    (X : Finset E) (C : Clause3 n) :
    (if C ∈ proj F O X then (1 : ℝ) else 0) =
      (match projW F O (.input C) with
        | .input u => if u ∈ X then 1 else 0
        | .const c => c
        | .gate _ => 0) := by
  classical
  simp only [projW, proj, mem_filter, mem_univ, true_and]
  by_cases hF : C ∈ F
  · simp [hF]
  · rw [if_neg hF]
    by_cases hp : ∃ p, O p = C
    · rw [dif_pos hp]
      have hc := hp.choose_spec
      simp only
      congr 1
      apply propext
      constructor
      · rintro ⟨-, h⟩; exact h _ hc
      · intro h; refine ⟨hF, fun p hp' => ?_⟩
        have : p = hp.choose := hO (hp'.trans hc.symm)
        rw [this]; exact h
    · rw [dif_neg hp]
      simp only
      rw [if_pos]
      exact ⟨hF, fun p hp' => absurd ⟨p, hp'⟩ hp⟩

/-- The projected circuit computes the original one on the projected pattern. -/
theorem gval_projC (F : Finset (Clause3 n)) (O : E → Clause3 n) (hO : Function.Injective O)
    (C : List (MGate (Clause3 n))) (X : Finset E) :
    ∀ j, gval (projC F O C) X j = gval C (proj F O X) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [gval, gval]
    by_cases hj : j < C.length
    · rw [dif_pos (by rw [projC_length]; exact hj), dif_pos hj]
      have e : (projC F O C)[j]'(by rw [projC_length]; exact hj) = projG F O C[j] := by
        simp [projC]
      rw [e]
      show C[j].φ _ = C[j].φ _
      refine congrArg _ (funext fun i => ?_)
      simp only [projG]
      cases h : C[j].args i with
      | input u =>
        have key := wval_projW F O hO X u
        simp only [projW] at key ⊢
        split_ifs at key ⊢ <;> simp only at key ⊢ <;> exact key.symm
      | const c => simp [projW]
      | gate i' =>
        simp only [projW]
        split_ifs with hi'
        · exact ih i' hi'
        · rfl
    · rw [dif_neg (by rw [projC_length]; exact hj), dif_neg hj]

end projection

/-! ### The probabilistic core -/

section core

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Polynomial in
/-- Interpolation: a graph contained in another one is the same graph (`h ≤ q`). -/
lemma graph_sub_graph {h : ℕ} (hh : h ≤ Fintype.card K) (c c' : Fin h → K)
    (hcc : graph c' ⊆ graph c) : c' = c := by
  have hev : ∀ a, peval c' a = peval c a := by
    intro a
    have : (a, peval c' a) ∈ graph c := hcc ((mem_graph c' _).2 rfl)
    exact ((mem_graph c _).1 this).symm
  set p : K[X] := poly (fun i => c' i - c i)
  have hp : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := id) Function.injective_id
    · intro a
      simp only [p, poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, id]
      have := hev a
      simp only [peval] at this
      rw [← sub_eq_zero, ← sum_sub_distrib] at this
      rw [← this]; apply sum_congr rfl; intro i _; ring
    · have hpos : 0 < Fintype.card K := Fintype.card_pos
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · subst h0; simp [p, poly]; exact hpos
      · have : p.natDegree ≤ h - 1 := by
          apply natDegree_sum_le_of_forall_le
          intro i _
          exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)
        omega
  funext i
  have := congrArg (fun q : K[X] => q.coeff i) hp
  simp only [coeff_zero] at this
  rw [coeff_poly, dif_pos i.2] at this
  exact sub_eq_zero.mp this

/-- Acceptance probability of a randomized circuit on the deletion pattern `D`. -/
def accP {n : ℕ} {ι : Type} (I : Finset ι) (w : ι → ℝ) (C : ι → List (MGate (Clause3 n)))
    (j : ι → ℕ) (τ : ι → ℝ) (D : Finset (Clause3 n)) : ℝ :=
  ∑ i ∈ I, w i * (if τ i ≤ gval (C i) D (j i) then 1 else 0)

lemma accP_nonneg {n : ℕ} {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ι → List (MGate (Clause3 n))) (j : ι → ℕ) (τ : ι → ℝ) (D : Finset (Clause3 n)) :
    0 ≤ accP I w C j τ D :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (by split_ifs <;> norm_num)

lemma accP_le_one {n : ℕ} {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i ∈ I, w i = 1) (C : ι → List (MGate (Clause3 n))) (j : ι → ℕ) (τ : ι → ℝ)
    (D : Finset (Clause3 n)) : accP I w C j τ D ≤ 1 := by
  rw [← hw1]; apply sum_le_sum; intro i _
  have := hw i; split_ifs <;> nlinarith

/-- **Core of `thm:main`.** For a template whose models for `X` are the polynomials `P ∈ 𝒫_h`
(`h = rs`) with `Γ(P) ⊆ X`, every randomized monotone real circuit of fan-in `≤ r` with at most
`L` gates separating `#=1` from `#=0` with success `2/3` has `16^s ≤ 8L`. Hypothesis: `CKRHalf`. -/
theorem main_core (B : ℝ) (hB : 1 ≤ B) (hCKR : CKRHalf (K × K) B) (d r s : ℕ)
    (hK : Fintype.card K = 2 ^ d) (hd : 1 ≤ d) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hsq : 160 * B * r * d * s ≤ (2 : ℝ) ^ d)
    {n : ℕ} (F : Finset (Clause3 n)) (O : K × K → Clause3 n) (hO : Function.Injective O)
    (hcount : ∀ X, numModels (toPat (proj F O X)) =
      (univ.filter (fun c : Fin (r * s) → K => graph c ⊆ X)).card)
    {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i ∈ I, w i = 1)
    (C : ι → List (MGate (Clause3 n))) (hC : ∀ i, IsCircuit r (C i)) (L : ℕ)
    (hL : ∀ i, (C i).length ≤ L) (j : ι → ℕ) (hj : ∀ i, j i < (C i).length) (τ : ι → ℝ)
    (hacc1 : ∀ D, numModels (toPat D) = 1 → 2 / 3 ≤ accP I w C j τ D)
    (hacc0 : ∀ D, numModels (toPat D) = 0 → accP I w C j τ D ≤ 1 / 3) :
    (16 : ℝ) ^ s ≤ 8 * L := by
  classical
  obtain ⟨hhq, hHR, hcirc⟩ := graphbound B hB hCKR d r s hK hd hr hs hsq
  set h := r * s
  set C' : ι → List (MGate (K × K)) := fun i => projC F O (C i)
  have hg : ∀ i x, gval (C' i) x (j i) = gval (C i) (proj F O x) (j i) :=
    fun i x => gval_projC F O hO (C i) x (j i)
  set A : ι → Finset (Finset (K × K)) := fun i => univ.filter (fun x => τ i ≤ gval (C' i) x (j i))
  have hb : ∀ i, muP (muG h) (A i) - unif (A i) ≤ 2 * L * (1 / 16 : ℝ) ^ s := by
    intro i
    have := (hcirc (C' i) (j i) (τ i) (projC_circuit F O r (C i) (hC i))
      (by simp only [C', projC_length]; exact hj i)).1
    have hl : ((C' i).length : ℝ) ≤ L := by simp only [C', projC_length]; exact_mod_cast hL i
    refine this.trans ?_
    gcongr
  -- the sums
  have hsumX : ∑ i ∈ I, w i * muP (muG h) (A i) =
      ∑ x : Finset (K × K), muG h x * accP I w C j τ (proj F O x) := by
    simp only [muP, A, accP, mul_sum, sum_filter, hg]
    rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro i _
    split_ifs <;> ring
  have hsumY : ∑ i ∈ I, w i * unif (A i) =
      (∑ y : Finset (K × K), accP I w C j τ (proj F O y)) / 2 ^ Fintype.card (K × K) := by
    have hu : ∀ i, unif (A i) = ∑ y : Finset (K × K),
        (if τ i ≤ gval (C i) (proj F O y) (j i) then (1 : ℝ) else 0) / 2 ^ Fintype.card (K × K) := by
      intro i; simp only [unif, A, hg]; rw [← sum_div, card_filter]; push_cast; rfl
    rw [sum_div]; simp only [hu, mul_sum, accP, sum_div]
    rw [sum_comm]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro i _; ring
  have hX : 2 / 3 ≤ ∑ i ∈ I, w i * muP (muG h) (A i) := by
    rw [hsumX]
    have htot : ∑ x : Finset (K × K), muG h x = 1 := by
      have := muG_total (K := K) h; simpa [muP] using this
    calc (2 / 3 : ℝ) = ∑ x : Finset (K × K), muG h x * (2 / 3) := by rw [← sum_mul, htot]; ring
      _ ≤ _ := by
        apply sum_le_sum; intro x _
        by_cases hx : ∃ c : Fin h → K, graph c = x
        · obtain ⟨c, rfl⟩ := hx
          apply mul_le_mul_of_nonneg_left _ (muG_nonneg _ _)
          apply hacc1
          rw [hcount]
          rw [card_eq_one]; refine ⟨c, ?_⟩
          ext c'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨graph_sub_graph hhq c c', fun h' => h' ▸ le_rfl⟩
        · have : muG h x = 0 := by
            unfold muG
            rw [filter_false_of_mem (fun c _ => fun h' => hx ⟨c, h'⟩)]; simp
          rw [this]; simp
  have hY : ∑ i ∈ I, w i * unif (A i) ≤ 1 / 3 + (1 / 2 : ℝ) ^ (Fintype.card K / 2) := by
    rw [hsumY]
    have hle : ∀ y : Finset (K × K), accP I w C j τ (proj F O y) ≤
        1 / 3 + (if HR h y then 1 else 0) := by
      intro y
      by_cases hy : HR h y
      · rw [if_pos hy]; have := accP_le_one I w hw hw1 C j τ (proj F O y); linarith
      · rw [if_neg hy, add_zero]
        apply hacc0
        rw [hcount, card_eq_zero, filter_eq_empty_iff]
        intro c _ hc; exact hy ⟨c, hc⟩
    have hpos : (0 : ℝ) < 2 ^ Fintype.card (K × K) := by positivity
    rw [div_le_iff₀ hpos]
    calc ∑ y : Finset (K × K), accP I w C j τ (proj F O y)
        ≤ ∑ y : Finset (K × K), (1 / 3 + (if HR h y then (1 : ℝ) else 0)) := sum_le_sum fun y _ => hle y
      _ = (1 / 3 + unif (univ.filter (HR (K := K) h))) * 2 ^ Fintype.card (K × K) := by
          rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]
          unfold unif
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
          push_cast; ring
      _ ≤ _ := by gcongr
  have hdiff : ∑ i ∈ I, w i * (muP (muG h) (A i) - unif (A i)) ≤ 2 * L * (1 / 16 : ℝ) ^ s := by
    calc ∑ i ∈ I, w i * (muP (muG h) (A i) - unif (A i))
        ≤ ∑ i ∈ I, w i * (2 * L * (1 / 16 : ℝ) ^ s) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw i)
      _ = 2 * L * (1 / 16 : ℝ) ^ s := by rw [← sum_mul, hw1, one_mul]
  have hsplit : ∑ i ∈ I, w i * (muP (muG h) (A i) - unif (A i)) =
      ∑ i ∈ I, w i * muP (muG h) (A i) - ∑ i ∈ I, w i * unif (A i) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  -- q ≥ 8
  have hq : (1 / 2 : ℝ) ^ (Fintype.card K / 2) ≤ 1 / 16 := by
    have h320 : (320 : ℝ) ≤ 2 ^ d := by
      have : (160 : ℝ) * 1 * 2 * 1 * 1 ≤ 160 * B * r * d * s := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) ≤ s := by exact_mod_cast hs
        gcongr
      linarith
    have : 4 ≤ Fintype.card K / 2 := by
      have : (320 : ℝ) ≤ (Fintype.card K : ℝ) := by rw [hK]; push_cast; linarith
      have : 320 ≤ Fintype.card K := by exact_mod_cast this
      omega
    calc (1 / 2 : ℝ) ^ (Fintype.card K / 2) ≤ (1 / 2) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) this
      _ = 1 / 16 := by norm_num
  have hfin : (1 / 4 : ℝ) ≤ 2 * L * (1 / 16 : ℝ) ^ s := by linarith
  have h16 : (0 : ℝ) < 16 ^ s := by positivity
  rw [one_div_pow, ← div_eq_mul_one_div, le_div_iff₀ h16] at hfin
  linarith

end core

end

/-! ### Choice of the parameters and `thm:main` -/

/-- Number of variables used by the template with `d = 3e` (with `h ≤ q = 2^{3e}`). -/
def Nbound (e : ℕ) : ℕ :=
  3 + (2 ^ (3 * e) * (3 * e) + (2 ^ (3 * e) * (3 * e) + ∑ i ∈ range (3 * e), lvlCost (3 * e) i)) +
    2 ^ (3 * e) * (3 * 2 ^ (e + 1))

lemma poly_le_pow : ∀ e, 30 ≤ e → 162 * e ^ 4 + 27 * e ^ 3 + 6 * e + 3 ≤ 2 ^ (e + 1) := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h30 : (30 : ℕ) ≤ e := he
    have h1 : 30 * e ^ 3 ≤ e ^ 4 := by
      rw [show e ^ 4 = e * e ^ 3 by ring]; exact Nat.mul_le_mul_right _ h30
    have h2 : 30 * e ^ 2 ≤ e ^ 3 := by
      rw [show e ^ 3 = e * e ^ 2 by ring]; exact Nat.mul_le_mul_right _ h30
    have h3 : 30 * e ≤ e ^ 2 := by
      rw [show e ^ 2 = e * e by ring]; exact Nat.mul_le_mul_right _ h30
    have key : 162 * (e + 1) ^ 4 + 27 * (e + 1) ^ 3 + 6 * (e + 1) + 3 ≤
        2 * (162 * e ^ 4 + 27 * e ^ 3 + 6 * e + 3) := by
      ring_nf; nlinarith [h1, h2, h3, h30]
    calc _ ≤ 2 * (162 * e ^ 4 + 27 * e ^ 3 + 6 * e + 3) := key
      _ ≤ 2 * 2 ^ (e + 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (e + 1 + 1) := by ring

lemma sum_lvlCost_le (d : ℕ) : ∑ i ∈ range d, lvlCost d i ≤ 2 ^ d * (d * (d * (d * (2 * d + 1)))) := by
  calc ∑ i ∈ range d, lvlCost d i ≤ ∑ _i ∈ range d, 2 ^ d * (d * (d * (2 * d + 1))) := by
        apply sum_le_sum; intro i hi; simp only [mem_range] at hi; unfold lvlCost
        gcongr; omega
    _ = 2 ^ d * (d * (d * (d * (2 * d + 1)))) := by simp; ring

lemma Nbound_le (e : ℕ) (he : 30 ≤ e) : Nbound e ≤ 8 * 16 ^ e := by
  have hq : 2 ^ (3 * e) = 8 ^ e := by rw [pow_mul]; norm_num
  have h16 : 16 ^ e = 8 ^ e * 2 ^ e := by rw [← mul_pow]; norm_num
  have hs := sum_lvlCost_le (3 * e)
  have hp := poly_le_pow e he
  have h8 : 1 ≤ 8 ^ e := Nat.one_le_pow _ _ (by norm_num)
  unfold Nbound
  rw [hq] at hs ⊢
  rw [h16, pow_succ 2 e]
  have key : 3 + (8 ^ e * (3 * e) + (8 ^ e * (3 * e) + 8 ^ e * (3 * e * (3 * e * (3 * e *
      (2 * (3 * e) + 1)))))) ≤ 8 ^ e * (2 * 2 ^ e) := by
    have : 3 + 6 * e + 27 * e ^ 3 * (6 * e + 1) ≤ 2 * 2 ^ e := by
      calc 3 + 6 * e + 27 * e ^ 3 * (6 * e + 1) = 162 * e ^ 4 + 27 * e ^ 3 + 6 * e + 3 := by ring
        _ ≤ 2 ^ (e + 1) := hp
        _ = 2 * 2 ^ e := by ring
    calc 3 + (8 ^ e * (3 * e) + (8 ^ e * (3 * e) + 8 ^ e * (3 * e * (3 * e * (3 * e *
          (2 * (3 * e) + 1))))))
        ≤ 8 ^ e * 3 + 8 ^ e * (6 * e) + 8 ^ e * (27 * e ^ 3 * (6 * e + 1)) := by nlinarith [h8]
      _ = 8 ^ e * (3 + 6 * e + 27 * e ^ 3 * (6 * e + 1)) := by ring
      _ ≤ 8 ^ e * (2 * 2 ^ e) := Nat.mul_le_mul_left _ this
  nlinarith [key, hs]

/-- The threshold `n₀` of `thm:main`. -/
def nZero : ℕ := Nbound 30

lemma two_pow_le (s L : ℕ) (hs1 : 1 ≤ s) (h : (16 : ℝ) ^ s ≤ 8 * L) : (2 : ℝ) ^ s ≤ L := by
  have e1 : (16 : ℝ) ^ s = 2 ^ s * 8 ^ s := by rw [← mul_pow]; norm_num
  have h8 : (8 : ℝ) ≤ 8 ^ s := by
    calc (8 : ℝ) = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ s := pow_le_pow_right₀ (by norm_num) hs1
  have : (2 : ℝ) ^ s * 8 ≤ 8 * L := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) s]
  linarith

/-- The real estimates of the proof of `thm:main`: with `q = 2^{3e} ≤ n`, `n³ < 128³ q⁴`
(i.e. `n^{3/4} < 64 q`) and `r ≤ n^{3/4}/(10240 B log₂ n)`, the number
`x = q/(160 B r log₂ q)` satisfies `x ≥ 1` and `x/2 ≥ n^{3/4}/(20480 B r log₂ n)`. -/
lemma param_est (n q e r : ℕ) (B : ℝ) (hB : 1 ≤ B) (hq0 : 0 < q) (hq : q = 2 ^ (3 * e))
    (he : 1 ≤ e) (hqn : q ≤ n) (hn3 : n ^ 3 < 128 ^ 3 * q ^ 4) (hr : 2 ≤ r)
    (hrn : (r : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) / (10240 * B * Real.logb 2 n)) :
    1 ≤ (q : ℝ) / (160 * B * r * (3 * e)) ∧
      (n : ℝ) ^ (3 / 4 : ℝ) / (20480 * B * r * Real.logb 2 n) ≤
        (q : ℝ) / (160 * B * r * (3 * e)) / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hnR : (0 : ℝ) < n := by have : 0 < n := lt_of_lt_of_le hq0 hqn; exact_mod_cast this
  have hn34 : (n : ℝ) ^ (3 / 4 : ℝ) < 64 * q := by
    have hx : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have h4 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
    rw [← pow_lt_pow_iff_left₀ hx (by positivity) (by norm_num : (4 : ℕ) ≠ 0), h4]
    have : ((n ^ 3 : ℕ) : ℝ) < ((128 ^ 3 * q ^ 4 : ℕ) : ℝ) := by exact_mod_cast hn3
    push_cast at this
    have : (64 * (q : ℝ)) ^ 4 = 64 ^ 4 * (q : ℝ) ^ 4 := by ring
    rw [this]
    have : (0 : ℝ) ≤ (q : ℝ) ^ 4 := by positivity
    nlinarith
  have hlog : (3 * e : ℝ) ≤ Real.logb 2 n := by
    have : Real.logb 2 (q : ℝ) = 3 * e := by
      rw [hq]; push_cast; rw [Real.logb_pow]; simp
    rw [← this]
    exact Real.logb_le_logb_of_le (by norm_num) hqR (by exact_mod_cast hqn)
  have hdR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hlogpos : (0 : ℝ) < Real.logb 2 n := by linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : 0 < 160 * B * r * (3 * e) := by positivity
  have h1 : (r : ℝ) * (10240 * B * Real.logb 2 n) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    rwa [le_div_iff₀ (by positivity)] at hrn
  have hrB : (0 : ℝ) ≤ r * B := by positivity
  have h2 : 160 * B * r * (3 * e) * 64 ≤ (r : ℝ) * (10240 * B * Real.logb 2 n) := by
    have : (r : ℝ) * B * (3 * e) ≤ r * B * Real.logb 2 n := mul_le_mul_of_nonneg_left hlog hrB
    nlinarith
  constructor
  · rw [le_div_iff₀ hden, one_mul]; linarith
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (r : ℝ) * B * (3 * e) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
        r * B * Real.logb 2 n * (64 * q) := by
      have := mul_le_mul_of_nonneg_left hlog hrB
      have hx : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
      calc (r : ℝ) * B * (3 * e) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
            r * B * Real.logb 2 n * (n : ℝ) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right this hx
        _ ≤ r * B * Real.logb 2 n * (64 * q) := by
            apply mul_le_mul_of_nonneg_left hn34.le; positivity
    nlinarith

/-- **`thm:main`.** Constants (with `B ≥ 1` the constant of `lem:sunflower`): `n₀ = Nbound 30`,
`C = 10240 B`, `c = 1/(20480 B)`. For `n ≥ n₀`, `2 ≤ r ≤ n^{3/4}/(C log₂ n)`, every randomized
monotone real circuit of fan-in `≤ r` (a probability distribution `w` on finitely many circuits
`C i`, each with at most `L` gates, output gate `j i` and threshold `τ i`) that accepts every
deletion pattern with exactly one model with probability `≥ 2/3` and every pattern with no model
with probability `≤ 1/3` has `L ≥ 2^{c n^{3/4}/(r log₂ n)}`.

Hypothesis: `lem:sunflower` (Cavalar–Kumar–Rossman), an external result, as `CKRHalf U B` for all
finite `U`. Gap with the article: none in the statement (here `L` bounds the gates other than the
threshold, which only strengthens the conclusion since the article counts the threshold gate);
the second sentence of `thm:main` (advantage on explicit distributions) is `main_core` /
`lem:graphbound` applied to the template. -/
theorem thm_main (B : ℝ) (hB : 1 ≤ B)
    (hCKR : ∀ (U : Type) [Fintype U] [DecidableEq U], CKRHalf U B)
    (n : ℕ) (hn : nZero ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (hrn : (r : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) / (10240 * B * Real.logb 2 n))
    {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i ∈ I, w i = 1)
    (C : ι → List (MGate (Clause3 n))) (hC : ∀ i, IsCircuit r (C i)) (L : ℕ)
    (hL : ∀ i, (C i).length ≤ L) (j : ι → ℕ) (hj : ∀ i, j i < (C i).length) (τ : ι → ℝ)
    (hacc1 : ∀ D, numModels (toPat D) = 1 → 2 / 3 ≤ accP I w C j τ D)
    (hacc0 : ∀ D, numModels (toPat D) = 0 → accP I w C j τ D ≤ 1 / 3) :
    (2 : ℝ) ^ ((n : ℝ) ^ (3 / 4 : ℝ) / (20480 * B * r * Real.logb 2 n)) ≤ L := by
  classical
  -- choice of e
  set P : ℕ → Prop := fun e => 30 ≤ e ∧ Nbound e ≤ n
  have hNe_ge : ∀ m, 2 ^ (3 * m) ≤ Nbound m := by
    intro m
    have : 2 ^ (3 * m) ≤ 2 ^ (3 * m) * (3 * 2 ^ (m + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
    exact le_trans this (Nat.le_add_left _ _)
  have hN30 : 30 ≤ Nbound 30 := by
    have h1 : 30 < 2 ^ 30 := Nat.lt_two_pow_self
    have h2 : 2 ^ 30 ≤ 2 ^ (3 * 30) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have := hNe_ge 30; unfold nZero at hn; omega
  have hn30 : 30 ≤ n := le_trans hN30 hn
  have hP30 : P 30 := ⟨le_rfl, hn⟩
  set e := Nat.findGreatest P n
  have hPe : P e := Nat.findGreatest_spec hn30 hP30
  have hnext : n < Nbound (e + 1) := by
    by_contra hcon; push_neg at hcon
    have hle : e + 1 ≤ n := by
      have : e + 1 < 2 ^ (3 * (e + 1)) := by
        calc e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
          _ ≤ 2 ^ (3 * (e + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hNe_ge (e + 1); omega
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e) hle ⟨by have := hPe.1; omega, hcon⟩
  have he30 : 30 ≤ e := hPe.1
  have hNle := Nbound_le (e + 1) (by omega)
  -- the field
  have hd0 : 3 * e ≠ 0 := by omega
  let K := GaloisField 2 (3 * e)
  letI : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ (3 * e) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (3 * e) hd0
  let bs : Module.Basis (Fin (3 * e)) (ZMod 2) K :=
    Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hd0)
  -- real estimates
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = 2 ^ (3 * e) := ⟨_, rfl⟩
  have hqn : q ≤ n := hqdef ▸ le_trans (hNe_ge e) hPe.2
  have hn3 : n ^ 3 < 128 ^ 3 * q ^ 4 := by
    have h1 : n < 128 * 16 ^ e := by
      have : 8 * 16 ^ (e + 1) = 128 * 16 ^ e := by ring
      omega
    have h2 : q ^ 4 = (16 ^ e) ^ 3 := by
      rw [hqdef, ← pow_mul, ← pow_mul]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
    rw [h2, ← mul_pow]
    exact Nat.pow_lt_pow_left h1 (by norm_num)
  have hq0 : 0 < q := by rw [hqdef]; positivity
  obtain ⟨hx1, hxs⟩ := param_est n q e r B hB hq0 hqdef (by omega) hqn hn3 hr hrn
  set x : ℝ := (q : ℝ) / (160 * B * r * (3 * e)) with hx
  set s := ⌊x⌋₊ with hsdef
  have hs1 : 1 ≤ s := Nat.one_le_floor_iff _ |>.mpr hx1
  have hsx : (s : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hsx2 : x / 2 ≤ s := by
    have := Nat.sub_one_lt_floor x
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    rw [← hsdef] at this
    linarith [max_le_iff.mpr (⟨by linarith, by linarith⟩ : x / 2 ≤ s ∧ x / 2 ≤ s)]
  have hsq : 160 * B * r * (3 * e : ℕ) * s ≤ (2 : ℝ) ^ (3 * e) := by
    have : (2 : ℝ) ^ (3 * e) = q := by rw [hqdef]; push_cast; ring
    rw [this]
    have : 160 * B * r * (3 * e : ℕ) * s ≤ 160 * B * r * (3 * e) * x := by
      push_cast; gcongr
    calc _ ≤ 160 * B * r * (3 * e) * x := this
      _ = q := by rw [hx]; field_simp
  -- the template
  have hrs : r * s ≤ 2 ^ (3 * e) := by
    have := (graphbound (K := K) B hB (hCKR (K × K)) (3 * e) r s hK (by omega) hr hs1 hsq).1
    rwa [hK] at this
  obtain ⟨F, O, hO, -, hcount⟩ := template bs (by omega) (r * s) hrs n (by
    have h1 := hPe.2; unfold Nbound at h1; rw [hK]
    have h2 : r * s * (3 * e) ≤ 2 ^ (3 * e) * (3 * e) := Nat.mul_le_mul_right _ hrs
    omega)
  have hcore := main_core (K := K) B hB (hCKR (K × K)) (3 * e) r s hK (by omega) hr hs1 hsq F O hO
    hcount I w hw hw1 C hC L hL j hj τ hacc1 hacc0
  -- conclusion
  have h2s : (2 : ℝ) ^ s ≤ L := two_pow_le s L hs1 hcore
  have hexp : (n : ℝ) ^ (3 / 4 : ℝ) / (20480 * B * r * Real.logb 2 n) ≤ s := hxs.trans hsx2
  calc (2 : ℝ) ^ ((n : ℝ) ^ (3 / 4 : ℝ) / (20480 * B * r * Real.logb 2 n))
      ≤ (2 : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ s := Real.rpow_natCast 2 s
    _ ≤ L := h2s

end MonotoneRealSat

#print axioms MonotoneRealSat.template
#print axioms MonotoneRealSat.count_models
#print axioms MonotoneRealSat.eval_all
#print axioms MonotoneRealSat.gval_projC
#print axioms MonotoneRealSat.main_core
#print axioms MonotoneRealSat.thm_main
