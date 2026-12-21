/-
# Part I — `thm:main` (thresholds `2n` and `3n`) and `thm:maxmin`
-/
import BoundedCoefficients.L_Gap
import BoundedCoefficients.L_Red

open Finset Real Filter

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {n : ℕ}

theorem wires_pos (C : Circ (Fin n × Fin n)) (hn : 2 ≤ n) (hC : ∀ G, Circ.eval (ind G) C = nu G) :
    1 ≤ Circ.wires C := by
  by_contra h0
  push Not at h0
  have hw : Circ.wires C = 0 := by omega
  have har : Circ.arity C ≤ Circ.wires C :=
    single_le_sum (f := Circ.arity) (fun _ _ => Nat.zero_le _) (Circ.mem_subs_self C)
  have hpm : HasPM (univ : Finset (Fin n × Fin n)) := ⟨1, fun i => mem_univ _⟩
  have := hC univ
  rw [nu_of_HasPM hpm] at this
  cases C with
  | var e =>
    simp [Circ.eval, ind] at this
    have : (n : ℝ) = 1 := this.symm
    have : n = 1 := by exact_mod_cast this
    omega
  | max a b => simp [Circ.arity] at har; omega
  | add a b => simp [Circ.arity] at har; omega
  | neg a => simp [Circ.arity] at har; omega

/-- A monotone separator of slack `κ < (1-ε)n` is large (from `thm:gap`). -/
theorem separator_bound (c : ℝ) (N : ℕ)
    (hgap : ∀ n ≥ N, ∀ ε : ℝ, (n : ℝ) ^ (-(1 / 65 : ℝ)) ≤ ε → ε ≤ 1 →
      ∀ C : BCirc (Fin n × Fin n), (∀ G, HasPM G → C.eval G = true) →
        (∀ G, (nu G : ℝ) ≤ ε * n → C.eval G = false) →
        exp (c * log n ^ 2 / (log (log n) + log (4 / ε))) ≤ BCirc.gates C)
    (hn : N ≤ n) (ε : ℝ) (hεn : (n : ℝ) ^ (-(1 / 65 : ℝ)) ≤ ε) (hε1 : ε ≤ 1)
    (h : Finset (Fin n × Fin n) → Prop) (κ : ℕ) (hsep : SeparatesWithSlack n h κ)
    (hκ : (κ : ℝ) < (1 - ε) * n) (B : BCirc (Fin n × Fin n)) (hB : ∀ G, B.eval G = true ↔ h G) :
    exp (c * log n ^ 2 / (log (log n) + log (4 / ε))) ≤ B.size := by
  refine (hgap n hn ε hεn hε1 B (fun G hG => ?_) (fun G hG => ?_)).trans (by exact_mod_cast BCirc.gates_le_size B)
  · exact (hB G).2 (hsep.1 G hG)
  · have : ¬ h G := hsep.2 G (by
      have : ((nu G + κ : ℕ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast this)
    cases hh : B.eval G
    · rfl
    · exact absurd ((hB G).1 hh) this

theorem n_le_deg (C : Circ (Fin n × Fin n)) (hC : ∀ G, Circ.eval (ind G) C = nu G) : n ≤ Circ.deg C := by
  have hpm : HasPM (univ : Finset (Fin n × Fin n)) := ⟨1, fun i => mem_univ _⟩
  have h1 := hC univ
  have h0 := hC ∅
  rw [nu_of_HasPM hpm] at h1
  have hnu0 : nu (∅ : Finset (Fin n × Fin n)) = 0 := by
    obtain ⟨M, hM, -, hc⟩ := exists_nu (∅ : Finset (Fin n × Fin n))
    rw [← hc, subset_empty.1 hM]; rfl
  rw [hnu0] at h0
  have := Circ.eval_lipschitz (ind univ) (ind ∅) 1 (fun e => by simp [ind]) C
  rw [h1, h0] at this
  simp at this
  exact_mod_cast this

theorem size_to_wires (W : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) :
    ((4 * (n + 1) ^ 2 * (W + 1) : ℕ) : ℝ) ≤ 32 * (n : ℝ) ^ 2 * W := by
  have : 4 * (n + 1) ^ 2 * (W + 1) ≤ 32 * n ^ 2 * W := by
    have h1 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    have h2 : W + 1 ≤ 2 * W := by omega
    calc 4 * (n + 1) ^ 2 * (W + 1) ≤ 4 * (4 * n ^ 2) * (2 * W) := by gcongr
      _ = 32 * n ^ 2 * W := by ring
  exact_mod_cast this

/-- **`thm:main`** (main theorem), items (i) and (ii).  There are absolute constants `c, c₀ > 0` and
`N` such that for `n ≥ N` and `ε ∈ [n^{-1/65}, 1]`, writing
`g(n,ε) = exp(c log²n / (log log n + log(4/ε)))` and `W` for the number of wires:
(i) if `C` computes `f_n` on `ℝ^{n×n}` and `Δ < (3-2ε)n` or `η < (1-ε)n`, then `g ≤ c₀ n² W`;
(ii) if `C(𝟙_G) = ν(G)` for all `G` and `Δ < (2-ε)n` or `η < (1-ε)n`, then `g ≤ c₀ n² W`.
Here `c = 1/256`, `c₀ = 32`.  (Model: binary `max` gates, see `L_Circuit`.) -/
theorem thm_main : ∃ c > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ,
    (n : ℝ) ^ (-(1 / 65 : ℝ)) ≤ ε → ε ≤ 1 → ∀ C : Circ (Fin n × Fin n),
    (((∀ w, Circ.eval w C = assign n w) ∧
        ((Circ.deg C : ℝ) < (3 - 2 * ε) * n ∨ (Circ.negDeg C : ℝ) < (1 - ε) * n)) ∨
      ((∀ G, Circ.eval (ind G) C = nu G) ∧
        ((Circ.deg C : ℝ) < (2 - ε) * n ∨ (Circ.negDeg C : ℝ) < (1 - ε) * n))) →
    exp (c * log n ^ 2 / (log (log n) + log (4 / ε))) ≤ c₀ * (n : ℝ) ^ 2 * Circ.wires C := by
  obtain ⟨c, hc, N, hgap⟩ := thm_gap
  refine ⟨c, hc, 32, by norm_num, Max.max N 2, fun n hn ε hεn hε1 C hC => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hε0 : 0 < ε := lt_of_lt_of_le (rpow_pos_of_pos (by positivity) _) hεn
  have hn0 : (0 : ℝ) < n := by positivity
  rcases hC with ⟨hex, hdeg⟩ | ⟨h01, hdeg⟩
  · -- (i)
    have h01 : ∀ G, Circ.eval (ind G) C = nu G := fun G => by rw [hex, assign_ind]
    have hW := wires_pos C hn2 h01
    obtain ⟨Co, -, hred⟩ := prop_redR C hex
    obtain ⟨-, hsep, B, hB, hsize⟩ := hred
    have hκ : ((Min.min (Circ.negDeg C) ((Circ.deg C - n) / 2) : ℕ) : ℝ) < (1 - ε) * n := by
      rcases hdeg with h | h
      · have : (((Circ.deg C - n) / 2 : ℕ) : ℝ) < (1 - ε) * n := by
          have h1 : (((Circ.deg C - n) / 2 : ℕ) : ℝ) * 2 ≤ ((Circ.deg C - n : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self _ 2
          have h2 := n_le_deg C h01
          rw [Nat.cast_sub h2] at h1; linarith
        exact lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) this
      · exact lt_of_le_of_lt (by exact_mod_cast min_le_left _ _) h
    have := separator_bound c N hgap hnN ε hεn hε1 _ _ hsep hκ B (fun G => by rw [hB G]; simp)
    refine this.trans ((by exact_mod_cast hsize : (B.size : ℝ) ≤ ((4 * (n + 1) ^ 2 * (Circ.wires C + 1) : ℕ) : ℝ)).trans
      (size_to_wires _ hW (by omega)))
  · -- (ii)
    have hW := wires_pos C hn2 h01
    obtain ⟨-, hsep, B, hB, hsize⟩ := prop_red01 C h01
    have hκ : ((Min.min (Circ.negDeg C) (Circ.deg C - n) : ℕ) : ℝ) < (1 - ε) * n := by
      rcases hdeg with h | h
      · have : ((Circ.deg C - n : ℕ) : ℝ) < (1 - ε) * n := by
          have h2 := n_le_deg C h01
          rw [Nat.cast_sub h2]; linarith
        exact lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) this
      · exact lt_of_le_of_lt (by exact_mod_cast min_le_left _ _) h
    have := separator_bound c N hgap hnN ε hεn hε1 _ _ hsep hκ B (fun G => by rw [hB G]; simp)
    refine this.trans ((by exact_mod_cast hsize : (B.size : ℝ) ≤ ((4 * (n + 1) ^ 2 * (Circ.wires C + 1) : ℕ) : ℝ)).trans
      (size_to_wires _ hW (by omega)))

/-- **`thm:main`, last assertion** ("in particular").  For every `k` there is `δ_k > 0` such that,
for `n` large, every exact circuit with at most `n^k` wires has `Δ ≥ 3n - 2n^{1-δ_k}`, and every
circuit exact on `0/1` inputs with at most `n^k` wires has `Δ ≥ 2n - n^{1-δ_k}`. -/
theorem thm_main_particular (k : ℕ) : ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ C : Circ (Fin n × Fin n),
    Circ.wires C ≤ n ^ k →
    ((∀ w, Circ.eval w C = assign n w) → 3 * (n : ℝ) - 2 * (n : ℝ) ^ (1 - δ) ≤ Circ.deg C) ∧
    ((∀ G, Circ.eval (ind G) C = nu G) → 2 * (n : ℝ) - (n : ℝ) ^ (1 - δ) ≤ Circ.deg C) := by
  obtain ⟨c, hc, c₀, hc₀, N₀, hmain⟩ := thm_main
  set δ : ℝ := Min.min (1 / 65) (c / (2 * (k + 3))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ65 : δ ≤ 1 / 65 := min_le_left _ _
  have hδc : δ ≤ c / (2 * (k + 3)) := min_le_right _ _
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := hlog.eventually (eventually_log_le 1 (log 4) δ hδ0)
  have hev2 := hlog.eventually (eventually_ge_atTop (log c₀ + 1))
  have hev3 := hlog.eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hev.and (hev2.and hev3))
  refine ⟨δ, hδ0, Max.max N₀ (Max.max N₁ 3), fun n hn C hW => ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : N₁ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn3 : 3 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  obtain ⟨e1, e2, e3⟩ := hN₁ n hn1
  have hnpos : (0 : ℝ) < n := by positivity
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set L := log (n : ℝ)
  set ε : ℝ := (n : ℝ) ^ (-δ) with hεdef
  have hε0 : 0 < ε := rpow_pos_of_pos hnpos _
  have hε1 : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hεn : (n : ℝ) ^ (-(1 / 65 : ℝ)) ≤ ε := rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have hεn' : ε * n = (n : ℝ) ^ (1 - δ) := by
    rw [hεdef, sub_eq_neg_add, rpow_add hnpos, rpow_one]
  -- the lower bound `g ≥ n^{k+3}`
  have hlogε : log (4 / ε) = log 4 + δ * L := by
    rw [log_div (by norm_num) hε0.ne', hεdef, log_rpow hnpos]; ring
  have hD : log L + log (4 / ε) ≤ 2 * δ * L := by rw [hlogε]; linarith
  have hDpos : 0 < log L + log (4 / ε) := by
    rw [hlogε]
    have : 0 ≤ log L := log_nonneg e3
    have : 0 < log (4 : ℝ) := log_pos (by norm_num)
    have : 0 < δ * L := by positivity
    linarith
  have hg : (n : ℝ) ^ (k + 3) ≤ exp (c * L ^ 2 / (log L + log (4 / ε))) := by
    rw [← exp_log (show (0 : ℝ) < (n : ℝ) ^ (k + 3) by positivity), log_pow]
    apply exp_le_exp.2
    rw [le_div_iff₀ hDpos]
    have hL0 : 0 ≤ L := by linarith
    calc ((k + 3 : ℕ) : ℝ) * L * (log L + log (4 / ε)) ≤ ((k + 3 : ℕ) : ℝ) * L * (2 * δ * L) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (2 * ((k : ℝ) + 3) * δ) * L ^ 2 := by push_cast; ring
      _ ≤ c * L ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [le_div_iff₀ (by positivity)] at hδc
          linarith
  have hupper : ∀ W : ℕ, W ≤ n ^ k → c₀ * (n : ℝ) ^ 2 * W < (n : ℝ) ^ (k + 3) := by
    intro W hWk
    have hc₀n : c₀ < n := by
      have : log c₀ < L := by linarith
      calc c₀ = exp (log c₀) := (exp_log hc₀).symm
        _ < exp L := exp_lt_exp.2 this
        _ = n := exp_log hnpos
    calc c₀ * (n : ℝ) ^ 2 * W ≤ c₀ * (n : ℝ) ^ 2 * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hWk) (by positivity)
      _ < n * (n : ℝ) ^ 2 * (n : ℝ) ^ k :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc₀n (by positivity)) (by positivity)
      _ = (n : ℝ) ^ (k + 3) := by ring
  constructor
  · intro hex
    by_contra hlt
    push Not at hlt
    have hdeg : (Circ.deg C : ℝ) < (3 - 2 * ε) * n := by rw [sub_mul, mul_assoc, hεn']; linarith
    have := hmain n hn0 ε hεn hε1 C (Or.inl ⟨hex, Or.inl hdeg⟩)
    linarith [hupper _ hW]
  · intro h01
    by_contra hlt
    push Not at hlt
    have hdeg : (Circ.deg C : ℝ) < (2 - ε) * n := by rw [sub_mul, hεn']; linarith
    have := hmain n hn0 ε hεn hε1 C (Or.inr ⟨h01, Or.inl hdeg⟩)
    linarith [hupper _ hW]

/-- The statement of Rao's theorem used in `thm:rao` (cited result, taken as an explicit hypothesis),
in the special case "perfect matching" versus "no matching of size `q`": there is `c₁ > 0` such that
every monotone Boolean circuit accepting all graphs with a perfect matching and rejecting all graphs
with `ν(G) < q` has at least `exp(c₁ q / √n)` gates. -/
def RaoHyp (c₁ : ℝ) : Prop :=
  ∀ (n q : ℕ), 1 ≤ q → q < n → ∀ B : BCirc (Fin n × Fin n), (∀ G, HasPM G → B.eval G = true) →
    (∀ G, nu G < q → B.eval G = false) → exp (c₁ * q / Real.sqrt n) ≤ BCirc.gates B

/-- **`thm:rao`** (conditional on Rao).  Under `RaoHyp c₁`, for `1 ≤ q < n`: an exact circuit with
`Δ < 3n - 2q` or `η < n - q`, or a circuit exact on `0/1` inputs with `Δ < 2n - q` (or `η < n - q`),
has `exp(c₁ q/√n) ≤ 32 n² W`. -/
theorem thm_rao (c₁ : ℝ) (hR : RaoHyp c₁) (n q : ℕ) (hq : 1 ≤ q) (hqn : q < n) (C : Circ (Fin n × Fin n))
    (hC : ((∀ w, Circ.eval w C = assign n w) ∧ (Circ.deg C + 2 * q < 3 * n ∨ Circ.negDeg C + q < n)) ∨
      ((∀ G, Circ.eval (ind G) C = nu G) ∧ (Circ.deg C + q < 2 * n ∨ Circ.negDeg C + q < n))) :
    exp (c₁ * q / Real.sqrt n) ≤ 32 * (n : ℝ) ^ 2 * Circ.wires C := by
  have hn2 : 2 ≤ n := by omega
  have key : ∀ (h : Finset (Fin n × Fin n) → Prop) (κ : ℕ), SeparatesWithSlack n h κ → κ + q ≤ n →
      ∀ B : BCirc (Fin n × Fin n), (∀ G, B.eval G = true ↔ h G) → exp (c₁ * q / Real.sqrt n) ≤ BCirc.gates B := by
    intro h κ hsep hκ B hB
    refine hR n q hq hqn B (fun G hG => (hB G).2 (hsep.1 G hG)) (fun G hG => ?_)
    have : ¬ h G := hsep.2 G (by omega)
    cases hh : B.eval G
    · rfl
    · exact absurd ((hB G).1 hh) this
  rcases hC with ⟨hex, hdeg⟩ | ⟨h01, hdeg⟩
  · have h01 : ∀ G, Circ.eval (ind G) C = nu G := fun G => by rw [hex, assign_ind]
    have hW := wires_pos C hn2 h01
    obtain ⟨Co, -, -, hsep, B, hB, hsize⟩ := prop_redR C hex
    have hκ : Min.min (Circ.negDeg C) ((Circ.deg C - n) / 2) + q ≤ n := by
      rcases hdeg with h | h
      · have := Nat.div_mul_le_self (Circ.deg C - n) 2
        have := n_le_deg C h01
        have : Min.min (Circ.negDeg C) ((Circ.deg C - n) / 2) ≤ (Circ.deg C - n) / 2 := min_le_right _ _
        omega
      · have : Min.min (Circ.negDeg C) ((Circ.deg C - n) / 2) ≤ Circ.negDeg C := min_le_left _ _
        omega
    have := key _ _ hsep hκ B (fun G => by rw [hB G]; simp)
    refine this.trans ?_
    refine (by exact_mod_cast (BCirc.gates_le_size B).trans hsize :
      ((BCirc.gates B : ℕ) : ℝ) ≤ ((4 * (n + 1) ^ 2 * (Circ.wires C + 1) : ℕ) : ℝ)).trans
      (size_to_wires _ hW (by omega))
  · have hW := wires_pos C hn2 h01
    obtain ⟨-, hsep, B, hB, hsize⟩ := prop_red01 C h01
    have hκ : Min.min (Circ.negDeg C) (Circ.deg C - n) + q ≤ n := by
      rcases hdeg with h | h
      · have : Min.min (Circ.negDeg C) (Circ.deg C - n) ≤ Circ.deg C - n := min_le_right _ _
        omega
      · have : Min.min (Circ.negDeg C) (Circ.deg C - n) ≤ Circ.negDeg C := min_le_left _ _
        omega
    have := key _ _ hsep hκ B (fun G => by rw [hB G]; simp)
    refine this.trans ?_
    refine (by exact_mod_cast (BCirc.gates_le_size B).trans hsize :
      ((BCirc.gates B : ℕ) : ℝ) ≤ ((4 * (n + 1) ^ 2 * (Circ.wires C + 1) : ℕ) : ℝ)).trans
      (size_to_wires _ hW (by omega))

end BoundedCoefficients

#print axioms BoundedCoefficients.thm_main
#print axioms BoundedCoefficients.thm_main_particular
#print axioms BoundedCoefficients.thm_rao
