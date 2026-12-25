/-
# Part II — `thm:transl`(a) (Translations) and `β(K_{N,N})`

Part II of `paper/main.tex`, § 1.3 and proof of `thm:transl` in § 3.
-/
import MinkowskiSummands.E_FaceRect

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MinkowskiSummands.E

/-- Unimodality used for `β(K_{n,n}) ≥ C(n, ⌊n/3⌋)`: `C(n,r) ≤ C(n,s)` for `r ≤ s ≤ n/2`. -/
theorem choose_mono_half {n r s : ℕ} (hrs : r ≤ s) (hs : s ≤ n / 2) : n.choose r ≤ n.choose s := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `C(n, ⌊n/3⌋) ≤ C(n, k)` for `n/3 < k ≤ 2n/3`. -/
theorem choose_third_le {n k : ℕ} (h1 : n < 3 * k) (h2 : 3 * k ≤ 2 * n) :
    n.choose (n / 3) ≤ n.choose k := by
  by_cases hk : k ≤ n / 2
  · exact choose_mono_half (by omega) hk
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_mono_half (by omega) (by omega)

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

/-- For the complete graph (`E = univ`), every bijection is a perfect matching. -/
theorem PMs_univ : PMs (univ : Finset (ρ × κ)) = univ := by
  ext M; simp [mem_PMs, IsPM]

/-- In `K_{N,N}`: `#{M : M(R) = C} · C(N, k) = N!` whenever `|R| = |C| = k`. -/
theorem rectCount_univ_mul (e0 : ρ ≃ κ) {R : Finset ρ} {Cc : Finset κ} (h : R.card = Cc.card) :
    rectCount (univ : Finset (ρ × κ)) R Cc * (Fintype.card ρ).choose R.card = (Fintype.card ρ).factorial := by
  classical
  -- all fibres have the same size
  have hfib : ∀ D : Finset κ, D.card = R.card →
      ((univ : Finset (ρ ≃ κ)).filter fun M => R.map M.toEmbedding = D).card =
        rectCount (univ : Finset (ρ × κ)) R Cc := by
    intro D hD
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq Cc D (by omega)
    unfold rectCount
    rw [PMs_univ]
    have : ((univ : Finset (ρ ≃ κ)).filter fun M => R.map M.toEmbedding = D) =
        ((univ : Finset (ρ ≃ κ)).filter fun M => R.map M.toEmbedding = Cc).map
          ⟨fun M => M.trans τ, fun M M' h => by
            ext a; have := congrArg (fun e : ρ ≃ κ => e a) h; simpa using this⟩ := by
      ext M
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hM
        refine ⟨M.trans τ.symm, ?_, ?_⟩
        · have : R.map (M.trans τ.symm).toEmbedding = (R.map M.toEmbedding).map τ.symm.toEmbedding := by
            rw [Finset.map_map]; rfl
          rw [this, hM, ← hτ, Finset.map_map]; ext j; simp
        · ext a; show τ (τ.symm (M a)) = M a; simp
      · rintro ⟨M', hM', rfl⟩
        rw [← hτ, ← hM', Finset.map_map]; rfl
    rw [this, card_map]
  have htot : (univ : Finset (ρ ≃ κ)).card =
      ∑ D ∈ powersetCard R.card (univ : Finset κ),
        ((univ : Finset (ρ ≃ κ)).filter fun M => R.map M.toEmbedding = D).card := by
    apply card_eq_sum_card_fiberwise
    intro M _
    simp [mem_powersetCard]
  rw [card_univ, Fintype.card_equiv e0] at htot
  rw [htot, sum_congr rfl fun D hD => hfib D (mem_powersetCard.1 hD).2, sum_const, card_powersetCard,
    card_univ, smul_eq_mul, mul_comm, Fintype.card_congr e0.symm]

/-- `β(K_{N,N}) ≥ C(N, ⌊N/3⌋)`, multiplicative form: `rectMax(K_{N,N}) · C(N, ⌊N/3⌋) ≤ N!`. -/
theorem rectMax_univ_mul (e0 : ρ ≃ κ) :
    rectMax (univ : Finset (ρ × κ)) * (Fintype.card ρ).choose (Fintype.card ρ / 3) ≤
      (Fintype.card ρ).factorial := by
  classical
  unfold rectMax
  set s := (univ : Finset (Finset ρ × Finset κ)).filter (fun p => p.1.card = p.2.card ∧
    Fintype.card ρ < 3 * p.1.card ∧ 3 * p.1.card ≤ 2 * Fintype.card ρ) with hsdef
  by_cases hs : s.Nonempty
  · obtain ⟨p, hp, hpe⟩ := exists_mem_eq_sup s hs (fun p => rectCount (univ : Finset (ρ × κ)) p.1 p.2)
    rw [hpe]
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hp).2
    calc _ ≤ rectCount (univ : Finset (ρ × κ)) p.1 p.2 * (Fintype.card ρ).choose p.1.card :=
          Nat.mul_le_mul_left _ (choose_third_le h2 h3)
      _ = _ := rectCount_univ_mul e0 h1
  · rw [not_nonempty_iff_eq_empty.1 hs]; simp

/-- From `pm ≤ (2 size₊ + W) · rectMax` for the complete graph to `C(N, ⌊N/3⌋) ≤ 2 size₊ + W`. -/
theorem choose_le_of_complete (e0 : ρ ≃ κ) {s : ℕ}
    (h : (PMs (univ : Finset (ρ × κ))).card ≤ s * rectMax (univ : Finset (ρ × κ))) :
    (Fintype.card ρ).choose (Fintype.card ρ / 3) ≤ s := by
  rw [PMs_univ, card_univ, Fintype.card_equiv e0] at h
  have hmax := rectMax_univ_mul e0
  have hpos := Nat.factorial_pos (Fintype.card ρ)
  have : (Fintype.card ρ).factorial * (Fintype.card ρ).choose (Fintype.card ρ / 3) ≤
      s * (Fintype.card ρ).factorial := by
    calc _ ≤ s * rectMax (univ : Finset (ρ × κ)) * (Fintype.card ρ).choose (Fintype.card ρ / 3) :=
          Nat.mul_le_mul_right _ h
      _ = s * (rectMax (univ : Finset (ρ × κ)) * (Fintype.card ρ).choose (Fintype.card ρ / 3)) := by ring
      _ ≤ s * (Fintype.card ρ).factorial := Nat.mul_le_mul_left _ hmax
  rw [mul_comm ((Fintype.card ρ).factorial)] at this
  exact Nat.le_of_mul_le_mul_right this hpos

/-- No forced edge in a complete bipartite graph with at least two rows. -/
theorem complete_no_forced (e0 : ρ ≃ κ) (h2 : 2 ≤ Fintype.card ρ) :
    ∀ e ∈ (univ : Finset (ρ × κ)), ∃ M ∈ PMs (univ : Finset (ρ × κ)), M e.1 ≠ e.2 := by
  classical
  intro e _
  obtain ⟨a, ha⟩ : ∃ a : ρ, a ≠ e.1 := by
    by_contra hcon; push Not at hcon
    have : Fintype.card ρ ≤ 1 := Fintype.card_le_one_iff.2 fun x y => (hcon x).trans (hcon y).symm
    omega
  by_cases h : e0 e.1 = e.2
  · refine ⟨(Equiv.swap e.1 a).trans e0, by rw [PMs_univ]; exact mem_univ _, ?_⟩
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    rw [← h]; exact fun h' => ha (e0.injective h')
  · exact ⟨e0, by rw [PMs_univ]; exact mem_univ _, h⟩

/-- The value of the assignment problem, `f_{B_n}(w) = max_π ∑_i w_{i π(i)}`. -/
noncomputable def assignVal (n : ℕ) (w : Fin n × Fin n → ℝ) : ℝ :=
  (univ : Finset (Equiv.Perm (Fin n))).sup' univ_nonempty (fun σ => ∑ i, w (i, σ i))

/-- **`thm:transl`(a) (Translations).** Let `n ≥ 3`, `q ∈ ℝ^{n×n}` and let `Φ` be an STC with
`Φ(w) = f_{B_n}(w) + ⟨q, w⟩` for all `w ∈ ℝ^{n×n}`. Then `2 size₊(Φ) + W(Φ) ≥ C(n, ⌊n/3⌋)`.
(Exact statement of the article; maximum gates of arbitrary fan-in.) -/
theorem transl_a {n : ℕ} (hn : 3 ≤ n) (q : Fin n × Fin n → ℝ) (C : STC (Fin n × Fin n))
    (hC : ∀ w, C.eval w C.out = assignVal n w + dot q w) :
    n.choose (n / 3) ≤ 2 * C.sizePlus + C.W := by
  classical
  have hPM : (PMs (univ : Finset (Fin n × Fin n))).Nonempty := by rw [PMs_univ]; exact univ_nonempty
  have hforced := complete_no_forced (Equiv.refl (Fin n)) (by simp; omega)
  have hC' : ∀ w, C.eval w C.out =
      (PMs (univ : Finset (Fin n × Fin n))).sup' hPM (pmVal id · w) + dot q w := by
    intro w
    rw [hC w, assignVal]
    congr 1
    exact (sup'_congr hPM PMs_univ fun _ _ => rfl).symm
  have hmain := face_rect id Function.injective_id univ (by simpa using hn) hPM hforced q C hC'
  simpa using choose_le_of_complete (Equiv.refl (Fin n)) hmain

/-- Is this a maximum gate? -/
def Gate.isMax {I : Type} {m : ℕ} : Gate I m → Bool
  | .max _ => true
  | _ => false

/-- Number of maximum gates. -/
def STC.numMax {I : Type} (C : STC I) : ℕ := (univ.filter fun j => (C.gate j).isMax = true).card

/-- `thm:transl`(a), "in particular": if every maximum gate has fan-in two, `Φ` has at least
`½ C(n, ⌊n/3⌋)` maximum and addition gates, i.e. `C(n, ⌊n/3⌋) ≤ 2 (#max + #add)`. -/
theorem transl_a_fanin_two {n : ℕ} (hn : 3 ≤ n) (q : Fin n × Fin n → ℝ) (C : STC (Fin n × Fin n))
    (hC : ∀ w, C.eval w C.out = assignVal n w + dot q w)
    (h2 : ∀ j l, C.gate j = .max l → l.length = 2) :
    n.choose (n / 3) ≤ 2 * (C.numMax + C.sizePlus) := by
  have h := transl_a hn q C hC
  have hW : C.W = 2 * C.numMax := by
    classical
    rw [STC.W, STC.numMax, card_eq_sum_ones, sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    cases hj : C.gate j with
    | max l => simp [h2 j l hj, Gate.isMax]
    | _ => simp [Gate.isMax]
  omega

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.transl_a
#print axioms MinkowskiSummands.E.transl_a_fanin_two
