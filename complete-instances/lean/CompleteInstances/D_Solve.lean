/-
# Article D — `sec:algT`: procedure `Solve` (types of lines, choice of the type, number of phases)

The width bound produced by Algorithm T (`lem:width` + `lem:phase` + proof of `thm:alg`), under an
explicit counting bound `T/√Π ≤ B` for the lines of one type (`CountHyp`, which for `𝔽₃^k` is proved
from `lem:countfin` in `D_ThmU`).
-/
import CompleteInstances.D_AlgT

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace CompleteInstances

/-! ## Sorted triples -/

lemma sorted_eq {a b c a' b' c' : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h1' : a' ≤ b') (h2' : b' ≤ c')
    (h : ({a, b, c} : Multiset ℕ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have m1 : a' ∈ ({a, b, c} : Multiset ℕ) := by rw [h]; simp
  have m2 : a ∈ ({a', b', c'} : Multiset ℕ) := by rw [← h]; simp
  have m3 : c' ∈ ({a, b, c} : Multiset ℕ) := by rw [h]; simp
  have m4 : c ∈ ({a', b', c'} : Multiset ℕ) := by rw [← h]; simp
  have hs := congrArg Multiset.sum h
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at m1 m2 m3 m4 hs
  omega

/-- There are at most `τ = C(Λ+2, 3)` types (non-decreasing triples of classes `< Λ`). -/
lemma card_types_le (Λ : ℕ) (hΛ : 1 ≤ Λ) (X : Finset (ℕ × ℕ × ℕ))
    (hX : ∀ t ∈ X, t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < Λ) : X.card ≤ (Λ + 2).choose 3 := by
  classical
  have hm : ∀ a, a % Λ < Λ := fun a => Nat.mod_lt _ (by omega)
  let f : ℕ × ℕ × ℕ → Sym (Fin Λ) 3 :=
    fun t => ⟨{⟨t.1 % Λ, hm _⟩, ⟨t.2.1 % Λ, hm _⟩, ⟨t.2.2 % Λ, hm _⟩}, by simp⟩
  have hinj : Set.InjOn f X := by
    intro t ht t' ht' h
    have h' := congrArg (fun s : Sym (Fin Λ) 3 => (s.1.map Fin.val : Multiset ℕ)) h
    obtain ⟨a1, a2, a3⟩ := hX t ht
    obtain ⟨b1, b2, b3⟩ := hX t' ht'
    simp only [f, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h'
    rw [Nat.mod_eq_of_lt (by omega : t.1 < Λ), Nat.mod_eq_of_lt (by omega : t.2.1 < Λ),
      Nat.mod_eq_of_lt a3, Nat.mod_eq_of_lt (by omega : t'.1 < Λ),
      Nat.mod_eq_of_lt (by omega : t'.2.1 < Λ), Nat.mod_eq_of_lt b3] at h'
    obtain ⟨e1, e2, e3⟩ := sorted_eq a1 a2 b1 b2 (by simpa [Multiset.insert_eq_cons] using h')
    exact Prod.ext e1 (Prod.ext e2 e3)
  have := card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_fin] at this
  simpa [show Λ + 3 - 1 = Λ + 2 by omega] using this

section Types

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The class `⌊log₂ d_S(x)⌋` of a point. -/
noncomputable def cls (S : Finset G) (x : G) : ℕ := Nat.log 2 (deg S x)

/-- An ordering `(x, y, z)` of a line with non-decreasing classes. -/
def SortedOrd (S : Finset G) (ℓ : Finset G) (q : G × G × G) : Prop :=
  ℓ = {q.1, q.2.1, q.2.2} ∧ q.1 + q.2.1 + q.2.2 = 0 ∧ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧
    q.2.1 ≠ q.2.2 ∧ cls S q.1 ≤ cls S q.2.1 ∧ cls S q.2.1 ≤ cls S q.2.2

lemma exists_sortedOrd (S : Finset G) {ℓ : Finset G} (hl : IsLine ℓ) :
    ∃ q, SortedOrd S ℓ q := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl, hs⟩ := hl
  have key : ∀ x y z : G, ({x, y, z} : Finset G) = {a, b, c} → x + y + z = 0 → x ≠ y → x ≠ z →
      y ≠ z → cls S x ≤ cls S y → cls S y ≤ cls S z → ∃ q, SortedOrd S {a, b, c} q :=
    fun x y z e s n1 n2 n3 o1 o2 => ⟨(x, y, z), e.symm, s, n1, n2, n3, o1, o2⟩
  have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm
  have e1 : ({a, c, b} : Finset G) = {a, b, c} := by rw [pair_comm]
  have e2 : ({b, a, c} : Finset G) = {a, b, c} := insert_comm _ _ _
  have e3 : ({c, a, b} : Finset G) = {a, b, c} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have e4 : ({b, c, a} : Finset G) = {a, b, c} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have e5 : ({c, b, a} : Finset G) = {a, b, c} := by
    ext w; simp only [mem_insert, mem_singleton]; tauto
  have s1 : a + c + b = 0 := by simpa only [add_comm, add_left_comm, add_assoc] using hs
  have s2 : b + a + c = 0 := by simpa only [add_comm, add_left_comm, add_assoc] using hs
  have s3 : c + a + b = 0 := by simpa only [add_comm, add_left_comm, add_assoc] using hs
  have s4 : b + c + a = 0 := by simpa only [add_comm, add_left_comm, add_assoc] using hs
  have s5 : c + b + a = 0 := by simpa only [add_comm, add_left_comm, add_assoc] using hs
  rcases le_total (cls S a) (cls S b) with h1 | h1
  · rcases le_total (cls S b) (cls S c) with h2 | h2
    · exact key a b c rfl hs hab hac hbc h1 h2
    · rcases le_total (cls S a) (cls S c) with h3 | h3
      · exact key a c b e1 s1 hac hab hcb h3 h2
      · exact key c a b e3 s3 hca hcb hab h3 h1
  · rcases le_total (cls S a) (cls S c) with h2 | h2
    · exact key b a c e2 s2 hba hbc hac h1 h2
    · rcases le_total (cls S b) (cls S c) with h3 | h3
      · exact key b c a e4 s4 hbc hba hca h3 h2
      · exact key c b a e5 s5 hcb hca hba h3 h1

/-- The type of a line: its sorted triple of classes. -/
noncomputable def typ (S : Finset G) (ℓ : Finset G) : ℕ × ℕ × ℕ := by
  classical exact if h : ∃ q, SortedOrd S ℓ q then
    (cls S h.choose.1, cls S h.choose.2.1, cls S h.choose.2.2) else (0, 0, 0)

lemma typ_spec (S : Finset G) {ℓ : Finset G} (hl : IsLine ℓ) :
    ∃ q, SortedOrd S ℓ q ∧ typ S ℓ = (cls S q.1, cls S q.2.1, cls S q.2.2) := by
  have h := exists_sortedOrd S hl
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold typ; exact dif_pos h

/-- Two lines through `x` are disjoint outside `x`, so `2 d_S(x) + 1 ≤ N`. -/
lemma two_deg_le (S : Finset G) (x : G) : 2 * deg S x + 1 ≤ Fintype.card G := by
  classical
  set L := (linesIn S).filter (x ∈ ·)
  have hsub : L.biUnion (fun ℓ => ℓ.erase x) ⊆ univ.erase x := by
    intro y hy; obtain ⟨ℓ, -, hy⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨ne_of_mem_erase hy, mem_univ _⟩
  have hdisj : (L : Set (Finset G)).PairwiseDisjoint (fun ℓ => ℓ.erase x) := by
    intro ℓ hℓ ℓ' hℓ' hne
    simp only [Function.onFun]
    rw [disjoint_left]; intro y hy hy'
    have a := mem_filter.1 hℓ; have b := mem_filter.1 hℓ'
    exact hne ((mem_linesIn.1 a.1).2.eq_of_two (mem_linesIn.1 b.1).2 a.2 (mem_of_mem_erase hy)
      b.2 (mem_of_mem_erase hy') (ne_of_mem_erase hy).symm)
  have h1 := card_le_card hsub
  rw [card_biUnion hdisj, card_erase_of_mem (mem_univ _), card_univ] at h1
  have h2 : ∑ ℓ ∈ L, (ℓ.erase x).card = 2 * L.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun ℓ hℓ => ?_)
    have a := mem_filter.1 hℓ
    rw [card_erase_of_mem a.2, (mem_linesIn.1 a.1).2.card_eq]
  rw [h2] at h1
  have : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨x⟩
  show 2 * L.card + 1 ≤ _
  omega

/-- `|𝓛| ≤ N(N-1)/6 < N²/6`. -/
lemma card_lines_le (S : Finset G) :
    (6 * (linesIn S).card : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
  have hs := sum_deg S
  have h : ∑ x ∈ S, 2 * deg S x ≤ ∑ x ∈ S, Fintype.card G :=
    sum_le_sum (fun x _ => by have := two_deg_le S x; omega)
  rw [← mul_sum, hs, sum_const, smul_eq_mul] at h
  have hS : S.card ≤ Fintype.card G := card_le_univ S
  have : 6 * (linesIn S).card ≤ Fintype.card G * Fintype.card G :=
    by nlinarith
  exact_mod_cast (by rw [sq]; exact_mod_cast this :
    ((6 * (linesIn S).card : ℕ) : ℝ) ≤ (Fintype.card G : ℝ) ^ 2)

end Types

/-! ## The number of phases -/

/-- `R(E) = 1 + 2τ ln E` for `E ≥ 1`, `R(E) = 0` otherwise: a bound on the number of phase trees met
by a path starting with `E` lines (proof of `thm:alg`: `E_{i+1} ≤ E_i (1 - 1/(2τ))`). -/
noncomputable def Rf (τ E : ℝ) : ℝ := if E < 1 then 0 else 1 + 2 * τ * Real.log E

lemma Rf_nonneg {τ E : ℝ} (hτ : 0 ≤ τ) : 0 ≤ Rf τ E := by
  unfold Rf; split_ifs with h
  · exact le_rfl
  · have := Real.log_nonneg (not_lt.1 h); positivity

lemma one_le_Rf {τ E : ℝ} (hτ : 0 ≤ τ) (hE : 1 ≤ E) : 1 ≤ Rf τ E := by
  unfold Rf; rw [if_neg (not_lt.2 hE)]
  have := Real.log_nonneg hE; nlinarith

lemma Rf_mono {τ E E' : ℝ} (hτ : 0 ≤ τ) (h : E' ≤ E) : Rf τ E' ≤ Rf τ E := by
  by_cases h' : E' < 1
  · unfold Rf; rw [if_pos h']; exact Rf_nonneg hτ
  · have h1 : 1 ≤ E' := not_lt.1 h'
    unfold Rf; rw [if_neg h', if_neg (by linarith)]
    have := Real.log_le_log (by linarith) h
    nlinarith

lemma Rf_step {τ E E' : ℝ} (hτ : 1 ≤ τ) (hE : 1 ≤ E) (hE' : E' ≤ E * (1 - 1 / (2 * τ))) :
    Rf τ E' ≤ Rf τ E - 1 := by
  have hR : Rf τ E = 1 + 2 * τ * Real.log E := by unfold Rf; rw [if_neg (not_lt.2 hE)]
  rw [hR]
  by_cases h' : E' < 1
  · unfold Rf; rw [if_pos h']; have := Real.log_nonneg hE; nlinarith
  · have h1 : 1 ≤ E' := not_lt.1 h'
    unfold Rf; rw [if_neg h']
    have hq : 0 < 1 - 1 / (2 * τ) := by
      have : 1 / (2 * τ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have l1 : Real.log E' ≤ Real.log (E * (1 - 1 / (2 * τ))) := Real.log_le_log (by linarith) hE'
    rw [Real.log_mul (by linarith) hq.ne'] at l1
    have l2 : Real.log (1 - 1 / (2 * τ)) ≤ (1 - 1 / (2 * τ)) - 1 := Real.log_le_sub_one_of_pos hq
    have : 2 * τ * (1 / (2 * τ)) = 1 := by field_simp
    nlinarith

/-! ## The counting bound and the procedure `Solve` -/

section Solve

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The counting bound used for a phase: a set `𝒯` of lines of `𝓛(S₀)` each having an ordering with
degrees `d_{S₀}` less than `2Δ₁, 2Δ₂, 2Δ₃` (`Δ_a = 2^{c_a}`) has `|𝒯| ≤ B √(Δ₁Δ₂Δ₃)`.  For `𝔽₃^k`
it is proved from `lem:countfin` with `B = 558.1451 m₃(3k)^{1/3}` (`D_ThmU`); under `(CL)` it holds
with `B = 2√2 C N^σ` (proof of `lem:phase`). -/
def CountHyp (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (B : ℝ) : Prop :=
  ∀ (S0 : Finset G) (T : Finset (Finset G)) (c1 c2 c3 : ℕ), T ⊆ linesIn S0 →
    (∀ ℓ ∈ T, ∃ x y z, ℓ = {x, y, z} ∧ x + y + z = 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      deg S0 x < 2 ^ (c1 + 1) ∧ deg S0 y < 2 ^ (c2 + 1) ∧ deg S0 z < 2 ^ (c3 + 1)) →
    (T.card : ℝ) ≤ B * Real.sqrt ((2:ℝ) ^ c1 * (2:ℝ) ^ c2 * (2:ℝ) ^ c3)

/-- Step 3 of `Solve`: the classes, a type with the largest number of lines, and the parameters of
the phase. -/
lemma setup {Λ : ℕ} (hΛ : 1 ≤ Λ) (hdeg : ∀ (S : Finset G) x, deg S x < 2 ^ Λ) {B : ℝ}
    (hB : CountHyp G B) (S0 : Finset G) (hE : 0 < (linesIn S0).card) :
    ∃ P : Phase G, P.S0 = S0 ∧ P.Good ∧ P.E ≤ ((Λ + 2).choose 3 : ℝ) * P.TT ∧
      P.TT ≤ B * Real.sqrt ((2:ℝ) ^ P.c1 * (2:ℝ) ^ P.c2 * (2:ℝ) ^ P.c3) := by
  classical
  set L := linesIn S0
  set types := L.image (typ S0)
  have hne : types.Nonempty := (card_pos.1 hE).image _
  obtain ⟨t, ht, hmax⟩ := exists_max_image types (fun t => (L.filter (typ S0 · = t)).card) hne
  set T := L.filter (typ S0 · = t)
  let P : Phase G := ⟨S0, t.1, t.2.1, t.2.2, T⟩
  -- the types of lines
  have htyp : ∀ ℓ ∈ L, ∃ q, SortedOrd S0 ℓ q ∧ typ S0 ℓ = (cls S0 q.1, cls S0 q.2.1, cls S0 q.2.2) ∧
      q.1 ∈ ℓ ∧ q.2.1 ∈ ℓ ∧ q.2.2 ∈ ℓ := by
    intro ℓ hℓ
    obtain ⟨q, hq, he⟩ := typ_spec S0 (mem_linesIn.1 hℓ).2
    refine ⟨q, hq, he, ?_, ?_, ?_⟩ <;> rw [hq.1] <;> simp
  have hcls : ∀ ℓ ∈ L, ∀ x ∈ ℓ, cls S0 x < Λ := by
    intro ℓ hℓ x hx
    exact Nat.log_lt_of_lt_pow (by have := one_le_deg hℓ hx; omega) (hdeg S0 x)
  have hsorted : ∀ t' ∈ types, t'.1 ≤ t'.2.1 ∧ t'.2.1 ≤ t'.2.2 ∧ t'.2.2 < Λ := by
    intro t' ht'
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 ht'
    obtain ⟨q, hq, he, -, -, hz⟩ := htyp ℓ hℓ
    rw [he]; exact ⟨hq.2.2.2.2.2.1, hq.2.2.2.2.2.2, hcls ℓ hℓ _ hz⟩
  have hcard : types.card ≤ (Λ + 2).choose 3 := card_types_le Λ hΛ types hsorted
  -- `E ≤ τ T`
  have hET : L.card ≤ (Λ + 2).choose 3 * T.card := by
    rw [card_eq_sum_card_image (typ S0) L]
    calc ∑ b ∈ types, (L.filter (typ S0 · = b)).card ≤ ∑ b ∈ types, T.card :=
          sum_le_sum (fun b hb => hmax b hb)
      _ = types.card * T.card := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  -- orderings
  have hord : ∀ ℓ ∈ T, ∃ x y z, ℓ = {x, y, z} ∧ x + y + z = 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∈ P.K P.c1 ∧ y ∈ P.K P.c2 ∧ z ∈ P.K P.c3 := by
    intro ℓ hℓT
    obtain ⟨hℓ, hty⟩ := mem_filter.1 hℓT
    obtain ⟨q, hq, he, hx, hy, hz⟩ := htyp ℓ hℓ
    rw [hty] at he
    have hS := (mem_linesIn.1 hℓ).1
    refine ⟨q.1, q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, ?_, ?_, ?_⟩ <;>
      rw [P.mem_K]
    · exact ⟨hS hx, one_le_deg hℓ hx, by simp [P, he, cls]⟩
    · exact ⟨hS hy, one_le_deg hℓ hy, by simp [P, he, cls]⟩
    · exact ⟨hS hz, one_le_deg hℓ hz, by simp [P, he, cls]⟩
  have hTne : 0 < T.card := by
    obtain ⟨ℓ, hℓ, he⟩ := mem_image.1 ht
    exact card_pos.2 ⟨ℓ, mem_filter.2 ⟨hℓ, he⟩⟩
  have hs := hsorted t ht
  have hG : P.Good := {
    hT := filter_subset _ _
    hord := hord
    hc12 := hs.1
    hc23 := hs.2.1
    hE := by simp only [Phase.E, P]; exact_mod_cast hE
    hTpos := by simp only [Phase.TT, P]; exact_mod_cast hTne }
  refine ⟨P, rfl, hG, ?_, ?_⟩
  · simp only [Phase.E, Phase.TT, P]; exact_mod_cast hET
  · simp only [Phase.TT, P]
    refine hB S0 T t.1 t.2.1 t.2.2 (filter_subset _ _) (fun ℓ hℓT => ?_)
    obtain ⟨x, y, z, e, s, n1, n2, n3, hx, hy, hz⟩ := hord ℓ hℓT
    refine ⟨x, y, z, e, s, n1, n2, n3, ?_, ?_, ?_⟩
    · have h' : Nat.log 2 (deg S0 x) = P.c1 := (P.mem_K.1 hx).2.2
      change _ < 2 ^ (P.c1 + 1); rw [← h']; exact Nat.lt_pow_succ_log_self (by norm_num) _
    · have h' : Nat.log 2 (deg S0 y) = P.c2 := (P.mem_K.1 hy).2.2
      change _ < 2 ^ (P.c2 + 1); rw [← h']; exact Nat.lt_pow_succ_log_self (by norm_num) _
    · have h' : Nat.log 2 (deg S0 z) = P.c3 := (P.mem_K.1 hz).2.2
      change _ < 2 ^ (P.c3 + 1); rw [← h']; exact Nat.lt_pow_succ_log_self (by norm_num) _

/-- Algorithm T as a resolution refutation (`lem:width` + `lem:phase` + proof of `thm:alg`), for the
CNF of an unsatisfiable instance on a group `G` in which every degree is `< 2^Λ`: under the counting
bound `CountHyp G B`, every restriction `F|_ρ` has a refutation of width
`⌊3 + R(E) (1 + 504 τ² B)⌋`, `E = |𝓛(S(ρ))|`, `τ = C(Λ+2, 3)`. -/
theorem solve_width {Λ : ℕ} (hΛ : 1 ≤ Λ) (hdeg : ∀ (S : Finset G) x, deg S x < 2 ^ Λ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : CountHyp G B) (Φ : Finset G → G → Bool) (hun : ∀ v, ¬ CSat (cnf Φ) v)
    (ρ : G → Option Bool) (W : ℕ)
    (hW : ⌊3 + Rf ((Λ + 2).choose 3 : ℝ) ((linesIn (freeSet ρ)).card : ℝ) *
      (1 + 504 * ((Λ + 2).choose 3 : ℝ) ^ 2 * B)⌋₊ ≤ W) :
    Der (restr (cnf Φ) ρ) W ∅ := by
  classical
  set τ : ℝ := ((Λ + 2).choose 3 : ℝ) with hτdef
  have hτ : 1 ≤ τ := by
    rw [hτdef]; exact_mod_cast Nat.choose_pos (by omega)
  set J : ℝ := 1 + 504 * τ ^ 2 * B with hJdef
  have hJ : 1 ≤ J := by have : 0 ≤ 504 * τ ^ 2 * B := by positivity
                        linarith
  have hF3 := cnf_card_le Φ
  have main : ∀ n : ℕ, ∀ ρ : G → Option Bool, Closed (cnf Φ) ρ →
      (linesIn (freeSet ρ)).card = n → ∀ W : ℕ, ⌊3 + Rf τ n * J⌋₊ ≤ W →
      Der (restr (cnf Φ) ρ) W ∅ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro ρ hcl hn W hW
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hR : Rf τ ((0 : ℕ) : ℝ) = 0 := by unfold Rf; simp
      rw [hR] at hW; simp at hW
      have h2 : ∀ C ∈ restr (cnf Φ) ρ, C.card ≤ 2 := by
        intro C hC
        obtain ⟨ℓ, hl, -, rfl⟩ := mem_restr_cnf.1 hC
        rw [card_resid]
        have h3 : (ℓ ∩ freeSet ρ).card ≤ 3 := (card_le_card inter_subset_left).trans hl.card_eq.le
        by_contra h
        have heq : ℓ ∩ freeSet ρ = ℓ :=
          eq_of_subset_of_card_le inter_subset_left (by rw [hl.card_eq]; omega)
        have : ℓ ∈ linesIn (freeSet ρ) := mem_linesIn.2 ⟨heq ▸ inter_subset_right, hl⟩
        rw [card_eq_zero] at hn; rw [hn] at this; simp at this
      exact (complete_two hun ρ h2).mono (by omega)
    · obtain ⟨P, hS0, hG, hET, hTB⟩ := setup hΛ hdeg hB (freeSet ρ) (hn ▸ hpos)
      have hEn : P.E = n := by unfold Phase.E; rw [hS0, hn]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have hRn := one_le_Rf (by linarith : (0:ℝ) ≤ τ) hn1
      have hTT := hG.hTpos
      have hsq : 0 < Real.sqrt ((2:ℝ) ^ P.c1 * (2:ℝ) ^ P.c2 * (2:ℝ) ^ P.c3) :=
        Real.sqrt_pos.2 (by positivity)
      have hPsi0 : P.Psi ρ ∅ ≤ J := by
        have h1 := P.Psi_init_le hG hS0.symm hτ hET
        have h2 : P.TT / Real.sqrt ((2:ℝ) ^ P.c1 * (2:ℝ) ^ P.c2 * (2:ℝ) ^ P.c3) ≤ B := by
          rw [div_le_iff₀ hsq]; exact hTB
        have h3 : 504 * τ ^ 2 * (P.TT / Real.sqrt ((2:ℝ) ^ P.c1 * (2:ℝ) ^ P.c2 * (2:ℝ) ^ P.c3)) ≤
            504 * τ ^ 2 * B := by gcongr
        linarith
      set A : ℝ := 3 + (Rf τ n - 1) * J with hA
      have hA3 : 3 ≤ A := by have : 0 ≤ (Rf τ n - 1) * J := by nlinarith
                             linarith
      have hinv0 : P.Inv Φ ρ ∅ := by
        refine ⟨by simp, fun y _ => ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;>
          simp only [Phase.liveAt, Phase.live, filter_empty, card_empty, Nat.cast_zero]
        · have := P.one_le_h1; linarith
        · have := P.one_le_h2; linarith
      refine P.phase_claim Φ hG hA3 (fun ρ' hcl' hS' hex W' hW' => ?_) ρ ∅ hcl (hS0 ▸ subset_rfl)
        hinv0 W ((Nat.floor_le_floor (by linarith)).trans hW)
      have hlines := P.exit_lines hG hS' hex
      rw [hEn] at hlines hET
      have hlt : (linesIn (freeSet ρ')).card < n := by
        have : ((linesIn (freeSet ρ')).card : ℝ) < n := by linarith
        exact_mod_cast this
      refine ih _ hlt ρ' hcl' rfl W' ((Nat.floor_le_floor ?_).trans hW')
      have hstep : Rf τ ((linesIn (freeSet ρ')).card : ℝ) ≤ Rf τ n - 1 := by
        refine Rf_step hτ hn1 (hlines.trans ?_)
        have : (n : ℝ) / (2 * τ) ≤ P.TT / 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have e : (n : ℝ) * (1 - 1 / (2 * τ)) = n - n / (2 * τ) := by ring
        rw [e]; linarith
      have := mul_le_mul_of_nonneg_right hstep (by linarith : (0:ℝ) ≤ J)
      linarith
  have hτ0 : (0:ℝ) ≤ τ := by linarith
  rcases up_exists hF3 ρ with h | ⟨ρ', hext, hcl', htr⟩
  · refine h.mono ?_
    have : ⌊(3:ℝ)⌋₊ ≤ ⌊3 + Rf τ ((linesIn (freeSet ρ)).card : ℝ) * J⌋₊ :=
      Nat.floor_le_floor (by have := Rf_nonneg (E := ((linesIn (freeSet ρ)).card : ℝ)) hτ0
                             nlinarith)
    simp at this; omega
  · have hW3 : 3 ≤ W := by
      have : ⌊(3:ℝ)⌋₊ ≤ ⌊3 + Rf τ ((linesIn (freeSet ρ)).card : ℝ) * J⌋₊ :=
        Nat.floor_le_floor (by have := Rf_nonneg (E := ((linesIn (freeSet ρ)).card : ℝ)) hτ0
                               nlinarith)
      simp at this; omega
    refine htr W hW3 (main _ ρ' hcl' rfl W ((Nat.floor_le_floor ?_).trans hW))
    have hle : ((linesIn (freeSet ρ')).card : ℝ) ≤ (linesIn (freeSet ρ)).card := by
      exact_mod_cast card_le_card (linesIn_mono (freeSet_mono hext))
    have := mul_le_mul_of_nonneg_right (Rf_mono hτ0 hle) (by linarith : (0:ℝ) ≤ J)
    linarith

end Solve

end CompleteInstances

#print axioms CompleteInstances.solve_width
