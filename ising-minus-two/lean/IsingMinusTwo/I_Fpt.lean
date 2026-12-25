import Mathlib

/-!
# Article I — `thm:fpt` (Theorem B, first part): the FPT algorithm in the deletion distance

Setting: `A : Fin n → Fin n → ℤ` symmetric with zero diagonal, a field `h : Fin n → ℚ`, and a
vertex set `U` (the whole matrix is `U = univ`). Colourings of `U` are encoded by the set `S ⊆ U`
of `+1` spins (`sg S`), `En U S h = Σ_{i,j∈U} A_ij s_i s_j + Σ_{i∈U} h_i s_i`, and
`minE U h = min_{S ⊆ U} En U S h` is the ground-state energy.

**Model of computation (cost model).** The algorithm is a Lean function using two oracles with
specifications (`Oracles`, `OracleSpec`):
* `psd W` decides `A[W] + 2I ⪰ 0` (exact positive-semidefiniteness test, polynomial in `n`, e.g.
  by exact Gaussian elimination over `ℚ`; not formalised);
* `ade W h'` returns `minE W h'` when `A[W] + 2I ⪰ 0` (Theorem A, `thm:ADE`; polynomial in `n` and
  in the bit length of `h'`; not formalised here).
The cost counted (`.2` of every result) is the **number of oracle calls**; between two calls the
algorithm does `O(n²)` elementary operations on lists/sets and `O(n²)` additions of rationals
whose bit length is polynomial (the fields `h'` below). So a bound `N` on oracle calls gives a
running time `N · poly(n, ⟨h⟩)`.

**Vijayakumar's theorem** [Vij87] (external, explicit hypothesis `VijF`): every signed graph
(indeed every symmetric hollow integer matrix) with `A[U] + 2I ⋡ 0` has an induced subgraph on at
most 10 vertices with the same property.

Main results:
* `search_some`, `search_complete`, `search_cost` : bounded search tree for a deletion set.
* `fpt_correct` : `fptAlgo` returns `minE U h`.
* `fpt_cost` : the number of oracle calls is `≤ 3 (n+1) 10^k + 2^k`, `k` the deletion distance of
  `U` (`delDist`), which the algorithm does not need to know (iterative deepening).
-/

namespace IsingMinusTwo.Fpt

open Finset

variable {n : ℕ}

/-- Spin of `i` in the colouring encoded by `S`. -/
def sg (S : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ S then 1 else -1

/-- `E_{A[U], h}` of the colouring `S`. -/
def En (A : Fin n → Fin n → ℤ) (U S : Finset (Fin n)) (h : Fin n → ℚ) : ℚ :=
  ∑ i ∈ U, ∑ j ∈ U, (A i j : ℚ) * sg S i * sg S j + ∑ i ∈ U, h i * sg S i

/-- The ground-state energy `min_s E_{A[U],h}(s)`. -/
def minE (A : Fin n → Fin n → ℤ) (U : Finset (Fin n)) (h : Fin n → ℚ) : ℚ :=
  U.powerset.inf' ⟨∅, Finset.empty_mem_powerset U⟩ (fun S => En A U S h)

/-- `A[U] + 2I ⪰ 0`. -/
def PSDon (A : Fin n → Fin n → ℤ) (U : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, i ∉ U → x i = 0) →
    0 ≤ ∑ i, ∑ j, x i * ((A i j : ℝ) + if i = j then 2 else 0) * x j

lemma PSDon_mono {A : Fin n → Fin n → ℤ} {U W : Finset (Fin n)} (hWU : W ⊆ U) (h : PSDon A U) :
    PSDon A W := fun x hx => h x fun i hi => hx i fun hw => hi (hWU hw)

lemma PSDon_empty (A : Fin n → Fin n → ℤ) : PSDon A ∅ := by
  intro x hx
  have : x = 0 := funext fun i => hx i (Finset.notMem_empty i)
  simp [this]

/-- **Vijayakumar's theorem** [Vij87] (external; explicit hypothesis), for signed graphs:
every induced subgraph `A[U]` with `A[U] + 2I ⋡ 0` contains an induced subgraph on at most `10`
vertices with the same property. -/
def VijF : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℤ), (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) →
    ∀ U : Finset (Fin n), ¬ PSDon A U → ∃ W ⊆ U, W.card ≤ 10 ∧ ¬ PSDon A W

/-- The two oracles. -/
structure Oracles (n : ℕ) where
  psd : Finset (Fin n) → Bool
  ade : Finset (Fin n) → (Fin n → ℚ) → ℚ

/-- Their specification. -/
def OracleSpec (A : Fin n → Fin n → ℤ) (O : Oracles n) : Prop :=
  (∀ W, O.psd W = true ↔ PSDon A W) ∧ (∀ W h, PSDon A W → O.ade W h = minE A W h)

/-- The elements of `W` as a list (computable). -/
def lst (W : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (fun v => v ∈ W)

lemma mem_lst {W : Finset (Fin n)} {v : Fin n} : v ∈ lst W ↔ v ∈ W := by
  simp [lst]

lemma length_lst_le (W : Finset (Fin n)) : (lst W).length ≤ n := by
  unfold lst
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma length_lst (W : Finset (Fin n)) : (lst W).length = W.card := by
  unfold lst
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext v; simp

/-! ### Greedy extraction of a minimal non-PSD set -/

/-- Scan the list; delete `v` whenever the remaining set still fails the PSD test.
Returns the final set and the number of oracle calls. -/
def greedy (O : Oracles n) : Finset (Fin n) → List (Fin n) → Finset (Fin n) × ℕ
  | W, [] => (W, 0)
  | W, v :: l => if O.psd (W.erase v) = false then
      ((greedy O (W.erase v) l).1, (greedy O (W.erase v) l).2 + 1)
    else ((greedy O W l).1, (greedy O W l).2 + 1)

lemma greedy_spec {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O) :
    ∀ (l : List (Fin n)) (W : Finset (Fin n)), ¬ PSDon A W →
      (greedy O W l).1 ⊆ W ∧ ¬ PSDon A (greedy O W l).1 ∧
      (∀ v ∈ (greedy O W l).1, v ∈ l → PSDon A ((greedy O W l).1.erase v)) ∧
      (greedy O W l).2 = l.length
  | [], W, hW => ⟨subset_rfl, hW, fun v _ hv => absurd hv (List.not_mem_nil), rfl⟩
  | v :: l, W, hW => by
    by_cases hv : O.psd (W.erase v) = false
    · have hW' : ¬ PSDon A (W.erase v) := by
        intro h; rw [← hO.1] at h; rw [h] at hv; exact Bool.true_eq_false.mp hv |>.elim
      obtain ⟨h1, h2, h3, h4⟩ := greedy_spec hO l (W.erase v) hW'
      simp only [greedy, hv, if_true]
      refine ⟨h1.trans (Finset.erase_subset _ _), h2, fun v' hv' hl => ?_, by simp [h4]⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact absurd (h1 hv') (Finset.notMem_erase _ _)
      · exact h3 v' hv' hl
    · have hv' : O.psd (W.erase v) = true := by simpa using hv
      obtain ⟨h1, h2, h3, h4⟩ := greedy_spec hO l W hW
      simp only [greedy, hv, if_false]
      refine ⟨h1, h2, fun v' hv'' hl => ?_, by simp [h4]⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact PSDon_mono (Finset.erase_subset_erase _ h1) ((hO.1 _).mp hv')
      · exact h3 v' hv'' hl

/-- The extracted set is minimal; with Vijayakumar's theorem it has at most `10` elements. -/
lemma greedy_min {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O)
    (hV : VijF) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (he : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (W : Finset (Fin n)) (hW : ¬ PSDon A W) :
    (greedy O W (lst W)).1 ⊆ W ∧ ¬ PSDon A (greedy O W (lst W)).1 ∧
      (greedy O W (lst W)).1.card ≤ 10 ∧ (greedy O W (lst W)).2 ≤ n := by
  obtain ⟨h1, h2, h3, h4⟩ := greedy_spec hO (lst W) W hW
  set M := (greedy O W (lst W)).1
  refine ⟨h1, h2, ?_, by rw [h4]; exact length_lst_le W⟩
  obtain ⟨W', hW'M, hc, hW'⟩ := hV n A hs hd he M h2
  have : W' = M := by
    by_contra hne
    obtain ⟨v, hvM, hvW'⟩ : ∃ v ∈ M, v ∉ W' := by
      by_contra hall; push Not at hall
      exact hne (Finset.Subset.antisymm hW'M hall)
    have := h3 v hvM (mem_lst.mpr (h1 hvM))
    refine hW' (PSDon_mono (fun x hx => Finset.mem_erase.mpr ⟨?_, hW'M hx⟩) this)
    rintro rfl; exact hvW' hx
  rw [← this]; exact hc

/-! ### The bounded search tree -/

/-- The first `some` in a list of results. -/
def firstSome {α : Type*} : List (Option α × ℕ) → Option α
  | [] => none
  | (some a, _) :: _ => some a
  | (none, _) :: l => firstSome l

lemma firstSome_some {α : Type*} : ∀ (l : List (Option α × ℕ)) (a : α), firstSome l = some a →
    ∃ r ∈ l, r.1 = some a
  | [], a, h => by simp [firstSome] at h
  | (some b, c) :: l, a, h => ⟨(some b, c), List.mem_cons_self .., by simpa [firstSome] using h⟩
  | (none, c) :: l, a, h => by
    obtain ⟨r, hr, hr1⟩ := firstSome_some l a (by simpa [firstSome] using h)
    exact ⟨r, List.mem_cons_of_mem _ hr, hr1⟩

lemma firstSome_isSome {α : Type*} : ∀ (l : List (Option α × ℕ)), (∃ r ∈ l, r.1.isSome) →
    (firstSome l).isSome
  | [], ⟨r, hr, _⟩ => absurd hr List.not_mem_nil
  | (some b, c) :: l, _ => by simp [firstSome]
  | (none, c) :: l, ⟨r, hr, hs⟩ => by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp at hs
    · simpa [firstSome] using firstSome_isSome l ⟨r, hr, hs⟩

/-- Search for a deletion set `Y ⊇ X` with `|Y \ X| ≤ k` and `A[U \ Y] + 2I ⪰ 0`:
if `U \ X` fails the test, extract a minimal failing set `W` and branch on its vertices.
Returns the set found (if any) and the number of oracle calls. -/
def search (O : Oracles n) (U X : Finset (Fin n)) : ℕ → Option (Finset (Fin n)) × ℕ
  | 0 => (if O.psd (U \ X) then some X else none, 1)
  | k + 1 => if O.psd (U \ X) then (some X, 1) else
      (firstSome ((lst (greedy O (U \ X) (lst (U \ X))).1).map (fun v => search O U (insert v X) k)),
        1 + (greedy O (U \ X) (lst (U \ X))).2 +
          (((lst (greedy O (U \ X) (lst (U \ X))).1).map
            (fun v => search O U (insert v X) k)).map Prod.snd).sum)

theorem search_some {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O)
    (U : Finset (Fin n)) : ∀ (k : ℕ) (X Y : Finset (Fin n)), (search O U X k).1 = some Y →
      X ⊆ Y ∧ Y.card ≤ X.card + k ∧ Y ⊆ X ∪ U ∧ PSDon A (U \ Y)
  | 0, X, Y, h => by
    simp only [search] at h
    split_ifs at h with hp
    · cases h; exact ⟨subset_rfl, by simp, Finset.subset_union_left, (hO.1 _).mp hp⟩
  | k + 1, X, Y, h => by
    simp only [search] at h
    split_ifs at h with hp
    · cases h
      exact ⟨subset_rfl, by simp, Finset.subset_union_left, (hO.1 _).mp hp⟩
    · obtain ⟨r, hr, hr1⟩ := firstSome_some _ Y h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have hgr := (greedy_spec hO (lst (U \ X)) (U \ X) (by rw [← hO.1]; simpa using hp)).1
      have hvU : v ∈ U := (Finset.mem_sdiff.mp (hgr (mem_lst.mp hv))).1
      obtain ⟨h1, h2, h3, h4⟩ := search_some hO U k (insert v X) Y hr1
      refine ⟨(Finset.subset_insert v X).trans h1, ?_, ?_, h4⟩
      · have := Finset.card_insert_le v X; omega
      · intro y hy
        rcases Finset.mem_union.mp (h3 hy) with h | h
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact Finset.mem_union_right _ hvU
          · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h

theorem search_complete {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O)
    (U : Finset (Fin n)) : ∀ (k : ℕ) (X Y : Finset (Fin n)), X ⊆ Y → (Y \ X).card ≤ k →
      PSDon A (U \ Y) → (search O U X k).1.isSome
  | 0, X, Y, hXY, hc, hY => by
    have : Y = X := by
      have : Y \ X = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp this) hXY
    subst this
    simp [search, (hO.1 _).mpr hY]
  | k + 1, X, Y, hXY, hc, hY => by
    simp only [search]
    split_ifs with hp
    · simp
    · have hnp : ¬ PSDon A (U \ X) := by rw [← hO.1]; simpa using hp
      obtain ⟨h1, h2, -, -⟩ := greedy_spec hO (lst (U \ X)) (U \ X) hnp
      set W := (greedy O (U \ X) (lst (U \ X))).1
      -- `Y` meets `W`
      obtain ⟨v, hvW, hvY⟩ : ∃ v ∈ W, v ∈ Y := by
        by_contra hno; push Not at hno
        apply h2
        refine PSDon_mono (fun w hw => ?_) hY
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (h1 hw)).1, hno w hw⟩
      have hvX : v ∉ X := (Finset.mem_sdiff.mp (h1 hvW)).2
      apply firstSome_isSome
      refine ⟨search O U (insert v X) k, List.mem_map.mpr ⟨v, mem_lst.mpr hvW, rfl⟩, ?_⟩
      apply search_complete hO U k (insert v X) Y (Finset.insert_subset hvY hXY) _ hY
      have : Y \ insert v X = (Y \ X).erase v := by
        ext w; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvY, hvX⟩)]; omega

/-- `Σ_{j ≤ k} 10^j`. -/
def geo (k : ℕ) : ℕ := ∑ j ∈ range (k + 1), 10 ^ j

theorem search_cost {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O) (hV : VijF)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (he : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (U : Finset (Fin n)) :
    ∀ (k : ℕ) (X : Finset (Fin n)), (search O U X k).2 ≤ (n + 1) * geo k
  | 0, X => by simp [search, geo]
  | k + 1, X => by
    simp only [search]
    split_ifs with hp
    · have : 1 ≤ geo (k + 1) := by
        unfold geo; rw [Finset.sum_range_succ']; simp
      nlinarith
    · have hnp : ¬ PSDon A (U \ X) := by rw [← hO.1]; simpa using hp
      obtain ⟨-, -, hc10, hcn⟩ := greedy_min hO hV hs hd he (U \ X) hnp
      set W := (greedy O (U \ X) (lst (U \ X))).1
      have hsum : (((lst W).map (fun v => search O U (insert v X) k)).map Prod.snd).sum ≤
          10 * ((n + 1) * geo k) := by
        rw [List.map_map]
        have := List.sum_le_card_nsmul ((lst W).map (Prod.snd ∘ fun v => search O U (insert v X) k))
          ((n + 1) * geo k) (by
            intro x hx
            obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
            exact search_cost hO hV hs hd he U k _)
        rw [List.length_map, length_lst, smul_eq_mul] at this
        exact le_trans this (Nat.mul_le_mul_right _ hc10)
      have hgeo : geo (k + 1) = 1 + 10 * geo k := by
        unfold geo
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp [pow_succ, mul_comm, add_comm]
      rw [hgeo]
      nlinarith

/-! ### Iterative deepening -/

/-- Try `search ∅ j`, `j = j₀, j₀+1, …` (at most `fuel` times); fallback `U`. -/
def deep (O : Oracles n) (U : Finset (Fin n)) : ℕ → ℕ → Finset (Fin n) × ℕ
  | _, 0 => (U, 0)
  | j, f + 1 => ((search O U ∅ j).1.getD (deep O U (j + 1) f).1,
      (search O U ∅ j).2 + if (search O U ∅ j).1.isSome then 0 else (deep O U (j + 1) f).2)

/-- The deletion distance of `U`: least `|X|`, `X ⊆ U`, with `A[U \ X] + 2I ⪰ 0`. -/
noncomputable def delDist (A : Fin n → Fin n → ℤ) (U : Finset (Fin n)) : ℕ := by
  classical
  exact Nat.find (⟨U.card, U, subset_rfl, rfl, by simpa using PSDon_empty A⟩ :
    ∃ j, ∃ Y ⊆ U, Y.card = j ∧ PSDon A (U \ Y))

lemma delDist_spec (A : Fin n → Fin n → ℤ) (U : Finset (Fin n)) :
    (∃ Y ⊆ U, Y.card = delDist A U ∧ PSDon A (U \ Y)) ∧
    ∀ Y ⊆ U, PSDon A (U \ Y) → delDist A U ≤ Y.card := by
  classical
  unfold delDist
  refine ⟨Nat.find_spec (⟨U.card, U, subset_rfl, rfl, by simpa using PSDon_empty A⟩ :
    ∃ j, ∃ Y ⊆ U, Y.card = j ∧ PSDon A (U \ Y)), fun Y hY hP => ?_⟩
  convert Nat.find_min' (⟨U.card, U, subset_rfl, rfl, by simpa using PSDon_empty A⟩ :
    ∃ j, ∃ Y ⊆ U, Y.card = j ∧ PSDon A (U \ Y)) ⟨Y, hY, rfl, hP⟩

lemma delDist_le (A : Fin n → Fin n → ℤ) (U : Finset (Fin n)) : delDist A U ≤ U.card :=
  (delDist_spec A U).2 U subset_rfl (by simpa using PSDon_empty A)

/-- `Σ_{i ≤ k} geo i`. -/
def geoS (k : ℕ) : ℕ := ∑ i ∈ range (k + 1), geo i

lemma geo_eq (k : ℕ) : 9 * geo k + 1 = 10 ^ (k + 1) := by
  induction k with
  | zero => simp [geo]
  | succ k ih => unfold geo at *; rw [Finset.sum_range_succ, pow_succ]; omega

lemma geoS_le (k : ℕ) : 81 * geoS k ≤ 10 ^ (k + 2) := by
  have : ∀ k, 81 * geoS k + 9 * (k + 1) + 10 = 10 ^ (k + 2) := by
    intro k
    induction k with
    | zero => simp [geoS, geo]
    | succ k ih =>
      unfold geoS at *
      rw [Finset.sum_range_succ]
      have h1 := geo_eq (k + 1)
      rw [show 10 ^ (k + 1 + 2) = 10 ^ (k + 2) * 10 by ring]
      rw [show k + 1 + 1 = k + 2 by ring] at h1
      generalize 10 ^ (k + 2) = P at *
      omega
  have := this k; omega

theorem deep_spec {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O) (hV : VijF)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (he : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (U : Finset (Fin n)) :
    ∀ (f j : ℕ), j ≤ delDist A U → delDist A U < j + f →
      (deep O U j f).1 ⊆ U ∧ PSDon A (U \ (deep O U j f).1) ∧
      (deep O U j f).1.card ≤ delDist A U ∧
      (deep O U j f).2 ≤ (n + 1) * ∑ i ∈ Finset.Icc j (delDist A U), geo i
  | 0, j, h1, h2 => by omega
  | f + 1, j, h1, h2 => by
    obtain ⟨⟨Y0, hY0U, hY0c, hY0⟩, hmin⟩ := delDist_spec A U
    have hc := search_cost hO hV hs hd he U j ∅
    by_cases hj : j = delDist A U
    · -- success at level `j`
      have hsome := search_complete hO U j ∅ Y0 (Finset.empty_subset _) (by simp [hY0c, hj]) hY0
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨-, hYc, hYU, hYP⟩ := search_some hO U j ∅ Y hY
      simp only [deep, hY, Option.getD_some, Option.isSome_some, if_true, add_zero]
      refine ⟨by simpa using hYU, hYP, by simp at hYc; omega, ?_⟩
      rw [← hj, Finset.Icc_self, Finset.sum_singleton]; exact hc
    · have hlt : j < delDist A U := lt_of_le_of_ne h1 hj
      have hnone : (search O U ∅ j).1 = none := by
        by_contra hne
        obtain ⟨Y, hY⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨-, hYc, hYU, hYP⟩ := search_some hO U j ∅ Y hY
        have := hmin Y (by simpa using hYU) hYP
        simp at hYc; omega
      obtain ⟨r1, r2, r3, r4⟩ := deep_spec hO hV hs hd he U f (j + 1) (by omega) (by omega)
      simp only [deep, hnone, Option.getD_none, Option.isSome_none, Bool.false_eq_true, if_false]
      refine ⟨r1, r2, r3, ?_⟩
      have hsplit : ∑ i ∈ Finset.Icc j (delDist A U), geo i =
          geo j + ∑ i ∈ Finset.Icc (j + 1) (delDist A U), geo i := by
        rw [← Finset.sum_insert (s := Finset.Icc (j + 1) (delDist A U)) (a := j)
          (by simp)]
        congr 1; ext i; simp; omega
      rw [hsplit, mul_add]; omega

/-! ### Fixing the spins on the deletion set -/

/-- The field on `U \ X` after fixing the spins `S` on `X`: `h_i + 2 Σ_{j∈X} A_ij s_j`. -/
def hfield (A : Fin n → Fin n → ℤ) (X S : Finset (Fin n)) (h : Fin n → ℚ) (i : Fin n) : ℚ :=
  h i + 2 * ∑ j ∈ X, (A i j : ℚ) * sg S j

lemma sg_inter (T X : Finset (Fin n)) {i : Fin n} (hi : i ∈ X) : sg (T ∩ X) i = sg T i := by
  simp [sg, hi]

lemma sg_sdiff (T X : Finset (Fin n)) {i : Fin n} (hi : i ∉ X) : sg (T \ X) i = sg T i := by
  simp [sg, hi]

lemma En_split (A : Fin n → Fin n → ℤ) (hs : ∀ i j, A i j = A j i) {U X : Finset (Fin n)}
    (hXU : X ⊆ U) (T : Finset (Fin n)) (h : Fin n → ℚ) :
    En A U T h = En A X (T ∩ X) h + En A (U \ X) (T \ X) (hfield A X (T ∩ X) h) := by
  unfold En hfield
  have hX : ∀ i ∈ X, sg (T ∩ X) i = sg T i := fun i hi => sg_inter T X hi
  have hY : ∀ i ∈ U \ X, sg (T \ X) i = sg T i := fun i hi => sg_sdiff T X (Finset.mem_sdiff.mp hi).2
  have r1 : ∑ i ∈ X, ∑ j ∈ X, (A i j : ℚ) * sg (T ∩ X) i * sg (T ∩ X) j =
      ∑ i ∈ X, ∑ j ∈ X, (A i j : ℚ) * sg T i * sg T j :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hX i hi, hX j hj]
  have r2 : ∑ i ∈ X, h i * sg (T ∩ X) i = ∑ i ∈ X, h i * sg T i :=
    Finset.sum_congr rfl fun i hi => by rw [hX i hi]
  have r3 : ∑ i ∈ U \ X, ∑ j ∈ U \ X, (A i j : ℚ) * sg (T \ X) i * sg (T \ X) j =
      ∑ i ∈ U \ X, ∑ j ∈ U \ X, (A i j : ℚ) * sg T i * sg T j :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hY i hi, hY j hj]
  have r4 : ∑ i ∈ U \ X, (h i + 2 * ∑ j ∈ X, (A i j : ℚ) * sg (T ∩ X) j) * sg (T \ X) i =
      ∑ i ∈ U \ X, (h i + 2 * ∑ j ∈ X, (A i j : ℚ) * sg T j) * sg T i :=
    Finset.sum_congr rfl fun i hi => by
      rw [hY i hi, Finset.sum_congr rfl fun j hj => by rw [hX j hj]]
  rw [r1, r2, r3, r4]
  rw [← Finset.sum_sdiff hXU (f := fun i => ∑ j ∈ U, (A i j : ℚ) * sg T i * sg T j),
    ← Finset.sum_sdiff hXU (f := fun i => h i * sg T i)]
  have e1 : ∀ i, ∑ j ∈ U, (A i j : ℚ) * sg T i * sg T j =
      ∑ j ∈ U \ X, (A i j : ℚ) * sg T i * sg T j + ∑ j ∈ X, (A i j : ℚ) * sg T i * sg T j :=
    fun i => (Finset.sum_sdiff hXU).symm
  simp only [e1, Finset.sum_add_distrib]
  have e2 : ∑ i ∈ X, ∑ j ∈ U \ X, (A i j : ℚ) * sg T i * sg T j =
      ∑ i ∈ U \ X, ∑ j ∈ X, (A i j : ℚ) * sg T i * sg T j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]; ring
  rw [e2]
  have e3 : ∑ i ∈ U \ X, (h i + 2 * ∑ j ∈ X, (A i j : ℚ) * sg T j) * sg T i =
      ∑ i ∈ U \ X, h i * sg T i + 2 * ∑ i ∈ U \ X, ∑ j ∈ X, (A i j : ℚ) * sg T i * sg T j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, add_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [e3]; ring

/-- `min E_{A[U],h} = min_{S ⊆ X} (E_{A[X],h}(S) + min E_{A[U\X], h'(S)})`. -/
theorem minE_split (A : Fin n → Fin n → ℤ) (hs : ∀ i j, A i j = A j i) {U X : Finset (Fin n)}
    (hXU : X ⊆ U) (h : Fin n → ℚ) :
    minE A U h = X.powerset.inf' ⟨∅, Finset.empty_mem_powerset X⟩
      (fun S => En A X S h + minE A (U \ X) (hfield A X S h)) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro S hS
    rw [Finset.mem_powerset] at hS
    obtain ⟨S', hS', hS'eq⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset (U \ X)⟩
      (fun S' => En A (U \ X) S' (hfield A X S h))
    rw [Finset.mem_powerset] at hS'
    have hT : S ∪ S' ∈ U.powerset := Finset.mem_powerset.mpr
      (Finset.union_subset (hS.trans hXU) (hS'.trans Finset.sdiff_subset))
    have h1 : (S ∪ S') ∩ X = S := by
      ext i; constructor
      · intro hi; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
        rcases Finset.mem_union.mp h1 with h | h
        · exact h
        · exact absurd h2 (Finset.mem_sdiff.mp (hS' h)).2
      · intro hi; exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hi, hS hi⟩
    have h2 : (S ∪ S') \ X = S' := by
      ext i; constructor
      · intro hi; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp h1 with h | h
        · exact absurd (hS h) h2
        · exact h
      · intro hi; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hi,
          (Finset.mem_sdiff.mp (hS' hi)).2⟩
    calc minE A U h ≤ En A U (S ∪ S') h := Finset.inf'_le _ hT
      _ = En A X S h + En A (U \ X) S' (hfield A X S h) := by
        rw [En_split A hs hXU, h1, h2]
      _ = En A X S h + minE A (U \ X) (hfield A X S h) := by
        unfold minE; rw [← hS'eq]
  · obtain ⟨T, hT, hTeq⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset U⟩
      (fun T => En A U T h)
    unfold minE at *
    rw [hTeq, En_split A hs hXU]
    refine le_trans (Finset.inf'_le _ (Finset.mem_powerset.mpr (Finset.inter_subset_right (s₁ := T)))) ?_
    apply add_le_add_right
    apply Finset.inf'_le
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hT) subset_rfl)

/-! ### The algorithm of `thm:fpt` -/

/-- **The FPT algorithm.** Find a deletion set `X` by iterative deepening, then minimise over the
`2^{|X|}` colourings of `X`, calling the ADE oracle on `U \ X` with the field `h'`. Returns the
value and the number of oracle calls. -/
def fptAlgo (A : Fin n → Fin n → ℤ) (O : Oracles n) (U : Finset (Fin n)) (h : Fin n → ℚ) :
    ℚ × ℕ :=
  ((deep O U 0 (n + 1)).1.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
      (fun S => En A (deep O U 0 (n + 1)).1 S h +
        O.ade (U \ (deep O U 0 (n + 1)).1) (hfield A (deep O U 0 (n + 1)).1 S h)),
    (deep O U 0 (n + 1)).2 + 2 ^ (deep O U 0 (n + 1)).1.card)

/-- **`thm:fpt` (Theorem B, first part).** Let `A` be a signed graph, `h ∈ ℚⁿ`, `U` a vertex
set and `k = delDist A U` its deletion distance to the class `A + 2I ⪰ 0`. Under Vijayakumar's
theorem (`VijF`, external), with oracles meeting their specification (`OracleSpec`: an exact
PSD test, and the algorithm of Theorem A on PSD instances), `fptAlgo` returns
`min_s E_{A[U],h}(s)` using at most `3 (n+1) 10^k + 2^k` oracle calls; it does not know `k`.
In the cost model of the module docstring this is `(10^k + 2^k) · poly(n, ⟨h⟩)`. -/
theorem fpt_correct_cost {A : Fin n → Fin n → ℤ} {O : Oracles n} (hO : OracleSpec A O)
    (hV : VijF) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (he : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (U : Finset (Fin n)) (h : Fin n → ℚ) :
    (fptAlgo A O U h).1 = minE A U h ∧
    (fptAlgo A O U h).2 ≤ 3 * (n + 1) * 10 ^ delDist A U + 2 ^ delDist A U := by
  have hk := delDist_le A U
  have hUn : U.card ≤ n := by simpa using Finset.card_le_univ U
  obtain ⟨hXU, hXP, hXc, hcost⟩ := deep_spec hO hV hs hd he U (n + 1) 0 (Nat.zero_le _)
    (by omega)
  set X := (deep O U 0 (n + 1)).1
  constructor
  · show X.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
      (fun S => En A X S h + O.ade (U \ X) (hfield A X S h)) = _
    rw [minE_split A hs hXU h]
    congr 1; ext S
    rw [hO.2 _ _ hXP]
  · show (deep O U 0 (n + 1)).2 + 2 ^ X.card ≤ _
    have h1 : ∑ i ∈ Finset.Icc 0 (delDist A U), geo i = geoS (delDist A U) := by
      unfold geoS; congr 1; ext i; simp
    rw [h1] at hcost
    have h2 := geoS_le (delDist A U)
    have h3 : 2 ^ X.card ≤ 2 ^ delDist A U := Nat.pow_le_pow_right (by norm_num) hXc
    have h4 : 81 * geoS (delDist A U) ≤ 100 * 10 ^ delDist A U := by
      rw [pow_add] at h2; linarith
    have h5 : (n + 1) * (81 * geoS (delDist A U)) ≤ (n + 1) * (100 * 10 ^ delDist A U) :=
      Nat.mul_le_mul_left _ h4
    nlinarith

end IsingMinusTwo.Fpt

#print axioms IsingMinusTwo.Fpt.fpt_correct_cost
