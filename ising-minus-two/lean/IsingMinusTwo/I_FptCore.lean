import Mathlib
import IsingMinusTwo.I_Fpt

/-!
# Article I — `lem:fold` and `thm:fptcore` (FPT in the deletion distance of the 2-core)

* `minE_fold1` : `lem:fold` (a degree-≤1 vertex folds into the field of its neighbour).
* `peel_spec` : `peel` computes the 2-core (all remaining degrees `≥ 2`, folded energy equal).
* `compList_spec` : splitting into connected components, `minE` additive (`minE_split`).
* `thm_fptcore` : the algorithm `fptCore` returns `min E` with cost
  `≤ n (3(n+1) 10^{k*} + 2^{k*})`, `k* ≤ k`, under `VijF` and the ADE oracle (= Theorem A, admis).
Not formalised: recovery of the minimiser, bit-length of the numbers.
-/

namespace IsingMinusTwo.FptCore

open Finset IsingMinusTwo.Fpt

variable {n : ℕ}

/-! ### Energies: congruence and independence -/

lemma En_congr_h (A : Fin n → Fin n → ℤ) (U S : Finset (Fin n)) {h h' : Fin n → ℚ}
    (hh : ∀ i ∈ U, h i = h' i) : En A U S h = En A U S h' := by
  unfold En; congr 1; exact Finset.sum_congr rfl fun i hi => by rw [hh i hi]

lemma minE_congr_h (A : Fin n → Fin n → ℤ) (U : Finset (Fin n)) {h h' : Fin n → ℚ}
    (hh : ∀ i ∈ U, h i = h' i) : minE A U h = minE A U h' := by
  unfold minE; congr 1; ext S; exact En_congr_h A U S hh

/-- Two vertex sets with no edges between them. -/
def Sep (A : Fin n → Fin n → ℤ) (P Q : Finset (Fin n)) : Prop := ∀ i ∈ Q, ∀ j ∈ P, A i j = 0

lemma minE_union (A : Fin n → Fin n → ℤ) (hs : ∀ i j, A i j = A j i) {P Q : Finset (Fin n)}
    (hd : Disjoint P Q) (hsep : Sep A P Q) (h : Fin n → ℚ) :
    minE A (P ∪ Q) h = minE A P h + minE A Q h := by
  rw [minE_split A hs (Finset.subset_union_left) h]
  have hQ : (P ∪ Q) \ P = Q := by
    rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint hd.symm
  rw [hQ]
  have : ∀ S, minE A Q (hfield A P S h) = minE A Q h := by
    intro S; apply minE_congr_h
    intro i hi; unfold hfield
    rw [Finset.sum_eq_zero fun j hj => by rw [hsep i hi j hj]; simp]; ring
  simp only [this]
  have key : ∀ c : ℚ, P.powerset.inf' ⟨∅, Finset.empty_mem_powerset P⟩
      (fun S => En A P S h + c) = minE A P h + c := by
    intro c
    apply le_antisymm
    · obtain ⟨S0, hS0, he⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset P⟩
        (fun S => En A P S h)
      unfold minE; rw [he]; exact Finset.inf'_le (fun S => En A P S h + c) hS0
    · apply Finset.le_inf'; intro S hS
      have := Finset.inf'_le (fun S => En A P S h) hS
      unfold minE; linarith
  exact key _

/-! ### Folding a vertex of degree `≤ 1` (`lem:fold`) -/

lemma sg_spin' (S : Finset (Fin n)) (i : Fin n) : sg S i = 1 ∨ sg S i = -1 := by
  unfold sg; split_ifs <;> simp

lemma En_inter (A : Fin n → Fin n → ℤ) (U T : Finset (Fin n)) (h : Fin n → ℚ) :
    En A U T h = En A U (T ∩ U) h := by
  unfold En
  have hX : ∀ i ∈ U, sg (T ∩ U) i = sg T i := fun i hi => sg_inter T U hi
  congr 1
  · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hX i hi, hX j hj]
  · exact Finset.sum_congr rfl fun i hi => by rw [hX i hi]

lemma minE_single (A : Fin n → Fin n → ℤ) (hd : ∀ i, A i i = 0) (v : Fin n) (h : Fin n → ℚ) :
    minE A {v} h = -|h v| := by
  have hE : ∀ S, En A {v} S h = h v * sg S v := by
    intro S; unfold En; simp [hd]
  apply le_antisymm
  · by_cases hh : 0 ≤ h v
    · have := Finset.inf'_le (fun S => En A {v} S h) (Finset.empty_mem_powerset {v})
      unfold minE; refine le_trans this ?_
      rw [hE]; simp [sg, abs_of_nonneg hh]
    · have := Finset.inf'_le (fun S => En A {v} S h) (Finset.mem_powerset_self {v})
      unfold minE; refine le_trans this ?_
      rw [hE]; simp [sg, abs_of_neg (not_le.mp hh)]
  · unfold minE; apply Finset.le_inf'; intro S _
    rw [hE]
    rcases sg_spin' S v with h1 | h1 <;> rw [h1] <;> push_cast <;>
      linarith [neg_abs_le (h v), le_abs_self (h v)]

/-- Folding an isolated vertex. -/
lemma minE_fold0 (A : Fin n → Fin n → ℤ) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    {K' : Finset (Fin n)} {v : Fin n} (hv : v ∉ K') (hrow : ∀ j ∈ K', A v j = 0)
    (h : Fin n → ℚ) : minE A (insert v K') h = minE A K' h + -|h v| := by
  rw [Finset.insert_eq, minE_union A hs (Finset.disjoint_singleton_left.mpr hv)
    (fun i hi j hj => by rw [Finset.mem_singleton.mp hj, hs]; exact hrow i hi),
    minE_single A hd]
  ring

lemma fold_scalar (w hv : ℚ) (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    -(|hv + 2 * w| + |hv - 2 * w|) / 2 + (|hv - 2 * w| - |hv + 2 * w|) / 2 * b ≤
      a * (2 * w * b + hv) := by
  rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> push_cast <;>
    linarith [neg_abs_le (hv + 2 * w), neg_abs_le (hv - 2 * w), le_abs_self (hv + 2 * w),
      le_abs_self (hv - 2 * w)]

lemma fold_scalar_eq (w hv : ℚ) (b : ℤ) (hb : b = 1 ∨ b = -1) :
    ((if 2 * w * b + hv ≤ 0 then 1 else -1 : ℤ) : ℚ) * (2 * w * b + hv) =
      -(|hv + 2 * w| + |hv - 2 * w|) / 2 + (|hv - 2 * w| - |hv + 2 * w|) / 2 * b := by
  rcases hb with rfl | rfl <;> push_cast
  · split_ifs with h
    · rw [abs_of_nonpos (by linarith : hv + 2 * w ≤ 0)]; push_cast; ring
    · rw [abs_of_pos (by linarith : 0 < hv + 2 * w)]; push_cast; ring
  · split_ifs with h
    · rw [abs_of_nonpos (by linarith : hv - 2 * w ≤ 0)]; push_cast; ring
    · rw [abs_of_pos (by linarith : 0 < hv - 2 * w)]; push_cast; ring

/-- The field after folding `v` (neighbour `u`, weight `w = A_vu`). -/
def foldField (A : Fin n → Fin n → ℤ) (h : Fin n → ℚ) (v u : Fin n) : Fin n → ℚ :=
  fun i => if i = u then h i + (|h v - 2 * (A v u : ℚ)| - |h v + 2 * (A v u : ℚ)|) / 2 else h i

/-- The constant after folding `v` into `u`. -/
def foldConst (A : Fin n → Fin n → ℤ) (h : Fin n → ℚ) (v u : Fin n) : ℚ :=
  -(|h v + 2 * (A v u : ℚ)| + |h v - 2 * (A v u : ℚ)|) / 2

lemma sg_spin (S : Finset (Fin n)) (i : Fin n) : sg S i = 1 ∨ sg S i = -1 := by
  unfold sg; split_ifs <;> simp

/-- **`lem:fold`.** Folding a pendant vertex `v` with neighbour `u` into the field. -/
lemma minE_fold1 (A : Fin n → Fin n → ℤ) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    {K' : Finset (Fin n)} {v u : Fin n} (hv : v ∉ K') (hu : u ∈ K')
    (hrow : ∀ j ∈ K', j ≠ u → A v j = 0) (h : Fin n → ℚ) :
    minE A (insert v K') h = minE A K' (foldField A h v u) + foldConst A h v u := by
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  set w : ℚ := ((A v u : ℤ) : ℚ)
  set β : ℚ := (|h v - 2 * w| - |h v + 2 * w|) / 2
  have hE : ∀ T, En A (insert v K') T h = En A K' T h + sg T v * (2 * w * sg T u + h v) := by
    intro T
    unfold En
    rw [Finset.sum_insert hv, Finset.sum_insert hv, Finset.sum_insert hv]
    simp only [Finset.sum_insert hv, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single u (fun j hj hju => by rw [hrow j hj hju]; simp) (fun h => absurd hu h)]
    rw [Finset.sum_eq_single u (fun j hj hju => by rw [hs, hrow j hj hju]; simp)
      (fun h => absurd hu h)]
    rw [hd v, hs u v]
    push_cast; ring
  have hF : ∀ T, En A K' T (foldField A h v u) = En A K' T h + β * sg T u := by
    intro T
    unfold En foldField
    have : ∑ i ∈ K', (if i = u then h i + β else h i) * sg T i =
        ∑ i ∈ K', h i * sg T i + β * sg T u := by
      rw [Finset.sum_congr rfl fun i _ => (show (if i = u then h i + β else h i) * sg T i =
        h i * sg T i + (if i = u then β * sg T i else 0) by split_ifs <;> ring),
        Finset.sum_add_distrib, Finset.sum_ite_eq' K' u, if_pos hu]
    rw [this]; ring
  apply le_antisymm
  · obtain ⟨T', hT', hT'eq⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset K'⟩
      (fun S => En A K' S (foldField A h v u))
    rw [Finset.mem_powerset] at hT'
    set a : ℤ := if 2 * w * sg T' u + h v ≤ 0 then 1 else -1
    set T := if 2 * w * sg T' u + h v ≤ 0 then insert v T' else T'
    have hTsub : T ∈ (insert v K').powerset := by
      rw [Finset.mem_powerset]
      by_cases hc : 2 * w * sg T' u + h v ≤ 0
      · simp only [T, if_pos hc]; exact Finset.insert_subset_insert v hT'
      · simp only [T, if_neg hc]; exact hT'.trans (Finset.subset_insert v K')
    have hTv : sg T v = a := by
      by_cases hc : 2 * w * sg T' u + h v ≤ 0
      · have hT : T = insert v T' := if_pos hc
        have ha : a = 1 := if_pos hc
        rw [hT, ha]; simp [sg]
      · have hT : T = T' := if_neg hc
        have ha : a = -1 := if_neg hc
        have hvT : v ∉ T' := fun h => hv (hT' h)
        rw [hT, ha]; simp [sg, hvT]
    have hTi : ∀ i, i ≠ v → sg T i = sg T' i := by
      intro i hi
      by_cases hc : 2 * w * sg T' u + h v ≤ 0
      · have hT : T = insert v T' := if_pos hc
        rw [hT]; simp [sg, hi]
      · have hT : T = T' := if_neg hc
        rw [hT]
    have hK : En A K' T h = En A K' T' h := by
      unfold En
      congr 1
      · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
          rw [hTi i (fun e => hv (e ▸ hi)), hTi j (fun e => hv (e ▸ hj))]
      · exact Finset.sum_congr rfl fun i hi => by rw [hTi i (fun e => hv (e ▸ hi))]
    calc minE A (insert v K') h ≤ En A (insert v K') T h := Finset.inf'_le _ hTsub
      _ = En A K' T' h + a * (2 * w * sg T' u + h v) := by
        rw [hE, hK, hTv, hTi u huv]
      _ = En A K' T' (foldField A h v u) + foldConst A h v u := by
        rw [hF, fold_scalar_eq w (h v) (sg T' u) (sg_spin T' u)]; unfold foldConst; ring
      _ = minE A K' (foldField A h v u) + foldConst A h v u := by
        unfold minE; rw [hT'eq]
  · obtain ⟨T, hT, hTeq⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset _⟩
      (fun S => En A (insert v K') S h)
    have h1 := fold_scalar w (h v) (sg T v) (sg T u) (sg_spin T v) (sg_spin T u)
    have h2 : minE A K' (foldField A h v u) ≤ En A K' T (foldField A h v u) := by
      rw [En_inter]; exact Finset.inf'_le _ (Finset.mem_powerset.mpr Finset.inter_subset_right)
    have h3 : minE A (insert v K') h = En A (insert v K') T h := by unfold minE; rw [hTeq]
    rw [h3, hE]
    rw [hF] at h2
    unfold foldConst
    have hw : w = ((A v u : ℤ) : ℚ) := rfl
    have hβ : β = (|h v - 2 * w| - |h v + 2 * w|) / 2 := rfl
    rw [← hw]; rw [← hβ] at h1
    linarith

/-! ### Peeling to the 2-core -/

/-- Degree of `v` inside `K` (number of `w ∈ K`, `w ≠ v`, with `A_vw ≠ 0`). -/
def deg (A : Fin n → Fin n → ℤ) (K : Finset (Fin n)) (v : Fin n) : ℕ :=
  (K.filter fun w => w ≠ v ∧ A v w ≠ 0).card

lemma deg_mono (A : Fin n → Fin n → ℤ) {S K : Finset (Fin n)} (h : S ⊆ K) (v : Fin n) :
    deg A S v ≤ deg A K v := Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- One folding step at `v` (`lem:fold`; isolated vertices contribute `-|h_v|`). -/
def foldStep (A : Fin n → Fin n → ℤ) (K : Finset (Fin n)) (h : Fin n → ℚ) (v : Fin n) :
    Finset (Fin n) × (Fin n → ℚ) × ℚ :=
  match (lst (K.erase v)).find? (fun w => A v w ≠ 0) with
  | none => (K.erase v, h, -|h v|)
  | some u => (K.erase v, foldField A h v u, foldConst A h v u)

lemma foldStep_spec (A : Fin n → Fin n → ℤ) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (K : Finset (Fin n)) (h : Fin n → ℚ) (v : Fin n) (hv : v ∈ K) (hdeg : deg A K v ≤ 1) :
    (foldStep A K h v).1 = K.erase v ∧
    minE A K h = minE A (foldStep A K h v).1 (foldStep A K h v).2.1 + (foldStep A K h v).2.2 := by
  have hK : K = insert v (K.erase v) := (Finset.insert_erase hv).symm
  unfold foldStep
  split
  · rename_i hnone
    refine ⟨rfl, ?_⟩
    have hrow : ∀ j ∈ K.erase v, A v j = 0 := by
      intro j hj
      have := List.find?_eq_none.mp hnone j (mem_lst.mpr hj)
      simpa using this
    conv_lhs => rw [hK]
    exact minE_fold0 A hs hd (Finset.notMem_erase v K) hrow h
  · rename_i u hu
    refine ⟨rfl, ?_⟩
    have huK := mem_lst.mp (List.mem_of_find?_eq_some hu)
    have hAu : A v u ≠ 0 := by simpa using List.find?_some hu
    have hrow : ∀ j ∈ K.erase v, j ≠ u → A v j = 0 := by
      intro j hj hju
      by_contra hne
      have hsub : ({u, j} : Finset (Fin n)) ⊆ K.filter fun w => w ≠ v ∧ A v w ≠ 0 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase huK, Finset.ne_of_mem_erase huK, hAu⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj, hne⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hju)] at this
      unfold deg at hdeg; omega
    conv_lhs => rw [hK]
    exact minE_fold1 A hs hd (Finset.notMem_erase v K) huK hrow h

/-- Fold vertices of degree `≤ 1` until none is left (at most `fuel` steps). Returns the
remaining set (the 2-core), the new field and the accumulated constant. -/
def peel (A : Fin n → Fin n → ℤ) : ℕ → Finset (Fin n) → (Fin n → ℚ) →
    Finset (Fin n) × (Fin n → ℚ) × ℚ
  | 0, K, h => (K, h, 0)
  | f + 1, K, h =>
    match (lst K).find? (fun v => decide (deg A K v ≤ 1)) with
    | none => (K, h, 0)
    | some v =>
      ((peel A f (foldStep A K h v).1 (foldStep A K h v).2.1).1,
       (peel A f (foldStep A K h v).1 (foldStep A K h v).2.1).2.1,
       (foldStep A K h v).2.2 + (peel A f (foldStep A K h v).1 (foldStep A K h v).2.1).2.2)

/-- Correctness of peeling and the characterisation of the result as the 2-core: it is a
subset of `K` in which every vertex has degree `≥ 2`, and it contains every subset of `K` with
that property (so it is the largest one). -/
theorem peel_spec (A : Fin n → Fin n → ℤ) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) :
    ∀ (f : ℕ) (K : Finset (Fin n)) (h : Fin n → ℚ), K.card ≤ f →
      minE A K h = minE A (peel A f K h).1 (peel A f K h).2.1 + (peel A f K h).2.2 ∧
      (peel A f K h).1 ⊆ K ∧ (∀ v ∈ (peel A f K h).1, 2 ≤ deg A (peel A f K h).1 v) ∧
      (∀ S ⊆ K, (∀ v ∈ S, 2 ≤ deg A S v) → S ⊆ (peel A f K h).1)
  | 0, K, h, hK => by
    have : K = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    simp [peel]
  | f + 1, K, h, hK => by
    simp only [peel]
    split
    · rename_i hnone
      have hall : ∀ v ∈ K, 2 ≤ deg A K v := by
        intro v hv
        have := List.find?_eq_none.mp hnone v (mem_lst.mpr hv)
        simp at this; omega
      exact ⟨by simp, subset_rfl, hall, fun S hS _ => hS⟩
    · rename_i v hv
      have hvK : v ∈ K := mem_lst.mp (List.mem_of_find?_eq_some hv)
      have hdeg : deg A K v ≤ 1 := by simpa using List.find?_some hv
      obtain ⟨h1, h2⟩ := foldStep_spec A hs hd K h v hvK hdeg
      have hc : (foldStep A K h v).1.card ≤ f := by
        rw [h1, Finset.card_erase_of_mem hvK]; omega
      obtain ⟨r1, r2, r3, r4⟩ := peel_spec A hs hd f _ _ hc
      refine ⟨by rw [h2, r1]; ring, r2.trans (h1 ▸ Finset.erase_subset v K), r3, ?_⟩
      intro S hS hSdeg
      apply r4 S _ hSdeg
      rw [h1]
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hS hx⟩
      rintro rfl
      have := hSdeg x hx
      have := deg_mono A hS x
      omega

/-! ### Connected components -/

/-- Adjacency inside `K`. -/
def Adj (A : Fin n → Fin n → ℤ) (K : Finset (Fin n)) (a b : Fin n) : Prop :=
  a ∈ K ∧ b ∈ K ∧ A a b ≠ 0

/-- Neighbours in `K` of the set `S`. -/
def nbr (A : Fin n → Fin n → ℤ) (K S : Finset (Fin n)) : Finset (Fin n) :=
  K.filter fun w => ∃ u ∈ S, A u w ≠ 0

/-- Breadth-first closure. -/
def cl (A : Fin n → Fin n → ℤ) (K S : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => S
  | m + 1 => cl A K S m ∪ nbr A K (cl A K S m)

/-- The connected component of `v` in `K` (computed by `n` rounds of closure). -/
def comp (A : Fin n → Fin n → ℤ) (K : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  cl A K {v} n

lemma cl_mono (A : Fin n → Fin n → ℤ) (K S : Finset (Fin n)) (m : ℕ) :
    cl A K S m ⊆ cl A K S (m + 1) := Finset.subset_union_left

lemma cl_sub (A : Fin n → Fin n → ℤ) (K S : Finset (Fin n)) (hS : S ⊆ K) :
    ∀ m, cl A K S m ⊆ K
  | 0 => hS
  | m + 1 => Finset.union_subset (cl_sub A K S hS m) (Finset.filter_subset _ _)

lemma cl_stable (A : Fin n → Fin n → ℤ) (K S : Finset (Fin n)) {m : ℕ}
    (h : cl A K S m = cl A K S (m + 1)) : ∀ d, cl A K S (m + d) = cl A K S m
  | 0 => rfl
  | d + 1 => by
    have ih := cl_stable A K S h d
    show cl A K S (m + d) ∪ nbr A K (cl A K S (m + d)) = cl A K S m
    rw [ih]; exact h.symm

lemma cl_card (A : Fin n → Fin n → ℤ) (K S : Finset (Fin n)) (hS : S.Nonempty) :
    ∀ m, cl A K S m = cl A K S (m + 1) ∨ m + 1 ≤ (cl A K S m).card
  | 0 => Or.inr (by show 1 ≤ S.card; exact Finset.card_pos.mpr hS)
  | m + 1 => by
    by_cases hst : cl A K S (m + 1) = cl A K S (m + 1 + 1)
    · exact Or.inl hst
    · right
      rcases cl_card A K S hS m with h | h
      · exfalso; apply hst
        have := cl_stable A K S h 2
        have h1 := cl_stable A K S h 1
        rw [show m + 2 = m + 1 + 1 by ring] at this
        rw [this, h1]
      · have hss : cl A K S m ⊂ cl A K S (m + 1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨cl_mono A K S m, ?_⟩
          intro heq; apply hst
          have := cl_stable A K S heq 2
          have h1 := cl_stable A K S heq 1
          rw [show m + 2 = m + 1 + 1 by ring] at this
          rw [this, h1]
        have := Finset.card_lt_card hss; omega

lemma cl_fix (A : Fin n → Fin n → ℤ) (K S : Finset (Fin n)) (hS : S.Nonempty) :
    cl A K S n = cl A K S (n + 1) := by
  rcases cl_card A K S hS n with h | h
  · exact h
  · have := Finset.card_le_univ (cl A K S n); simp at this; omega

variable (A : Fin n → Fin n → ℤ) (K : Finset (Fin n))

lemma mem_comp_self (v : Fin n) : v ∈ comp A K v := by
  unfold comp
  have : ∀ m, v ∈ cl A K {v} m := by
    intro m; induction m with
    | zero => simp [cl]
    | succ m ih => exact cl_mono A K {v} m ih
  exact this n

lemma comp_sub {v : Fin n} (hv : v ∈ K) : comp A K v ⊆ K :=
  cl_sub A K {v} (by simpa using hv) n

/-- Components are closed: no edge of `K` leaves them. -/
lemma comp_closed {v : Fin n} {x y : Fin n} (hx : x ∈ comp A K v) (hy : y ∈ K)
    (hxy : A x y ≠ 0) : y ∈ comp A K v := by
  unfold comp at *
  rw [cl_fix A K {v} (by simp)]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, x, hx, hxy⟩)

/-- Components are connected: every vertex is reachable from `v` inside `K`. -/
lemma comp_reach {v : Fin n} (hv : v ∈ K) {x : Fin n} (hx : x ∈ comp A K v) :
    Relation.ReflTransGen (Adj A K) v x := by
  unfold comp at hx
  have : ∀ m, ∀ x ∈ cl A K {v} m, Relation.ReflTransGen (Adj A K) v x := by
    intro m
    induction m with
    | zero => intro x hx; simp [cl] at hx; subst hx; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ih x hx
      · obtain ⟨hxK, u, hu, hux⟩ := Finset.mem_filter.mp hx
        exact Relation.ReflTransGen.tail (ih u hu)
          ⟨cl_sub A K {v} (by simpa using hv) m hu, hxK, hux⟩
  exact this n x hx

/-- `comp A K v` is exactly the set of vertices reachable from `v` inside `K`. -/
theorem mem_comp_iff (hs : ∀ i j, A i j = A j i) {v : Fin n} (hv : v ∈ K) (x : Fin n) :
    x ∈ comp A K v ↔ Relation.ReflTransGen (Adj A K) v x := by
  refine ⟨comp_reach A K hv, fun h => ?_⟩
  induction h with
  | refl => exact mem_comp_self A K v
  | tail _ hbc ih => exact comp_closed A K ih hbc.2.1 hbc.2.2

lemma rtg_symm {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

lemma comp_eq_of_mem (hs : ∀ i j, A i j = A j i) {v w : Fin n} (hv : v ∈ K) (hw : w ∈ comp A K v) :
    comp A K w = comp A K v := by
  have hwK : w ∈ K := comp_sub A K hv hw
  have hsymm : ∀ a b, Adj A K a b → Adj A K b a := fun a b h => ⟨h.2.1, h.1, by rw [hs]; exact h.2.2⟩
  ext x
  rw [mem_comp_iff A K hs hwK, mem_comp_iff A K hs hv]
  have hvw := (mem_comp_iff A K hs hv w).mp hw
  constructor
  · intro h; exact hvw.trans h
  · intro h
    have hwv : Relation.ReflTransGen (Adj A K) w v := rtg_symm hsymm hvw
    exact hwv.trans h

/-! ### Splitting into components -/

/-- The list of components of `K` meeting `R`. -/
def compList : ℕ → Finset (Fin n) → List (Finset (Fin n))
  | 0, _ => []
  | f + 1, R => match (lst R).head? with
    | none => []
    | some v => comp A K v :: compList f (R \ comp A K v)

lemma minE_empty (h : Fin n → ℚ) : minE A ∅ h = 0 := by
  unfold minE En; simp

theorem compList_spec (hs : ∀ i j, A i j = A j i) (h : Fin n → ℚ) :
    ∀ (f : ℕ) (R : Finset (Fin n)), R ⊆ K → (∀ v ∈ R, comp A K v ⊆ R) → R.card ≤ f →
      (∀ C ∈ compList A K f R, ∃ v ∈ R, C = comp A K v) ∧
      minE A R h = ((compList A K f R).map fun C => minE A C h).sum ∧
      (compList A K f R).length ≤ R.card
  | 0, R, _, _, hc => by
    have : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp [compList, minE_empty]
  | f + 1, R, hRK, hcl, hc => by
    simp only [compList]
    split
    · rename_i hnone
      have : R = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have : (lst R) ≠ [] := List.ne_nil_of_mem (mem_lst.mpr hx)
        rw [List.head?_eq_none_iff] at hnone; exact this hnone
      subst this; simp [minE_empty]
    · rename_i v hv
      have hvR : v ∈ R := mem_lst.mp (List.mem_of_mem_head? hv)
      have hvK : v ∈ K := hRK hvR
      set C := comp A K v
      have hCR : C ⊆ R := hcl v hvR
      have hR' : R \ C ⊆ K := Finset.sdiff_subset.trans hRK
      have hcl' : ∀ w ∈ R \ C, comp A K w ⊆ R \ C := by
        intro w hw x hx
        obtain ⟨hwR, hwC⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨hcl w hwR hx, fun hxC => hwC ?_⟩
        have e1 := comp_eq_of_mem A K hs (hRK hwR) hx
        have e2 := comp_eq_of_mem A K hs hvK hxC
        show w ∈ comp A K v
        rw [← e2, e1]; exact mem_comp_self A K w
      have hc' : (R \ C).card ≤ f := by
        have := Finset.card_lt_card (Finset.sdiff_ssubset hCR ⟨v, mem_comp_self A K v⟩)
        omega
      obtain ⟨i1, i2, i3⟩ := compList_spec hs h f (R \ C) hR' hcl' hc'
      refine ⟨?_, ?_, ?_⟩
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD
        · exact ⟨v, hvR, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := i1 D hD; exact ⟨w, (Finset.mem_sdiff.mp hw).1, rfl⟩
      · have hsep : Sep A C (R \ C) := by
          intro i hi j hj
          by_contra hne
          exact (Finset.mem_sdiff.mp hi).2
            (comp_closed A K hj (hRK (Finset.mem_sdiff.mp hi).1) (by rw [hs]; exact hne))
        rw [List.map_cons, List.sum_cons, ← i2, ← minE_union A hs Finset.disjoint_sdiff hsep,
          Finset.union_sdiff_of_subset hCR]
      · rw [List.length_cons]
        have := Finset.card_lt_card (Finset.sdiff_ssubset hCR ⟨v, mem_comp_self A K v⟩)
        omega

/-! ### `thm:fptcore` -/

omit K in
lemma delDist_mono {C U : Finset (Fin n)} (hCU : C ⊆ U) : delDist A C ≤ delDist A U := by
  obtain ⟨⟨Y, hYU, hYc, hYP⟩, -⟩ := delDist_spec A U
  have := (delDist_spec A C).2 (Y ∩ C) Finset.inter_subset_right
    (PSDon_mono (fun x hx => by
      obtain ⟨hxC, hxY⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hCU hxC, fun h => hxY (Finset.mem_inter.mpr ⟨h, hxC⟩)⟩) hYP)
  have h2 := Finset.card_le_card (Finset.inter_subset_left (s₁ := Y) (s₂ := C))
  omega

/-- Maximum of a list of naturals. -/
def lmax (l : List ℕ) : ℕ := l.foldr max 0

lemma le_lmax {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ lmax l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

omit K in
/-- **The algorithm of `thm:fptcore`.** Peel vertices of degree `≤ 1` into the field
(`lem:fold`), split the 2-core into connected components, run `fptAlgo` on each component and
add up. Returns the value and the number of oracle calls. -/
def fptCore (O : Oracles n) (h : Fin n → ℚ) : ℚ × ℕ :=
  ((peel A n Finset.univ h).2.2 +
    ((compList A (peel A n Finset.univ h).1 n (peel A n Finset.univ h).1).map
      fun C => (fptAlgo A O C (peel A n Finset.univ h).2.1).1).sum,
   ((compList A (peel A n Finset.univ h).1 n (peel A n Finset.univ h).1).map
      fun C => (fptAlgo A O C (peel A n Finset.univ h).2.1).2).sum)

omit K in
/-- **`thm:fptcore` (Theorem B, second part).** Let `A` be a signed graph and `h ∈ ℚⁿ`. Let
`K` be the set left by `peel` — it is the 2-core: every vertex of `K` has degree `≥ 2` in `K`,
and `K` contains every vertex set with this property — and let `comps` be the list of its
connected components (each is `comp A K v`, the set of vertices reachable from `v` inside `K`,
see `mem_comp_iff`). Let `k* = max_i delDist A C_i`. Then (under `VijF` and the oracle
specification) `fptCore` returns `min_s E_{A,h}(s)` with at most
`n · (3 (n+1) 10^{k*} + 2^{k*})` oracle calls, without knowing `k*`; moreover `k* ≤ k`, the
deletion distance of `A`. -/
theorem thm_fptcore {O : Oracles n} (hO : OracleSpec A O) (hV : VijF) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (he : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (h : Fin n → ℚ) :
    let K := (peel A n Finset.univ h).1
    let comps := compList A K n K
    let kstar := lmax (comps.map (delDist A))
    (∀ v ∈ K, 2 ≤ deg A K v) ∧ (∀ S : Finset (Fin n), (∀ v ∈ S, 2 ≤ deg A S v) → S ⊆ K) ∧
    (∀ C ∈ comps, ∃ v ∈ K, C = comp A K v) ∧
    (fptCore A O h).1 = minE A Finset.univ h ∧
    (fptCore A O h).2 ≤ n * (3 * (n + 1) * 10 ^ kstar + 2 ^ kstar) ∧
    kstar ≤ delDist A Finset.univ := by
  intro K comps kstar
  obtain ⟨p1, p2, p3, p4⟩ := peel_spec A hs hd n Finset.univ h (by simp)
  have hKK : ∀ v ∈ K, comp A K v ⊆ K := fun v hv => comp_sub A K hv
  obtain ⟨c1, c2, c3⟩ := compList_spec A K hs (peel A n Finset.univ h).2.1 n K subset_rfl hKK
    (by simpa using Finset.card_le_univ K)
  refine ⟨p3, fun S hS => p4 S (Finset.subset_univ S) hS, c1, ?_, ?_, ?_⟩
  · show _ + _ = _
    rw [p1, c2]
    have : ∀ C ∈ comps, (fptAlgo A O C (peel A n Finset.univ h).2.1).1 =
        minE A C (peel A n Finset.univ h).2.1 := fun C _ =>
      (fpt_correct_cost hO hV hs hd he C _).1
    rw [List.map_congr_left this]; ring
  · show (comps.map fun C => (fptAlgo A O C (peel A n Finset.univ h).2.1).2).sum ≤ _
    have hb : ∀ x ∈ comps.map (fun C => (fptAlgo A O C (peel A n Finset.univ h).2.1).2),
        x ≤ 3 * (n + 1) * 10 ^ kstar + 2 ^ kstar := by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
      have h1 := (fpt_correct_cost hO hV hs hd he C (peel A n Finset.univ h).2.1).2
      have h2 : delDist A C ≤ kstar := le_lmax (List.mem_map.mpr ⟨C, hC, rfl⟩)
      have h3 : 10 ^ delDist A C ≤ 10 ^ kstar := Nat.pow_le_pow_right (by norm_num) h2
      have h4 : 2 ^ delDist A C ≤ 2 ^ kstar := Nat.pow_le_pow_right (by norm_num) h2
      have h5 : 3 * (n + 1) * 10 ^ delDist A C ≤ 3 * (n + 1) * 10 ^ kstar :=
        Nat.mul_le_mul_left _ h3
      omega
    have := List.sum_le_card_nsmul _ _ hb
    rw [List.length_map, smul_eq_mul] at this
    have hl : comps.length ≤ n := le_trans c3 (by simpa using Finset.card_le_univ K)
    exact le_trans this (Nat.mul_le_mul_right _ hl)
  · show lmax _ ≤ _
    have : ∀ x ∈ comps.map (delDist A), x ≤ delDist A Finset.univ := by
      intro x hx
      obtain ⟨C, -, rfl⟩ := List.mem_map.mp hx
      exact delDist_mono A (Finset.subset_univ C)
    generalize comps.map (delDist A) = l at this
    induction l with
    | nil => simp [lmax]
    | cons a l ih =>
      simp only [lmax, List.foldr_cons] at ih ⊢
      exact max_le (this a (List.mem_cons_self ..))
        (ih fun x hx => this x (List.mem_cons_of_mem _ hx))

end IsingMinusTwo.FptCore

#print axioms IsingMinusTwo.FptCore.thm_fptcore

#print axioms IsingMinusTwo.FptCore.minE_fold1
#print axioms IsingMinusTwo.FptCore.peel_spec
