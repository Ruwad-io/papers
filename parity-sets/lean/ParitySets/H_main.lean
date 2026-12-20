import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ParitySets
namespace Fs

variable {α : Type*} [DecidableEq α]

/-- `A` is (the `F_2` adjacency function of) a simple graph on the ambient type. -/
structure IsGraph (A : α → α → ZMod 2) : Prop where
  symm : ∀ u v, A u v = A v u
  diag : ∀ v, A v v = 0

/-- `|N(v) ∩ T| mod 2`. -/
def sdeg (A : α → α → ZMod 2) (T : Finset α) (v : α) : ZMod 2 := ∑ u ∈ T, A v u

/-- `T` is `ℓ`-admissible. -/
def adm (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (T : Finset α) : Prop := ∀ v ∈ T, sdeg A T v = ℓ v

instance (A : α → α → ZMod 2) (ℓ : α → ZMod 2) : DecidablePred (adm A ℓ) :=
  fun T => by unfold adm; infer_instance

/-- `S_ℓ(G[S])`. -/
def Sol (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) : Finset (Finset α) :=
  S.powerset.filter (adm A ℓ)

/-- `N_ℓ(G[S])`. -/
def NS (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) : ℕ := (Sol A ℓ S).card

/-- no isolated vertex in `G[S]`. -/
def NoIso (A : α → α → ZMod 2) (S : Finset α) : Prop := ∀ v ∈ S, ∃ u ∈ S, A v u ≠ 0

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sdeg_insert (A : α → α → ZMod 2) (T : Finset α) (i v : α) (hi : i ∉ T) :
    sdeg A (insert i T) v = sdeg A T v + A v i := by
  rw [sdeg, sum_insert hi, add_comm]; rfl

lemma sdeg_erase (A : α → α → ZMod 2) (T : Finset α) (i v : α) (hi : i ∈ T) :
    sdeg A T v = sdeg A (T.erase i) v + A v i := by
  conv_lhs => rw [← insert_erase hi]
  exact sdeg_insert A _ i v (notMem_erase i T)

lemma sdeg_erase_self (A : α → α → ZMod 2) (hA : IsGraph A) (T : Finset α) (i : α) :
    sdeg A (T.erase i) i = sdeg A T i := by
  by_cases hi : i ∈ T
  · rw [sdeg_erase A T i i hi, hA.diag, add_zero]
  · rw [erase_eq_of_notMem hi]

/-- Generic lifting lemma: eliminating the coordinate `i`. -/
lemma card_lift (S : Finset α) (i : α) (hi : i ∈ S) (P Q f : Finset α → Prop) [DecidablePred P]
    [DecidablePred Q] [DecidablePred f]
    (h : ∀ T ⊆ S, P T ↔ (Q (T.erase i) ∧ (i ∈ T ↔ f (T.erase i)))) :
    (S.powerset.filter P).card = ((S.erase i).powerset.filter Q).card := by
  refine card_nbij' (fun T => T.erase i) (fun T => if f T then insert i T else T) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT ⊢
    exact ⟨erase_subset_erase i hT.1, ((h T hT.1).1 hT.2).1⟩
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT ⊢
    obtain ⟨hTS, hQ⟩ := hT
    have hiT : i ∉ T := fun h' => by simpa using hTS h'
    have hTS' : T ⊆ S := hTS.trans (erase_subset _ _)
    split_ifs with hf
    · refine ⟨insert_subset hi hTS', (h _ (insert_subset hi hTS')).2 ?_⟩
      rw [erase_insert hiT]; exact ⟨hQ, by simp [hf]⟩
    · refine ⟨hTS', (h _ hTS').2 ?_⟩
      rw [erase_eq_of_notMem hiT]; exact ⟨hQ, by simp [hiT, hf]⟩
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT
    have hh := ((h T hT.1).1 hT.2).2
    simp only
    split_ifs with hf
    · exact insert_erase (hh.2 hf)
    · exact erase_eq_of_notMem (fun h' => hf (hh.1 h'))
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT
    have hiT : i ∉ T := fun h' => by simpa using hT.1 h'
    simp only
    split_ifs
    · exact erase_insert hiT
    · exact erase_eq_of_notMem hiT

/-! ## `eq:twoN` -/

/-- condition `X : x_i = 0`. -/
def CX (i : α) (T : Finset α) : Prop := i ∉ T
/-- condition `Y : y_i = 0`. -/
def CY (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (i : α) (T : Finset α) : Prop := sdeg A T i = ℓ i
/-- condition `D : x_i + y_i = 1`. -/
def CD (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (i : α) (T : Finset α) : Prop :=
  (i ∈ T ↔ sdeg A T i = ℓ i)

instance (i : α) : DecidablePred (CX (α := α) i) := fun T => by unfold CX; infer_instance
instance (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (i : α) : DecidablePred (CY A ℓ i) :=
  fun T => by unfold CY; infer_instance
instance (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (i : α) : DecidablePred (CD A ℓ i) :=
  fun T => by unfold CD; infer_instance

/-- `eq:twoN`. -/
theorem twoN (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) (i : α) :
    2 * NS A ℓ S = ((Sol A ℓ S).filter (CX i)).card + ((Sol A ℓ S).filter (CY A ℓ i)).card
      + ((Sol A ℓ S).filter (CD A ℓ i)).card := by
  classical
  simp only [card_filter, ← sum_add_distrib]
  rw [NS, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  simp only [Sol, mem_filter, adm] at hT
  have hadm := hT.2 i
  unfold CX CY CD
  by_cases hiT : i ∈ T
  · simp [hiT, hadm hiT]
  · by_cases hy : sdeg A T i = ℓ i <;> simp [hiT, hy]

/-! ## Branch `X` -/

theorem branchX (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) (i : α) (hi : i ∈ S) :
    ((Sol A ℓ S).filter (CX i)).card = NS A ℓ (S.erase i) := by
  classical
  rw [Sol, filter_filter, NS, Sol]
  refine card_lift S i hi _ _ (fun _ => False) fun T _ => ?_
  unfold CX
  by_cases hiT : i ∈ T
  · simp [hiT]
  · simp only [hiT, not_false_eq_true, and_true, iff_false, erase_eq_of_notMem hiT]

/-! ## Branch `D` (local complement at `i`, then delete `i`) -/

/-- `G*i - i`, as a function on the ambient type. -/
def lcA (A : α → α → ZMod 2) (i : α) : α → α → ZMod 2 :=
  fun u v => if u = v then 0 else A u v + A i u * A i v

/-- `ℓ_D = ℓ + ℓ_i a`. -/
def lcL (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (i : α) : α → ZMod 2 := fun v => ℓ v + ℓ i * A i v

lemma lcA_isGraph (A : α → α → ZMod 2) (hA : IsGraph A) (i : α) : IsGraph (lcA A i) where
  symm u v := by
    unfold lcA
    by_cases h : u = v
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), hA.symm u v, mul_comm]
  diag v := by simp [lcA]

lemma sdeg_lcA (A : α → α → ZMod 2) (hA : IsGraph A) (i : α) (T : Finset α) (k : α) (hk : k ∈ T) :
    sdeg (lcA A i) T k = sdeg A T k + A i k * sdeg A T i + A i k := by
  unfold sdeg lcA
  rw [← add_sum_erase T _ hk, ← add_sum_erase T (fun u => A k u) hk,
    ← add_sum_erase T (fun u => A i u) hk]
  simp only [if_true, hA.diag, zero_add]
  have e : ∑ x ∈ T.erase k, (if k = x then (0 : ZMod 2) else A k x + A i k * A i x)
      = ∑ x ∈ T.erase k, (A k x + A i k * A i x) :=
    sum_congr rfl fun x hx => if_neg (Ne.symm (ne_of_mem_erase hx))
  rw [e, sum_add_distrib, ← mul_sum, mul_add]
  have : A i k * A i k = A i k := by rcases zmod2_cases (A i k) with h | h <;> rw [h] <;> decide
  rw [this]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]; ring

lemma ite_zmod2 (z w : ZMod 2) : (if z = w then (1 : ZMod 2) else 0) = 1 + z + w := by
  fin_cases z <;> fin_cases w <;> decide

lemma zD1 (s a l : ZMod 2) : s + a * l + a = s + a + l * a := by revert s a l; decide
lemma zD2 (s a t l : ZMod 2) (h : t ≠ l) : s + a * t + a = s + l * a := by revert s a t l; decide
lemma zD3 (s a l m : ZMod 2) (h : s + a * l + a = m + l * a) : s + a = m := by
  revert s a l m; decide
lemma zD4 (s a t l m : ZMod 2) (h : t ≠ l) (h' : s + a * t + a = m + l * a) : s = m := by
  revert s a t l m; decide

theorem branchD (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (i : α)
    (hi : i ∈ S) :
    ((Sol A ℓ S).filter (CD A ℓ i)).card = NS (lcA A i) (lcL A ℓ i) (S.erase i) := by
  classical
  rw [Sol, filter_filter, NS, Sol]
  refine card_lift S i hi _ _ (fun T => sdeg A T i = ℓ i) fun T _ => ?_
  unfold CD
  rw [sdeg_erase_self A hA T i]
  constructor
  · rintro ⟨had, hd⟩
    refine ⟨fun k hk => ?_, hd⟩
    have hki : k ≠ i := ne_of_mem_erase hk
    have hkT : k ∈ T := mem_of_mem_erase hk
    have e1 := had k hkT
    rw [sdeg_lcA A hA i _ k hk, sdeg_erase_self A hA T i]
    unfold lcL
    by_cases hiT : i ∈ T
    · rw [sdeg_erase A T i k hiT, hA.symm k i] at e1
      rw [hd.1 hiT, ← e1]
      exact zD1 _ _ _
    · rw [erase_eq_of_notMem hiT] at hk ⊢
      rw [← e1]
      exact zD2 _ _ _ _ (fun h => hiT (hd.2 h))
  · rintro ⟨had, hd⟩
    refine ⟨fun k hkT => ?_, hd⟩
    by_cases hki : k = i
    · subst hki; exact hd.1 hkT
    · have hk : k ∈ T.erase i := mem_erase.2 ⟨hki, hkT⟩
      have e1 := had k hk
      rw [sdeg_lcA A hA i _ k hk, sdeg_erase_self A hA T i] at e1
      unfold lcL at e1
      by_cases hiT : i ∈ T
      · rw [sdeg_erase A T i k hiT, hA.symm k i]
        rw [hd.1 hiT] at e1
        exact zD3 _ _ _ _ e1
      · rw [erase_eq_of_notMem hiT] at e1
        exact zD4 _ _ _ _ _ (fun h => hiT (hd.2 h)) e1


/-! ## Branch `Y` (pivot on `ij`, then delete `i`) -/

/-- insert `i` iff the bit `b` is `1`. -/
def put (b : ZMod 2) (i : α) (T : Finset α) : Finset α := if b = 1 then insert i T else T

/-- indicator bit. -/
def bit (i : α) (T : Finset α) : ZMod 2 := if i ∈ T then 1 else 0

lemma sdeg_put (A : α → α → ZMod 2) (b : ZMod 2) (i : α) (T : Finset α) (hi : i ∉ T) (v : α) :
    sdeg A (put b i T) v = sdeg A T v + b * A v i := by
  unfold put
  rcases zmod2_cases b with rfl | rfl
  · simp
  · simp [sdeg_insert A T i v hi]

lemma mem_put (b : ZMod 2) (i : α) (T : Finset α) (v : α) :
    v ∈ put b i T ↔ v ∈ T ∨ (v = i ∧ b = 1) := by
  unfold put
  rcases zmod2_cases b with rfl | rfl <;> simp [or_comm]

lemma put_subset (b : ZMod 2) (i : α) (T S : Finset α) (hT : T ⊆ S) (hi : i ∈ S) : put b i T ⊆ S := by
  intro v hv
  rcases (mem_put b i T v).1 hv with h | ⟨rfl, _⟩
  · exact hT h
  · exact hi

lemma erase_put (b : ZMod 2) (i : α) (T : Finset α) (hi : i ∉ T) : (put b i T).erase i = T := by
  unfold put; split_ifs
  · exact erase_insert hi
  · exact erase_eq_of_notMem hi

lemma bit_put (b : ZMod 2) (i : α) (T : Finset α) (hi : i ∉ T) : bit i (put b i T) = b := by
  unfold bit put
  rcases zmod2_cases b with rfl | rfl <;> simp [hi]

lemma put_bit (i : α) (T : Finset α) : put (bit i T) i (T.erase i) = T := by
  unfold put bit
  by_cases h : i ∈ T
  · simp [h, insert_erase h]
  · simp [h, erase_eq_of_notMem h]

lemma decomp2 (i j : α) (hij : i ≠ j) (T : Finset α) :
    T = put (bit i T) i (put (bit j T) j ((T.erase i).erase j)) := by
  have e1 : bit j T = bit j (T.erase i) := by
    unfold bit; simp [mem_erase, Ne.symm hij]
  rw [e1, put_bit j (T.erase i)]
  exact (put_bit i T).symm

/-- the pivot graph `G_Y` (on `S ∖ {i}`). -/
def pvA (A : α → α → ZMod 2) (i j : α) : α → α → ZMod 2 := fun u v =>
  if u = j then (if v = j then 0 else A i v)
  else if v = j then A i u else A u v + A i u * A j v + A j u * A i v

/-- the prescription `ℓ_Y`. -/
def pvL (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (i j : α) : α → ZMod 2 := fun v =>
  if v = j then ℓ i else ℓ v + A i v * ℓ j + A j v * ℓ i

lemma pvA_isGraph (A : α → α → ZMod 2) (hA : IsGraph A) (i j : α) : IsGraph (pvA A i j) where
  symm u v := by
    unfold pvA
    by_cases hu : u = j <;> by_cases hv : v = j
    · subst hu; subst hv; rfl
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, if_false]
      rw [hA.symm u v]; ring
  diag v := by
    unfold pvA
    by_cases hv : v = j
    · simp [hv]
    · simp only [hv, if_false, hA.diag]
      have : ∀ a b : ZMod 2, 0 + a * b + b * a = 0 := by decide
      exact this _ _

lemma admY_iff (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (i j : α) (hij : i ≠ j)
    (T0 : Finset α) (hi : i ∉ T0) (hj : j ∉ T0) (xi xj : ZMod 2) :
    (adm A ℓ (put xi i (put xj j T0)) ∧ sdeg A (put xi i (put xj j T0)) i = ℓ i) ↔
      ((∀ k ∈ T0, sdeg A T0 k + xj * A k j + xi * A k i = ℓ k) ∧
        (xj = 1 → sdeg A T0 j + xi * A j i = ℓ j) ∧ (sdeg A T0 i + xj * A i j = ℓ i)) := by
  have hi' : i ∉ put xj j T0 := by
    rw [mem_put]; rintro (h | ⟨h, _⟩)
    · exact hi h
    · exact hij h
  have hsd : ∀ v, sdeg A (put xi i (put xj j T0)) v = sdeg A T0 v + xj * A v j + xi * A v i := by
    intro v; rw [sdeg_put A _ _ _ hi', sdeg_put A _ _ _ hj]
  simp only [hsd, hA.diag, mul_zero, add_zero]
  constructor
  · rintro ⟨had, hy⟩
    refine ⟨fun k hk => ?_, fun hx => ?_, hy⟩
    · have := had k ((mem_put _ _ _ _).2 (Or.inl ((mem_put _ _ _ _).2 (Or.inl hk))))
      rwa [hsd] at this
    · have := had j ((mem_put _ _ _ _).2 (Or.inl ((mem_put _ _ _ _).2 (Or.inr ⟨rfl, hx⟩))))
      rwa [hsd, hA.diag, mul_zero, add_zero] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v hv => ?_, h3⟩
    rw [hsd]
    rcases (mem_put _ _ _ _).1 hv with hv | ⟨rfl, _⟩
    · rcases (mem_put _ _ _ _).1 hv with hv | ⟨rfl, hx⟩
      · exact h1 v hv
      · rw [hA.diag, mul_zero, add_zero]; exact h2 hx
    · rw [hA.diag, mul_zero, add_zero]; exact h3

lemma sdeg_pvA_j (A : α → α → ZMod 2) (i j : α) (T0 : Finset α) (hj : j ∉ T0) :
    sdeg (pvA A i j) T0 j = sdeg A T0 i := by
  unfold sdeg pvA
  refine sum_congr rfl fun m hm => ?_
  have : m ≠ j := fun h => hj (h ▸ hm)
  simp [this]

lemma sdeg_pvA_k (A : α → α → ZMod 2) (i j : α) (T0 : Finset α) (hj : j ∉ T0) (k : α) (hk : k ≠ j) :
    sdeg (pvA A i j) T0 k = sdeg A T0 k + A i k * sdeg A T0 j + A j k * sdeg A T0 i := by
  unfold sdeg pvA
  simp only [hk, if_false, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have : m ≠ j := fun h => hj (h ▸ hm)
  simp [this]

lemma admPv_iff (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (i j : α)
    (T0 : Finset α) (hj : j ∉ T0) (u : ZMod 2) :
    adm (pvA A i j) (pvL A ℓ i j) (put u j T0) ↔
      ((∀ k ∈ T0, sdeg A T0 k + A i k * sdeg A T0 j + A j k * sdeg A T0 i + u * A i k
          = ℓ k + A i k * ℓ j + A j k * ℓ i) ∧ (u = 1 → sdeg A T0 i = ℓ i)) := by
  have hjj : pvA A i j j j = 0 := by simp [pvA]
  constructor
  · intro had
    refine ⟨fun k hk => ?_, fun hu => ?_⟩
    · have hkj : k ≠ j := fun h => hj (h ▸ hk)
      have := had k ((mem_put _ _ _ _).2 (Or.inl hk))
      rw [sdeg_put _ _ _ _ hj, sdeg_pvA_k A i j T0 hj k hkj] at this
      simpa [pvA, pvL, hkj] using this
    · have := had j ((mem_put _ _ _ _).2 (Or.inr ⟨rfl, hu⟩))
      rw [sdeg_put _ _ _ _ hj, sdeg_pvA_j A i j T0 hj, hjj, mul_zero, add_zero] at this
      simpa [pvL] using this
  · rintro ⟨h1, h2⟩ v hv
    rw [sdeg_put _ _ _ _ hj]
    rcases (mem_put _ _ _ _).1 hv with hv | ⟨hvj, hu⟩
    · have hkj : v ≠ j := fun h => hj (h ▸ hv)
      rw [sdeg_pvA_k A i j T0 hj v hkj]
      simpa [pvA, pvL, hkj] using h1 v hv
    · rw [hvj, sdeg_pvA_j A i j T0 hj, hjj, mul_zero, add_zero]
      simpa [pvL] using h2 hu

lemma zY1 (s a b si sj li lj lk xi : ZMod 2)
    (h1 : s + (li + si) * b + xi * a = lk) :
    s + a * sj + b * si + (sj + xi + lj) * a = lk + a * lj + b * li := by
  revert s a b si sj li lj lk xi; decide

lemma zY2 (s a b si sj li lj lk u : ZMod 2)
    (h1 : s + a * sj + b * si + u * a = lk + a * lj + b * li) :
    s + (li + si) * b + (u + lj + sj) * a = lk := by
  revert s a b si sj li lj lk u; decide

theorem branchY (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (i j : α)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hadj : A i j = 1) :
    ((Sol A ℓ S).filter (CY A ℓ i)).card = NS (pvA A i j) (pvL A ℓ i j) (S.erase i) := by
  classical
  have hji : A j i = 1 := by rw [hA.symm]; exact hadj
  have hT0 : ∀ T : Finset α, i ∉ (T.erase i).erase j ∧ j ∉ (T.erase i).erase j := fun T =>
    ⟨fun h => by simp at h, fun h => by simp at h⟩
  rw [NS, Sol, Sol, filter_filter]
  refine card_nbij' (fun T => put (sdeg A T j + ℓ j) j ((T.erase i).erase j))
    (fun T => put (bit j T + ℓ j + sdeg A (T.erase j) j) i
      (put (ℓ i + sdeg A (T.erase j) i) j (T.erase j))) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT ⊢
    obtain ⟨hTS, had, hy⟩ := hT
    obtain ⟨hi0, hj0⟩ := hT0 T
    set T0 := (T.erase i).erase j
    have hdec := decomp2 i j hij T
    rw [hdec] at had hy
    obtain ⟨h1, h2, h3⟩ := (admY_iff A hA ℓ i j hij T0 hi0 hj0 _ _).1 ⟨had, hy⟩
    rw [hadj, mul_one] at h3
    have hxj : bit j T = ℓ i + sdeg A T0 i := by
      rw [← h3]; generalize bit j T = a; generalize sdeg A T0 i = b; revert a b; decide
    have hsj : sdeg A T j = sdeg A T0 j + bit i T := by
      conv_lhs => rw [hdec]
      rw [sdeg_put A _ _ _ (by rw [mem_put]; rintro (h | ⟨h, _⟩); exact hi0 h; exact hij h),
        sdeg_put A _ _ _ hj0, hA.diag, hji]; ring
    refine ⟨put_subset _ _ _ _ (fun v hv => mem_erase.2 ⟨(mem_erase.1 (mem_of_mem_erase hv)).1,
      hTS (mem_of_mem_erase (mem_of_mem_erase hv))⟩) (mem_erase.2 ⟨Ne.symm hij, hj⟩), ?_⟩
    rw [admPv_iff A ℓ i j T0 hj0]
    refine ⟨fun k hk => ?_, fun hu => ?_⟩
    · have := h1 k hk
      rw [hxj, hA.symm k j, hA.symm k i] at this
      rw [hsj]; exact zY1 _ _ _ _ _ _ _ _ _ this
    · rw [hsj] at hu
      by_contra hne
      have hx : bit j T = 1 := by rw [hxj]; revert hne; generalize sdeg A T0 i = a;
                                  generalize ℓ i = b; revert a b; decide
      have := h2 hx
      rw [hji, mul_one] at this
      rw [this] at hu
      revert hu; generalize ℓ j = a; revert a; decide
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT ⊢
    obtain ⟨hTS, had⟩ := hT
    have hj0 : j ∉ T.erase j := notMem_erase j T
    have hi0 : i ∉ T.erase j := fun h => by simpa using hTS (mem_of_mem_erase h)
    have hdec : T = put (bit j T) j (T.erase j) := (put_bit j T).symm
    rw [hdec, admPv_iff A ℓ i j _ hj0] at had
    obtain ⟨k1, k2⟩ := had
    refine ⟨put_subset _ _ _ _ (put_subset _ _ _ _
      (fun v hv => mem_of_mem_erase (hTS (mem_of_mem_erase hv))) hj) hi, ?_⟩
    refine (admY_iff A hA ℓ i j hij _ hi0 hj0 _ _).2 ⟨fun k hk => ?_, fun hx => ?_, ?_⟩
    · rw [hA.symm k j, hA.symm k i]; exact zY2 _ _ _ _ _ _ _ _ _ (k1 k hk)
    · rw [hji, mul_one]
      have hu : bit j T ≠ 1 := fun hu => by
        have := k2 hu; rw [this] at hx; revert hx; generalize ℓ i = a; revert a; decide
      have hu0 : bit j T = 0 := by
        rcases zmod2_cases (bit j T) with h | h
        · exact h
        · exact absurd h hu
      rw [hu0]; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
    · rw [hadj]; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT
    obtain ⟨hTS, had, hy⟩ := hT
    obtain ⟨hi0, hj0⟩ := hT0 T
    set T0 := (T.erase i).erase j
    have hdec := decomp2 i j hij T
    have hdec' := hdec
    rw [hdec] at had hy
    obtain ⟨h1, h2, h3⟩ := (admY_iff A hA ℓ i j hij T0 hi0 hj0 _ _).1 ⟨had, hy⟩
    rw [hadj, mul_one] at h3
    have hsj : sdeg A T j = sdeg A T0 j + bit i T := by
      conv_lhs => rw [hdec']
      rw [sdeg_put A _ _ _ (by rw [mem_put]; rintro (h | ⟨h, _⟩); exact hi0 h; exact hij h),
        sdeg_put A _ _ _ hj0, hA.diag, hji]; ring
    simp only
    rw [erase_put _ _ _ hj0, bit_put _ _ _ hj0]
    conv_rhs => rw [hdec']
    congr 1
    · rw [hsj]; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
    · congr 1
      rw [← h3]; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
  · intro T hT
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT
    obtain ⟨hTS, _⟩ := hT
    have hj0 : j ∉ T.erase j := notMem_erase j T
    have hi0 : i ∉ T.erase j := fun h => by simpa using hTS (mem_of_mem_erase h)
    have hi' : i ∉ put (ℓ i + sdeg A (T.erase j) i) j (T.erase j) := by
      rw [mem_put]; rintro (h | ⟨h, _⟩); exact hi0 h; exact hij h
    simp only
    rw [erase_put _ _ _ hi', erase_put _ _ _ hj0, sdeg_put A _ _ _ hi', sdeg_put A _ _ _ hj0,
      hA.diag, hji]
    conv_rhs => rw [← put_bit j T]
    congr 1
    ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring


/-! ## `lem:three`: the three-branch identity -/

/-- `lem:three` (final identity): `2 N_ℓ(G) = N_{ℓ_R}(G-i) + N_{ℓ_D}(G_D) + N_{ℓ_Y}(G_Y)`. -/
theorem three_branches (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α)
    (i j : α) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hadj : A i j = 1) :
    2 * NS A ℓ S = NS A ℓ (S.erase i) + NS (lcA A i) (lcL A ℓ i) (S.erase i)
      + NS (pvA A i j) (pvL A ℓ i j) (S.erase i) := by
  rw [twoN A ℓ S i, branchX A ℓ S i hi, branchY A hA ℓ S i j hi hj hij hadj, branchD A hA ℓ S i hi]
  ring

/-! ## Splitting along one coordinate -/

lemma card_bit (S : Finset α) (i : α) (hi : i ∈ S) (P : Finset α → Prop) [DecidablePred P]
    (b : ZMod 2) :
    (S.powerset.filter (fun T => P T ∧ bit i T = b)).card
      = ((S.erase i).powerset.filter (fun T => P (put b i T))).card := by
  classical
  refine card_lift S i hi _ _ (fun _ => b = 1) fun T _ => ?_
  have hT : T = put (bit i T) i (T.erase i) := (put_bit i T).symm
  constructor
  · rintro ⟨hP, hb⟩
    refine ⟨by rw [← hb, put_bit]; exact hP, ?_⟩
    rw [← hb]; unfold bit; split_ifs with h <;> simp [h]
  · rintro ⟨hP, hb⟩
    have : bit i T = b := by
      unfold bit
      rcases zmod2_cases b with rfl | rfl
      · have : i ∉ T := fun h => by simpa using hb.1 h
        simp [this]
      · simp [hb.2 rfl]
    exact ⟨by rw [hT, this]; exact hP, this⟩

lemma card_split (S : Finset α) (i : α) (P : Finset α → Prop) [DecidablePred P] :
    (S.powerset.filter P).card = (S.powerset.filter (fun T => P T ∧ bit i T = 0)).card
      + (S.powerset.filter (fun T => P T ∧ bit i T = 1)).card := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1; ext T
    simp only [mem_filter, mem_union]
    rcases zmod2_cases (bit i T) with h | h <;> simp [h]
  · rw [disjoint_filter]; intro T _ h1 h2; rw [h1.2] at h2; exact absurd h2.2 (by decide)

lemma admPut1 (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (v : α) (T : Finset α)
    (hv : v ∉ T) (b : ZMod 2) :
    adm A ℓ (put b v T) ↔
      ((∀ k ∈ T, sdeg A T k + b * A k v = ℓ k) ∧ (b = 1 → sdeg A T v = ℓ v)) := by
  have hsd : ∀ k, sdeg A (put b v T) k = sdeg A T k + b * A k v := fun k => sdeg_put A b v T hv k
  constructor
  · intro had
    refine ⟨fun k hk => ?_, fun hb => ?_⟩
    · rw [← hsd]; exact had k ((mem_put _ _ _ _).2 (Or.inl hk))
    · have := had v ((mem_put _ _ _ _).2 (Or.inr ⟨rfl, hb⟩))
      rwa [hsd, hA.diag, mul_zero, add_zero] at this
  · rintro ⟨h1, h2⟩ k hk
    rw [hsd]
    rcases (mem_put _ _ _ _).1 hk with hk | ⟨rfl, hb⟩
    · exact h1 k hk
    · rw [hA.diag, mul_zero, add_zero]; exact h2 hb

lemma admPut2 (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (i j : α) (hij : i ≠ j)
    (T0 : Finset α) (hi : i ∉ T0) (hj : j ∉ T0) (xi xj : ZMod 2) :
    adm A ℓ (put xi i (put xj j T0)) ↔
      ((∀ k ∈ T0, sdeg A T0 k + xj * A k j + xi * A k i = ℓ k) ∧
        (xj = 1 → sdeg A T0 j + xi * A j i = ℓ j) ∧ (xi = 1 → sdeg A T0 i + xj * A i j = ℓ i)) := by
  have hi' : i ∉ put xj j T0 := by
    rw [mem_put]; rintro (h | ⟨h, _⟩)
    · exact hi h
    · exact hij h
  rw [admPut1 A hA ℓ i _ hi' xi]
  simp only [sdeg_put A _ _ _ hj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => h1 k ((mem_put _ _ _ _).2 (Or.inl hk)), fun hx => ?_, h2⟩
    have := h1 j ((mem_put _ _ _ _).2 (Or.inr ⟨rfl, hx⟩))
    rwa [hA.diag, mul_zero, add_zero] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun k hk => ?_, h3⟩
    rcases (mem_put _ _ _ _).1 hk with hk | ⟨hkj, hx⟩
    · exact h1 k hk
    · rw [hkj, hA.diag, mul_zero, add_zero]; exact h2 hx

/-! ## `lem:isolated` -/

/-- isolated vertices of `G[S]`. -/
def Iso (A : α → α → ZMod 2) (S : Finset α) : Finset α := S.filter (fun v => ∀ u ∈ S, A v u = 0)

lemma NS_iso_one (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (v : α)
    (hv : v ∈ S) (hiso : ∀ u ∈ S, A v u = 0) :
    NS A ℓ S = (if ℓ v = 0 then 2 else 1) * NS A ℓ (S.erase v) := by
  classical
  have hv' : v ∉ S.erase v := notMem_erase v S
  have hTz : ∀ T ∈ (S.erase v).powerset, sdeg A T v = 0 := fun T hT =>
    sum_eq_zero fun u hu => hiso u (mem_of_mem_erase (mem_powerset.1 hT hu))
  have hk : ∀ T ∈ (S.erase v).powerset, ∀ k ∈ T, A k v = 0 := fun T hT k hk => by
    rw [hA.symm]; exact hiso k (mem_of_mem_erase (mem_powerset.1 hT hk))
  rw [NS, Sol, card_split S v, card_bit S v hv, card_bit S v hv, NS, Sol]
  have e0 : ((S.erase v).powerset.filter (fun T => adm A ℓ (put 0 v T)))
      = (S.erase v).powerset.filter (adm A ℓ) := by
    refine filter_congr fun T _ => ?_; simp [put]
  have e1 : ((S.erase v).powerset.filter (fun T => adm A ℓ (put 1 v T)))
      = (S.erase v).powerset.filter (fun T => adm A ℓ T ∧ ℓ v = 0) := by
    refine filter_congr fun T hT => ?_
    have hvT : v ∉ T := fun h => hv' (mem_powerset.1 hT h)
    rw [admPut1 A hA ℓ v T hvT, hTz T hT]
    simp only [one_mul, adm, forall_const]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun k hkT => by rw [← h1 k hkT, hk T hT k hkT, add_zero], h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun k hkT => by rw [hk T hT k hkT, add_zero]; exact h1 k hkT, h2.symm⟩
  rw [e0, e1]
  by_cases hl : ℓ v = 0
  · simp [hl, two_mul]
  · simp [hl]

lemma NS_iso_set (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) :
    ∀ J ⊆ Iso A S, NS A ℓ S = 2 ^ (J.filter (fun v => ℓ v = 0)).card * NS A ℓ (S \ J) := by
  intro J
  induction J using Finset.induction_on with
  | empty => intro; simp
  | insert v J hvJ ih =>
    intro hJ
    have hvI := hJ (mem_insert_self v J)
    simp only [Iso, mem_filter] at hvI
    rw [ih ((subset_insert v J).trans hJ)]
    have hvS : v ∈ S \ J := mem_sdiff.2 ⟨hvI.1, hvJ⟩
    rw [NS_iso_one A hA ℓ (S \ J) v hvS (fun u hu => hvI.2 u (mem_sdiff.1 hu).1)]
    have e : (S \ J).erase v = S \ insert v J := by
      ext x; simp only [mem_erase, mem_sdiff, mem_insert]; tauto
    rw [e, filter_insert]
    by_cases hl : ℓ v = 0
    · simp only [hl, if_true, card_insert_of_notMem (fun h => hvJ (mem_filter.1 h).1), pow_succ]
      ring
    · simp [hl]

/-- `lem:isolated`: `N_ℓ(G) = 2^{|I_0|} N_ℓ(G - I)`. -/
theorem NS_iso (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) :
    NS A ℓ S = 2 ^ ((Iso A S).filter (fun v => ℓ v = 0)).card * NS A ℓ (S \ Iso A S) :=
  NS_iso_set A hA ℓ S _ subset_rfl

lemma noIso_sdiff (A : α → α → ZMod 2) (hA : IsGraph A) (S : Finset α) :
    NoIso A (S \ Iso A S) := by
  intro v hv
  rw [mem_sdiff, Iso, mem_filter] at hv
  push Not at hv
  obtain ⟨u, hu, hvu⟩ := hv.2 hv.1
  refine ⟨u, mem_sdiff.2 ⟨hu, fun h => hvu ?_⟩, hvu⟩
  rw [Iso, mem_filter] at h
  rw [hA.symm]; exact h.2 v hv.1


/-! ## `lem:F`, in the integer form `Φ = 2F` (`Φ(0) = 2`, `Φ(1) = 3`, `Φ(n+2) = 2Φ(n)`) -/

/-- `Φ(n) = 2F(n)`, with the auxiliary value `F(1) = 3/2` of the paper. -/
def Φ (n : ℕ) : ℕ := if n % 2 = 0 then 2 ^ (n / 2 + 1) else 3 * 2 ^ (n / 2)

lemma Φ_zero : Φ 0 = 2 := rfl
lemma Φ_one : Φ 1 = 3 := rfl

/-- `lem:F` (ii). -/
lemma Φ_add_two (n : ℕ) : Φ (n + 2) = 2 * Φ n := by
  unfold Φ
  have h1 : (n + 2) % 2 = n % 2 := by omega
  have h2 : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [h1, h2]
  split_ifs <;> ring

/-- `lem:F` (iii), integer form: `2Φ(n+1) ≤ 3Φ(n)`. -/
lemma Φ_succ_le (n : ℕ) : 2 * Φ (n + 1) ≤ 3 * Φ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => decide
    | 1, _ => decide
    | m + 2, ih =>
      rw [show m + 2 + 1 = (m + 1) + 2 by ring, Φ_add_two, Φ_add_two]
      have := ih m (by omega)
      omega

lemma Φ_le_two_mul (n : ℕ) : Φ (n + 1) ≤ 2 * Φ n := by
  have := Φ_succ_le n; omega

/-- `lem:F` (v), non-strict, integer form: `Φ(m+k) ≤ 2^k Φ(m)`. -/
lemma Φ_add_le (m k : ℕ) : Φ (m + k) ≤ 2 ^ k * Φ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ]
    calc Φ (m + k + 1) ≤ 2 * Φ (m + k) := Φ_le_two_mul _
      _ ≤ 2 * (2 ^ k * Φ m) := by omega
      _ = 2 ^ k * 2 * Φ m := by ring

/-- `lem:F` (i), integer form: `2Φ(a+b) ≤ Φ(a)Φ(b)`. -/
lemma Φ_mul (a b : ℕ) : 2 * Φ (a + b) ≤ Φ a * Φ b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    match a, ih with
    | 0, _ => simp [Φ_zero]
    | 1, _ => rw [Φ_one, add_comm]; exact Φ_succ_le b
    | m + 2, ih =>
      rw [show m + 2 + b = (m + b) + 2 by ring, Φ_add_two, Φ_add_two]
      have := ih m (by omega)
      nlinarith

lemma Φ_le_one_add (w : ℕ) : Φ w ≤ 1 + 2 ^ w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    match w, ih with
    | 0, _ => decide
    | 1, _ => decide
    | m + 2, ih =>
      rw [Φ_add_two, pow_add]
      have := ih m (by omega)
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega

/-- `lem:F` (iv), integer form: `Φ(u+w) ≤ 2^u + 2^w`. -/
lemma Φ_le_pow_add (u w : ℕ) : Φ (u + w) ≤ 2 ^ u + 2 ^ w := by
  induction u generalizing w with
  | zero => simpa [add_comm] using Φ_le_one_add w
  | succ u ih =>
    cases w with
    | zero => simpa [add_comm] using Φ_le_one_add (u + 1)
    | succ w =>
      rw [show u + 1 + (w + 1) = (u + w) + 2 by ring, Φ_add_two, pow_succ, pow_succ]
      have := ih w
      omega

/-- The paper's `F` (`F(0) = 1`, `F(n) = 2^{n/2}` for even `n ≥ 2`, `3·2^{(n-3)/2}` for odd `n ≥ 3`). -/
def F (n : ℕ) : ℕ := if n % 2 = 0 then 2 ^ (n / 2) else 3 * 2 ^ (n / 2 - 1)

lemma Φ_eq_two_mul_F (n : ℕ) (hn : n ≠ 1) : Φ n = 2 * F n := by
  unfold Φ F
  split_ifs with h
  · rw [pow_succ]; ring
  · obtain ⟨m, hm⟩ : ∃ m, n / 2 = m + 1 := ⟨n / 2 - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]; ring


/-! ## `def:reducible`, `lem:pair` -/

/-- leaf type: `N(i) = {j}` and `ℓ_i = 1`. -/
def RedLeaf (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) (i j : α) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ (∀ u ∈ S, A i u ≠ 0 ↔ u = j) ∧ ℓ i = 1

/-- twin type: `N(i)∖{j} = N(j)∖{i}` and `ℓ_i ≠ ℓ_j`. -/
def RedTwin (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) (i j : α) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ (∀ u ∈ S, u ≠ i → u ≠ j → A i u = A j u) ∧ ℓ i ≠ ℓ j

/-- `def:reducible`. -/
def Red (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) (i j : α) : Prop :=
  RedLeaf A ℓ S i j ∨ RedTwin A ℓ S i j

/-- count of solutions with prescribed bits at `i` and `j`. -/
def term (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (R : Finset α) (i j : α) (xi xj : ZMod 2) : ℕ :=
  (R.powerset.filter (fun T => adm A ℓ (put xi i (put xj j T)))).card

lemma NS_four (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α) (i j : α) (hi : i ∈ S)
    (hj : j ∈ S) (hij : i ≠ j) :
    NS A ℓ S = term A ℓ ((S.erase i).erase j) i j 0 0 + term A ℓ ((S.erase i).erase j) i j 0 1
      + (term A ℓ ((S.erase i).erase j) i j 1 0 + term A ℓ ((S.erase i).erase j) i j 1 1) := by
  classical
  have hj' : j ∈ S.erase i := mem_erase.2 ⟨Ne.symm hij, hj⟩
  rw [NS, Sol, card_split S i, card_bit S i hi, card_bit S i hi,
    card_split (S.erase i) j, card_bit _ j hj', card_bit _ j hj',
    card_split (S.erase i) j, card_bit _ j hj', card_bit _ j hj']
  rfl

lemma term00 (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (R : Finset α) (i j : α) :
    term A ℓ R i j 0 0 = NS A ℓ R := by
  unfold term NS Sol; simp [put]

lemma mem_R {S T : Finset α} {i j : α} (hT : T ∈ ((S.erase i).erase j).powerset) :
    i ∉ T ∧ j ∉ T ∧ T ⊆ S := by
  rw [mem_powerset] at hT
  refine ⟨fun h => by simpa using hT h, fun h => by simpa using hT h,
    hT.trans ((erase_subset _ _).trans (erase_subset _ _))⟩

lemma card_split_pred (R : Finset α) (P p : Finset α → Prop) [DecidablePred P] [DecidablePred p] :
    (R.powerset.filter (fun T => P T ∧ p T)).card + (R.powerset.filter (fun T => P T ∧ ¬ p T)).card
      = (R.powerset.filter P).card := by
  rw [← filter_filter, ← filter_filter]
  exact card_filter_add_card_filter_not _

lemma zP1 (s a l : ZMod 2) : s + a = l ↔ s = l + a := by revert s a l; decide
lemma zP2 (s a b l : ZMod 2) (h : b = 0) : s + a + b = l ↔ s = l + a := by
  subst h; revert s a l; decide

/-- `lem:pair`, leaf type: `N_ℓ(G) = N_{ℓ_R}(G[R]) + N_{ℓ_R + c}(G[R])`, `c = 1_{N(j)∖{i}}`. -/
theorem pair_leaf (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (i j : α)
    (h : RedLeaf A ℓ S i j) :
    NS A ℓ S = NS A ℓ ((S.erase i).erase j)
      + NS A (fun v => ℓ v + A j v) ((S.erase i).erase j) := by
  classical
  obtain ⟨hi, hj, hij, hN, hl⟩ := h
  have hAij : A i j = 1 := by
    have := (hN j hj).2 rfl; revert this; generalize A i j = a; revert a; decide
  have hAji : A j i = 1 := by rw [hA.symm]; exact hAij
  set R := (S.erase i).erase j
  have hAik : ∀ k ∈ R, A k i = 0 := fun k hk => by
    have hkj : k ≠ j := (mem_erase.1 hk).1
    have hkS : k ∈ S := mem_of_mem_erase (mem_of_mem_erase hk)
    rw [hA.symm]; by_contra hc; exact hkj ((hN k hkS).1 hc)
  have hsi : ∀ T ∈ R.powerset, sdeg A T i = 0 := fun T hT =>
    sum_eq_zero fun u hu => by rw [hA.symm]; exact hAik u (mem_powerset.1 hT hu)
  rw [NS_four A ℓ S i j hi hj hij, term00]
  have e10 : term A ℓ R i j 1 0 = 0 := by
    unfold term
    rw [card_eq_zero, filter_eq_empty_iff]
    intro T hT had
    obtain ⟨hiT, hjT, _⟩ := mem_R hT
    rw [admPut2 A hA ℓ i j hij T hiT hjT] at had
    have := had.2.2 rfl
    rw [hsi T hT, hl] at this; simp at this
  have e01 : term A ℓ R i j 0 1 = (R.powerset.filter
      (fun T => adm A (fun v => ℓ v + A j v) T ∧ sdeg A T j = ℓ j)).card := by
    unfold term; congr 1; refine filter_congr fun T hT => ?_
    obtain ⟨hiT, hjT, _⟩ := mem_R hT
    rw [admPut2 A hA ℓ i j hij T hiT hjT]
    simp only [zero_mul, add_zero, one_mul, true_implies, zero_ne_one, false_implies, and_true]
    refine and_congr (forall₂_congr fun k hk => ?_) Iff.rfl
    rw [hA.symm k j]; exact zP1 _ _ _
  have e11 : term A ℓ R i j 1 1 = (R.powerset.filter
      (fun T => adm A (fun v => ℓ v + A j v) T ∧ ¬ sdeg A T j = ℓ j)).card := by
    unfold term; congr 1; refine filter_congr fun T hT => ?_
    obtain ⟨hiT, hjT, _⟩ := mem_R hT
    rw [admPut2 A hA ℓ i j hij T hiT hjT]
    simp only [one_mul, true_implies, hAji, hAij, hsi T hT, hl, zero_add, and_true]
    refine and_congr (forall₂_congr fun k hk => ?_) ?_
    · rw [hA.symm k j]; exact zP2 _ _ _ _ (hAik k (mem_powerset.1 hT hk))
    · generalize sdeg A T j = a; generalize ℓ j = b; revert a b; decide
  rw [e10, e01, e11, zero_add, add_assoc, card_split_pred]
  rfl

/-- `lem:pair`, twin type: `N_ℓ(G) = N_{ℓ_R}(G[R]) + N_{ℓ_R + c}(G[R])`, `c = 1_{N(i)∖{j}}`. -/
theorem pair_twin (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (i j : α)
    (h : RedTwin A ℓ S i j) :
    NS A ℓ S = NS A ℓ ((S.erase i).erase j)
      + NS A (fun v => ℓ v + A i v) ((S.erase i).erase j) := by
  classical
  obtain ⟨hi, hj, hij, hN, hl⟩ := h
  set R := (S.erase i).erase j
  have hRk : ∀ k ∈ R, A k i = A k j := fun k hk => by
    have hkj : k ≠ j := (mem_erase.1 hk).1
    have hki : k ≠ i := (mem_erase.1 (mem_of_mem_erase hk)).1
    rw [hA.symm k i, hA.symm k j]
    exact hN k (mem_of_mem_erase (mem_of_mem_erase hk)) hki hkj
  have hsij : ∀ T ∈ R.powerset, sdeg A T i = sdeg A T j := fun T hT =>
    sum_congr rfl fun u hu => by
      rw [hA.symm i u, hA.symm j u]; exact hRk u (mem_powerset.1 hT hu)
  rw [NS_four A ℓ S i j hi hj hij, term00]
  have e11 : term A ℓ R i j 1 1 = 0 := by
    unfold term
    rw [card_eq_zero, filter_eq_empty_iff]
    intro T hT had
    obtain ⟨hiT, hjT, _⟩ := mem_R hT
    rw [admPut2 A hA ℓ i j hij T hiT hjT] at had
    have h1 := had.2.1 rfl
    have h2 := had.2.2 rfl
    rw [hsij T hT] at h2
    rw [hA.symm j i] at h1
    exact hl (by rw [← h1, ← h2])
  have e10 : term A ℓ R i j 1 0 = (R.powerset.filter
      (fun T => adm A (fun v => ℓ v + A i v) T ∧ sdeg A T i = ℓ i)).card := by
    unfold term; congr 1; refine filter_congr fun T hT => ?_
    obtain ⟨hiT, hjT, _⟩ := mem_R hT
    rw [admPut2 A hA ℓ i j hij T hiT hjT]
    simp only [zero_mul, add_zero, one_mul, true_implies, zero_ne_one, false_implies, true_and]
    refine and_congr (forall₂_congr fun k hk => ?_) Iff.rfl
    rw [hA.symm k i]; exact zP1 _ _ _
  have e01 : term A ℓ R i j 0 1 = (R.powerset.filter
      (fun T => adm A (fun v => ℓ v + A i v) T ∧ ¬ sdeg A T i = ℓ i)).card := by
    unfold term; congr 1; refine filter_congr fun T hT => ?_
    obtain ⟨hiT, hjT, _⟩ := mem_R hT
    rw [admPut2 A hA ℓ i j hij T hiT hjT]
    simp only [zero_mul, add_zero, one_mul, true_implies, zero_ne_one, false_implies, and_true]
    refine and_congr (forall₂_congr fun k hk => ?_) ?_
    · rw [← hRk k (mem_powerset.1 hT hk), hA.symm k i]; exact zP1 _ _ _
    · rw [hsij T hT]
      revert hl; generalize sdeg A T j = a; generalize ℓ j = b; generalize ℓ i = c
      revert a b c; decide
  rw [e11, e10, e01, add_zero, add_assoc, add_comm (Finset.card _), card_split_pred]
  rfl

/-- `lem:pair`, last sentence (leaf type): isolated vertices `k` of `G[R]` have `c_k = 1`. -/
lemma pair_leaf_iso (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α)
    (hS : NoIso A S) (i j : α) (h : RedLeaf A ℓ S i j) :
    ∀ k ∈ Iso A ((S.erase i).erase j), A j k = 1 := by
  obtain ⟨hi, hj, hij, hN, hl⟩ := h
  intro k hk
  simp only [Iso, mem_filter] at hk
  obtain ⟨hkR, hk0⟩ := hk
  have hkj : k ≠ j := (mem_erase.1 hkR).1
  have hki : k ≠ i := (mem_erase.1 (mem_of_mem_erase hkR)).1
  obtain ⟨u, huS, hu⟩ := hS k (mem_of_mem_erase (mem_of_mem_erase hkR))
  by_cases hui : u = i
  · subst hui
    rw [hA.symm] at hu
    exact absurd ((hN k (mem_of_mem_erase (mem_of_mem_erase hkR))).1 hu) hkj
  by_cases huj : u = j
  · subst huj; rw [hA.symm]; revert hu; generalize A k u = a; revert a; decide
  · exact absurd (hk0 u (mem_erase.2 ⟨huj, mem_erase.2 ⟨hui, huS⟩⟩)) hu

/-- `lem:pair`, last sentence (twin type). -/
lemma pair_twin_iso (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α)
    (hS : NoIso A S) (i j : α) (h : RedTwin A ℓ S i j) :
    ∀ k ∈ Iso A ((S.erase i).erase j), A i k = 1 := by
  obtain ⟨hi, hj, hij, hN, hl⟩ := h
  intro k hk
  simp only [Iso, mem_filter] at hk
  obtain ⟨hkR, hk0⟩ := hk
  have hkj : k ≠ j := (mem_erase.1 hkR).1
  have hki : k ≠ i := (mem_erase.1 (mem_of_mem_erase hkR)).1
  have hkS := mem_of_mem_erase (mem_of_mem_erase hkR)
  obtain ⟨u, huS, hu⟩ := hS k hkS
  have hne : A i k ≠ 0 := by
    by_cases hui : u = i
    · subst hui; rwa [hA.symm] at hu
    by_cases huj : u = j
    · subst huj; rw [hN k hkS hki hkj, hA.symm]; exact hu
    · exact absurd (hk0 u (mem_erase.2 ⟨huj, mem_erase.2 ⟨hui, huS⟩⟩)) hu
  revert hne; generalize A i k = a; revert a; decide


/-! ## `lem:newiso` and `cor:free` -/

lemma z_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by revert a; decide
lemma z_add_eq_zero (a b : ZMod 2) (h : a + b = 0) : a = b := by revert a b; decide

/-- `cor:free`, branch `X`: a label-1 isolated vertex of `G - i` gives a reducible pair. -/
lemma free_X (A : α → α → ZMod 2) (ℓ : α → ZMod 2) (S : Finset α)
    (hS : NoIso A S) (hred : ∀ p q, ¬ Red A ℓ S p q) (i : α) :
    ∀ k ∈ Iso A (S.erase i), ℓ k = 0 := by
  intro k hk
  simp only [Iso, mem_filter] at hk
  obtain ⟨hkR, hk0⟩ := hk
  have hkS := mem_of_mem_erase hkR
  have hki : k ≠ i := (mem_erase.1 hkR).1
  by_contra hl
  obtain ⟨u, huS, hu⟩ := hS k hkS
  have hui : u = i := by
    by_contra h; exact hu (hk0 u (mem_erase.2 ⟨h, huS⟩))
  subst hui
  refine hred k u (Or.inl ⟨hkS, huS, hki, fun w hw => ⟨fun h => ?_, fun h => h ▸ hu⟩,
    z_ne_zero _ hl⟩)
  by_contra hwu; exact h (hk0 w (mem_erase.2 ⟨hwu, hw⟩))

/-- `cor:free`, branch `D`. -/
lemma free_D (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α)
    (hS : NoIso A S) (hred : ∀ p q, ¬ Red A ℓ S p q) (i : α) (hi : i ∈ S) :
    ∀ k ∈ Iso (lcA A i) (S.erase i), lcL A ℓ i k = 0 := by
  intro k hk
  simp only [Iso, mem_filter] at hk
  obtain ⟨hkR, hk0⟩ := hk
  have hkS := mem_of_mem_erase hkR
  have hki : k ≠ i := (mem_erase.1 hkR).1
  by_contra hl
  have hk0' : ∀ u ∈ S, u ≠ i → u ≠ k → A k u + A i k * A i u = 0 := fun u hu hui huk => by
    have := hk0 u (mem_erase.2 ⟨hui, hu⟩); simpa [lcA, Ne.symm huk] using this
  rcases zmod2_cases (A i k) with h0 | h1
  · -- `k` would be isolated in `G`
    obtain ⟨u, huS, hu⟩ := hS k hkS
    by_cases hui : u = i
    · subst hui; rw [hA.symm] at hu; exact hu h0
    by_cases huk : u = k
    · subst huk; exact hu (hA.diag u)
    · have := hk0' u huS hui huk; rw [h0, zero_mul, add_zero] at this; exact hu this
  · refine hred i k (Or.inr ⟨hi, hkS, Ne.symm hki, fun u hu hui huk => ?_, fun he => hl ?_⟩)
    · have := hk0' u hu hui huk; rw [h1, one_mul] at this
      exact (z_add_eq_zero _ _ this).symm
    · simp only [lcL, h1, mul_one, he]
      generalize ℓ k = a; revert a; decide

/-- `cor:free`, branch `Y`. -/
lemma free_Y (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α)
    (hS : NoIso A S) (hred : ∀ p q, ¬ Red A ℓ S p q) (i j : α) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (hadj : A i j = 1) :
    ∀ k ∈ Iso (pvA A i j) (S.erase i), pvL A ℓ i j k = 0 := by
  intro k hk
  simp only [Iso, mem_filter] at hk
  obtain ⟨hkR, hk0⟩ := hk
  have hkS := mem_of_mem_erase hkR
  have hki : k ≠ i := (mem_erase.1 hkR).1
  have hjR : j ∈ S.erase i := mem_erase.2 ⟨Ne.symm hij, hj⟩
  by_contra hl
  by_cases hkj : k = j
  · subst hkj
    have hl1 : ℓ i = 1 := z_ne_zero _ (by simpa [pvL] using hl)
    refine hred i k (Or.inl ⟨hi, hkS, hij, fun u hu => ⟨fun h => ?_, fun h => h ▸ by
      rw [hadj]; decide⟩, hl1⟩)
    by_contra huk
    by_cases hui : u = i
    · subst hui; exact h (hA.diag u)
    · have := hk0 u (mem_erase.2 ⟨hui, hu⟩); simp [pvA, huk] at this; exact h this
  · have hik : A i k = 0 := by
      have := hk0 j hjR; simpa [pvA, hkj] using this
    have hk0' : ∀ u ∈ S, u ≠ i → u ≠ j → u ≠ k → A k u + A j k * A i u = 0 :=
      fun u hu hui huj huk => by
        have := hk0 u (mem_erase.2 ⟨hui, hu⟩); simpa [pvA, hkj, huj, hik] using this
    rcases zmod2_cases (A j k) with h0 | h1
    · obtain ⟨u, huS, hu⟩ := hS k hkS
      by_cases hui : u = i
      · subst hui; rw [hA.symm] at hu; exact hu hik
      by_cases huj : u = j
      · subst huj; rw [hA.symm] at hu; exact hu h0
      by_cases huk : u = k
      · subst huk; exact hu (hA.diag u)
      · have := hk0' u huS hui huj huk; rw [h0, zero_mul, add_zero] at this; exact hu this
    · refine hred i k (Or.inr ⟨hi, hkS, Ne.symm hki, fun u hu hui huk => ?_, fun he => hl ?_⟩)
      · by_cases huj : u = j
        · subst huj; rw [hadj, hA.symm, h1]
        · have := hk0' u hu hui huj huk; rw [h1, one_mul] at this
          exact (z_add_eq_zero _ _ this).symm
      · simp only [pvL, hkj, if_false, hik, h1, zero_mul, add_zero, one_mul, he]
        generalize ℓ k = a; revert a; decide

/-! ## `thm:main` -/

/-- Reduction to a graph without isolated vertices, all isolated vertices having label `0`. -/
lemma bound_label0 (n : ℕ)
    (IH : ∀ m < n, ∀ A : α → α → ZMod 2, IsGraph A → ∀ S : Finset α, S.card = m → NoIso A S →
      ∀ ℓ, Φ m ≤ 2 * NS A ℓ S)
    (A : α → α → ZMod 2) (hA : IsGraph A) (S : Finset α) (hn : S.card < n) (ℓ : α → ZMod 2)
    (h0 : ∀ k ∈ Iso A S, ℓ k = 0) : Φ S.card ≤ 2 * NS A ℓ S := by
  have hI : (Iso A S).filter (fun v => ℓ v = 0) = Iso A S := filter_true_of_mem h0
  rw [NS_iso A hA ℓ S, hI]
  have hsub : Iso A S ⊆ S := filter_subset _ _
  have hc : (S \ Iso A S).card + (Iso A S).card = S.card := by
    rw [card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (card_le_card hsub)
  have := IH _ (lt_of_le_of_lt (by omega) hn) A hA (S \ Iso A S) rfl (noIso_sdiff A hA S) ℓ
  calc Φ S.card = Φ ((S \ Iso A S).card + (Iso A S).card) := by rw [hc]
    _ ≤ 2 ^ (Iso A S).card * Φ (S \ Iso A S).card := Φ_add_le _ _
    _ ≤ 2 ^ (Iso A S).card * (2 * NS A ℓ (S \ Iso A S)) := Nat.mul_le_mul_left _ this
    _ = 2 * (2 ^ (Iso A S).card * NS A ℓ (S \ Iso A S)) := by ring

/-- Case 1 of the proof of `thm:main`: the pair step (`eq:case1`). -/
lemma case1 (n : ℕ)
    (IH : ∀ m < n, ∀ A : α → α → ZMod 2, IsGraph A → ∀ S : Finset α, S.card = m → NoIso A S →
      ∀ ℓ, Φ m ≤ 2 * NS A ℓ S)
    (A : α → α → ZMod 2) (hA : IsGraph A) (R : Finset α) (hn : R.card + 2 = n)
    (ℓ c : α → ZMod 2) (hc : ∀ k ∈ Iso A R, c k = 1) :
    Φ n ≤ 2 * (NS A ℓ R + NS A (fun v => ℓ v + c v) R) := by
  classical
  set I := Iso A R
  have hsub : I ⊆ R := filter_subset _ _
  have hcard : (R \ I).card + I.card = R.card := by
    rw [card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (card_le_card hsub)
  have hR1 := IH _ (by omega) A hA (R \ I) rfl (noIso_sdiff A hA R) ℓ
  have hR2 := IH _ (by omega) A hA (R \ I) rfl (noIso_sdiff A hA R) (fun v => ℓ v + c v)
  have e2 : I.filter (fun v => ℓ v + c v = 0) = I.filter (fun v => ¬ ℓ v = 0) := by
    refine filter_congr fun v hv => ?_
    rw [hc v hv]; generalize ℓ v = a; revert a; decide
  have hu := card_filter_add_card_filter_not (s := I) (fun v => ℓ v = 0)
  rw [NS_iso A hA ℓ R, NS_iso A hA _ R, e2]
  set u := (I.filter (fun v => ℓ v = 0)).card
  set w := (I.filter (fun v => ¬ ℓ v = 0)).card
  set N1 := NS A ℓ (R \ I)
  set N2 := NS A (fun v => ℓ v + c v) (R \ I)
  set m := (R \ I).card
  have hΦ : Φ n = 2 * Φ (u + w + m) := by
    rw [← Φ_add_two]; congr 1; omega
  have h1 := Φ_mul (u + w) m
  have h2 := Φ_le_pow_add u w
  have h3 : (2 ^ u + 2 ^ w) * Φ m ≤ 2 ^ u * (2 * N1) + 2 ^ w * (2 * N2) := by
    nlinarith [Nat.mul_le_mul_left (2 ^ u) hR1, Nat.mul_le_mul_left (2 ^ w) hR2]
  calc Φ n = 2 * Φ (u + w + m) := hΦ
    _ ≤ Φ (u + w) * Φ m := h1
    _ ≤ (2 ^ u + 2 ^ w) * Φ m := Nat.mul_le_mul_right _ h2
    _ ≤ 2 ^ u * (2 * N1) + 2 ^ w * (2 * N2) := h3
    _ = 2 * (2 ^ u * N1 + 2 ^ w * N2) := by ring

/-- `thm:main`, integer form `2 N_ℓ(G) ≥ Φ(n) = 2F(n)`, for every graph on a finite vertex set
without isolated vertices (strong induction on `n`). -/
theorem main_Φ (n : ℕ) : ∀ A : α → α → ZMod 2, IsGraph A → ∀ S : Finset α, S.card = n →
    NoIso A S → ∀ ℓ, Φ n ≤ 2 * NS A ℓ S := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro A hA S hn hS ℓ
  rcases S.eq_empty_or_nonempty with hSe | ⟨i, hi⟩
  · subst hSe
    simp only [card_empty] at hn
    subst hn
    simp only [NS, Sol, Φ_zero, powerset_empty]
    have : (({∅} : Finset (Finset α)).filter (adm A ℓ)).Nonempty :=
      ⟨∅, mem_filter.2 ⟨mem_singleton_self _, fun v hv => absurd hv (notMem_empty v)⟩⟩
    have := this.card_pos
    omega
  obtain ⟨j, hj, hij'⟩ := hS i hi
  have hadj : A i j = 1 := z_ne_zero _ hij'
  have hij : i ≠ j := fun h => by subst h; exact hij' (hA.diag i)
  have hcardR : ((S.erase i).erase j).card + 2 = n := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hj⟩), card_erase_of_mem hi]
    have : 2 ≤ S.card := by
      calc 2 = ({i, j} : Finset α).card := (card_pair hij).symm
        _ ≤ S.card := card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    omega
  by_cases hred : ∃ p q, Red A ℓ S p q
  · -- Case 1
    obtain ⟨p, q, hpq⟩ := hred
    rcases hpq with hL | hT
    · have hcR : ((S.erase p).erase q).card + 2 = n := by
        obtain ⟨hp, hq, hpq, _⟩ := hL
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hpq, hq⟩), card_erase_of_mem hp]
        have : 2 ≤ S.card := by
          calc 2 = ({p, q} : Finset α).card := (card_pair hpq).symm
            _ ≤ S.card := card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        omega
      rw [pair_leaf A hA ℓ S p q hL]
      exact case1 n IH A hA _ hcR ℓ (fun v => A q v) (pair_leaf_iso A hA ℓ S hS p q hL)
    · have hcR : ((S.erase p).erase q).card + 2 = n := by
        obtain ⟨hp, hq, hpq, _⟩ := hT
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hpq, hq⟩), card_erase_of_mem hp]
        have : 2 ≤ S.card := by
          calc 2 = ({p, q} : Finset α).card := (card_pair hpq).symm
            _ ≤ S.card := card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        omega
      rw [pair_twin A hA ℓ S p q hT]
      exact case1 n IH A hA _ hcR ℓ (fun v => A p v) (pair_twin_iso A hA ℓ S hS p q hT)
  · -- Case 2
    push Not at hred
    have hred' : ∀ p q, ¬ Red A ℓ S p q := hred
    have hc : (S.erase i).card + 1 = n := by rw [card_erase_of_mem hi]; omega
    have hlt : (S.erase i).card < n := by omega
    have b1 := bound_label0 n IH A hA (S.erase i) hlt ℓ (free_X A ℓ S hS hred' i)
    have b2 := bound_label0 n IH (lcA A i) (lcA_isGraph A hA i) (S.erase i) hlt (lcL A ℓ i)
      (free_D A hA ℓ S hS hred' i hi)
    have b3 := bound_label0 n IH (pvA A i j) (pvA_isGraph A hA i j) (S.erase i) hlt
      (pvL A ℓ i j) (free_Y A hA ℓ S hS hred' i j hi hj hij hadj)
    have h3 := three_branches A hA ℓ S i j hi hj hij hadj
    have hΦ := Φ_succ_le (S.erase i).card
    rw [hc] at hΦ
    omega

/-- `thm:main` (lower bound), in the general ambient form: for a graph on a finite set `S` without
isolated vertices and every prescription `ℓ`, `N_ℓ(G[S]) ≥ F(|S|)`. -/
theorem main_bound (A : α → α → ZMod 2) (hA : IsGraph A) (S : Finset α) (hS : NoIso A S)
    (ℓ : α → ZMod 2) : F S.card ≤ NS A ℓ S := by
  have h := main_Φ S.card A hA S rfl hS ℓ
  have h1 : S.card ≠ 1 := by
    intro h1
    obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    obtain ⟨u, hu, hvu⟩ := hS v (mem_singleton_self v)
    rw [mem_singleton] at hu; subst hu; exact hvu (hA.diag _)
  rw [Φ_eq_two_mul_F _ h1] at h
  omega

end Fs
end ParitySets

#print axioms ParitySets.Fs.twoN
#print axioms ParitySets.Fs.branchX
#print axioms ParitySets.Fs.branchD
#print axioms ParitySets.Fs.branchY
#print axioms ParitySets.Fs.three_branches
#print axioms ParitySets.Fs.NS_iso
#print axioms ParitySets.Fs.pair_leaf
#print axioms ParitySets.Fs.pair_twin
#print axioms ParitySets.Fs.pair_leaf_iso
#print axioms ParitySets.Fs.pair_twin_iso
#print axioms ParitySets.Fs.free_X
#print axioms ParitySets.Fs.free_D
#print axioms ParitySets.Fs.free_Y
#print axioms ParitySets.Fs.main_Φ
#print axioms ParitySets.Fs.main_bound
