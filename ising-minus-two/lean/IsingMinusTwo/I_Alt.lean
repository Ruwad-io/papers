import Mathlib

/-!
# Article I — `lem:alt` (alternating paths), complete proof

Vectors of `ℤ^k` are functions `α → ℤ` (`α` a finite set of axes). A *port vector* is `± e_u`,
a *non-port vector* is `± e_u ± e_w` with `u ≠ w`; `Q(s) = ‖Σ_i s_i v_i‖²`.

`lem_alt` is the statement of the article: for every `s ∈ {±1}^ι` and every port `p` there is
`s'` with `Q(s') ≤ Q(s)`, `s'_p ≠ s_p`, and `s'` differs from `s` on at most one other port
(and arbitrarily on non-ports).

The proof is not the path-in-the-pairing-graph argument of the paper but an equivalent
induction on the number of non-ports (`alt_core`): if the incidence of `p` is "unpaired"
(`ε S_u ≥ 1`) flip `p` alone; otherwise some other incidence at `u` has the opposite value; if it
belongs to a port, flip both; if it belongs to a non-port `j`, the pair `p, j` behaves like a
single port sitting at the other axis of `j`, and we recurse with one non-port less.
-/

namespace IsingMinusTwo.Alt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `‖x‖² = Σ_u x_u²`. -/
def normSq (x : α → ℤ) : ℤ := ∑ u, x u ^ 2

/-- `e_u` scaled by `ε`. -/
def sgl (u : α) (ε : ℤ) : α → ℤ := fun x => if x = u then ε else 0

def IsPortVec (v : α → ℤ) : Prop := ∃ u ε, (ε = 1 ∨ ε = -1) ∧ v = sgl u ε

def IsNonportVec (v : α → ℤ) : Prop :=
  ∃ u w ε δ, u ≠ w ∧ (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧ v = sgl u ε + sgl w δ

lemma normSq_sub_two_sgl (S : α → ℤ) (u : α) (ε : ℤ) :
    normSq (S - 2 • sgl u ε) = normSq S - 4 * ε * S u + 4 * ε ^ 2 := by
  have : ∀ x, (S - 2 • sgl u ε) x ^ 2 = S x ^ 2 + (if x = u then 4 * ε ^ 2 - 4 * ε * S u else 0) := by
    intro x
    simp only [Pi.sub_apply, Pi.smul_apply, sgl, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring
  unfold normSq
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma sq_one {ε : ℤ} (h : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases h with rfl | rfl <;> norm_num

/-- Core of `lem:alt`, on vectors already multiplied by their spins. -/
theorem alt_core {ι : Type*} [DecidableEq ι] (w : ι → α → ℤ) (Pt : Finset ι)
    (hP : ∀ i ∈ Pt, IsPortVec (w i)) :
    ∀ (n : ℕ) (N : Finset ι), N.card = n → (∀ i ∈ N, IsNonportVec (w i)) →
    ∀ p : α → ℤ, IsPortVec p →
    ∃ F ⊆ N, ∃ Q ⊆ Pt, Q.card ≤ 1 ∧
      normSq ((p + ∑ i ∈ Pt, w i + ∑ i ∈ N, w i) - 2 • (p + ∑ i ∈ Q, w i + ∑ i ∈ F, w i)) ≤
        normSq (p + ∑ i ∈ Pt, w i + ∑ i ∈ N, w i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hNc hN p hp
  obtain ⟨u, ε, hε, rfl⟩ := hp
  set S := sgl u ε + ∑ i ∈ Pt, w i + ∑ i ∈ N, w i with hS
  by_cases hcase : 1 ≤ ε * S u
  · refine ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, by simp, ?_⟩
    simp only [Finset.sum_empty, add_zero]
    rw [normSq_sub_two_sgl]
    have := sq_one hε
    nlinarith
  · push Not at hcase
    -- some other incidence at `u` has value `-ε`
    have hSu : S u = ε + ∑ i ∈ Pt, w i u + ∑ i ∈ N, w i u := by
      simp [hS, sgl, Finset.sum_apply]
    have hεε := sq_one hε
    have hneg : ε * (∑ i ∈ Pt, w i u) + ε * (∑ i ∈ N, w i u) < 0 := by
      rw [hSu] at hcase; nlinarith
    by_cases hPt : ∃ i ∈ Pt, ε * w i u < 0
    · obtain ⟨i, hi, hiu⟩ := hPt
      obtain ⟨u', ε', hε', hw⟩ := hP i hi
      have hu' : u' = u := by
        by_contra h; rw [hw] at hiu; simp [sgl, Ne.symm h] at hiu
      subst hu'
      have hε'' : ε' = -ε := by
        rw [hw] at hiu; simp [sgl] at hiu
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp_all
      refine ⟨∅, Finset.empty_subset _, {i}, by simpa using hi, by simp, ?_⟩
      have : sgl u' ε + ∑ j ∈ ({i} : Finset ι), w j + ∑ j ∈ (∅ : Finset ι), w j = 0 := by
        funext x; simp [hw, sgl, hε'']; split_ifs <;> ring
      rw [this]; simp
    · push Not at hPt
      have hPtnn : 0 ≤ ε * (∑ i ∈ Pt, w i u) := by
        rw [Finset.mul_sum]; exact Finset.sum_nonneg hPt
      have hNex : ∃ j ∈ N, ε * w j u < 0 := by
        by_contra h; push Not at h
        have : 0 ≤ ε * (∑ i ∈ N, w i u) := by rw [Finset.mul_sum]; exact Finset.sum_nonneg h
        linarith
      obtain ⟨j, hj, hju⟩ := hNex
      obtain ⟨u1, u2, ε1, ε2, hu12, hε1, hε2, hw⟩ := hN j hj
      -- the other incidence of `j` becomes the new port `p'`
      obtain ⟨p', hp', hpp'⟩ : ∃ p', IsPortVec p' ∧ sgl u ε + w j = p' := by
        by_cases h1 : u1 = u
        · subst h1
          have : ε1 = -ε := by
            rw [hw] at hju; simp [sgl, hu12] at hju
            rcases hε with rfl | rfl <;> rcases hε1 with rfl | rfl <;> simp_all
          refine ⟨sgl u2 ε2, ⟨u2, ε2, hε2, rfl⟩, ?_⟩
          funext x; simp only [hw, Pi.add_apply, sgl, this]; split_ifs <;> ring
        · have h2 : u2 = u := by
            by_contra h2; rw [hw] at hju; simp [sgl, Ne.symm h1, Ne.symm h2] at hju
          subst h2
          have : ε2 = -ε := by
            rw [hw] at hju; simp [sgl, Ne.symm hu12] at hju
            rcases hε with rfl | rfl <;> rcases hε2 with rfl | rfl <;> simp_all
          refine ⟨sgl u1 ε1, ⟨u1, ε1, hε1, rfl⟩, ?_⟩
          funext x; simp only [hw, Pi.add_apply, sgl, this]; split_ifs <;> ring
      have hcard : (N.erase j).card < n := by
        rw [Finset.card_erase_of_mem hj, ← hNc]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨j, hj⟩) one_pos
      obtain ⟨F', hF', Q, hQ, hQc, hle⟩ := ih _ hcard (N.erase j) rfl
        (fun i hi => hN i (Finset.mem_of_mem_erase hi)) p' hp'
      have hjF' : j ∉ F' := fun h => by simpa using hF' h
      refine ⟨insert j F', ?_, Q, hQ, hQc, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hj
        · exact Finset.mem_of_mem_erase (hF' hx)
      have hSeq : p' + ∑ i ∈ Pt, w i + ∑ i ∈ N.erase j, w i = S := by
        rw [hS, ← Finset.add_sum_erase N w hj, ← hpp']; abel
      have hFeq : p' + ∑ i ∈ Q, w i + ∑ i ∈ F', w i =
          sgl u ε + ∑ i ∈ Q, w i + ∑ i ∈ insert j F', w i := by
        rw [Finset.sum_insert hjF', ← hpp']; abel
      rw [hSeq, hFeq] at hle
      exact hle

/-- `Q(s) = ‖Σ_i s_i v_i‖²`. -/
def Qf {ι : Type*} [Fintype ι] (v : ι → α → ℤ) (s : ι → ℤ) : ℤ := normSq (∑ i, s i • v i)

lemma isPortVec_smul {v : α → ℤ} (h : IsPortVec v) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    IsPortVec (s • v) := by
  obtain ⟨u, ε, hε, rfl⟩ := h
  refine ⟨u, s * ε, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · funext x; simp only [sgl, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma isNonportVec_smul {v : α → ℤ} (h : IsNonportVec v) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    IsNonportVec (s • v) := by
  obtain ⟨u, w, ε, δ, huw, hε, hδ, rfl⟩ := h
  refine ⟨u, w, s * ε, s * δ, huw, ?_, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · rcases hs with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · funext x; simp [sgl]; split_ifs <;> simp [mul_add]

/-- **`lem:alt` (alternating paths).** Let `v_i = ± e_{u_i}` for the ports `i ∈ P` and
`v_i = ± e_{u_i} ± e_{w_i}` (`u_i ≠ w_i`) for the other indices, and `Q(s) = ‖Σ s_i v_i‖²`.
For every `s ∈ {±1}^ι` and every port `p` there is `s' ∈ {±1}^ι` with `Q(s') ≤ Q(s)`,
`s'_p ≠ s_p`, and at most one port other than `p` on which `s'` differs from `s`.
(Faithful; the article's "and on some non-ports" puts no constraint.) -/
theorem lem_alt {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → α → ℤ) (P : Finset ι)
    (hP : ∀ i ∈ P, IsPortVec (v i)) (hN : ∀ i ∉ P, IsNonportVec (v i))
    (s : ι → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (p : ι) (hp : p ∈ P) :
    ∃ s' : ι → ℤ, (∀ i, s' i = 1 ∨ s' i = -1) ∧ Qf v s' ≤ Qf v s ∧ s' p ≠ s p ∧
      (P.filter fun i => i ≠ p ∧ s' i ≠ s i).card ≤ 1 := by
  set w : ι → α → ℤ := fun i => s i • v i with hwdef
  have hPw : ∀ i ∈ P.erase p, IsPortVec (w i) :=
    fun i hi => isPortVec_smul (hP i (Finset.mem_of_mem_erase hi)) (hs i)
  have hNw : ∀ i ∈ Pᶜ, IsNonportVec (w i) :=
    fun i hi => isNonportVec_smul (hN i (by simpa using hi)) (hs i)
  obtain ⟨F, hF, Q, hQ, hQc, hle⟩ := alt_core w (P.erase p) hPw _ Pᶜ rfl hNw (w p)
    (isPortVec_smul (hP p hp) (hs p))
  set Fl : Finset ι := insert p (Q ∪ F) with hFl
  have hpQ : p ∉ Q := fun h => by simpa using hQ h
  have hpF : p ∉ F := fun h => by simpa [hp] using hF h
  have hQF : Disjoint Q F := by
    rw [Finset.disjoint_left]; intro x hxQ hxF
    have := hF hxF; have := hQ hxQ; simp_all
  refine ⟨fun i => if i ∈ Fl then -s i else s i, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · rcases hs i with h | h <;> simp [h]
    · exact hs i
  · have htot : ∑ i, s i • v i = w p + ∑ i ∈ P.erase p, w i + ∑ i ∈ Pᶜ, w i := by
      rw [Finset.add_sum_erase P w hp, Finset.sum_add_sum_compl]
    have hflip : ∑ i, (if i ∈ Fl then -s i else s i) • v i =
        ∑ i, s i • v i - 2 • (w p + ∑ i ∈ Q, w i + ∑ i ∈ F, w i) := by
      have h1 : ∑ i, (if i ∈ Fl then -s i else s i) • v i =
          ∑ i, s i • v i - 2 • ∑ i ∈ Fl, w i := by
        have hpt : ∀ i, (if i ∈ Fl then -s i else s i) • v i =
            s i • v i - 2 • (if i ∈ Fl then w i else 0) := by
          intro i; split_ifs
          · simp only [hwdef, neg_smul]; abel
          · simp
        simp only [hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_ite_mem,
          Finset.univ_inter]
      rw [h1, hFl, Finset.sum_insert (by simp [hpQ, hpF]), Finset.sum_union hQF]
      abel
    unfold Qf
    rw [hflip, htot]
    exact hle
  · have : p ∈ Fl := by simp [hFl]
    simp only [this, if_true]
    rcases hs p with h | h <;> rw [h] <;> norm_num
  · refine le_trans (Finset.card_le_card ?_) hQc
    intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨hiP, hip, hne⟩ := hi
    have hiFl : i ∈ Fl := by by_contra h; simp [h] at hne
    rw [hFl, Finset.mem_insert, Finset.mem_union] at hiFl
    rcases hiFl with h | h | h
    · exact absurd h hip
    · exact h
    · have := hF h; simp [hiP] at this

end IsingMinusTwo.Alt

#print axioms IsingMinusTwo.Alt.alt_core
#print axioms IsingMinusTwo.Alt.lem_alt
