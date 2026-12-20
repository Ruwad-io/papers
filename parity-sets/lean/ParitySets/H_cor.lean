import ParitySets.H_more

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ParitySets
namespace Fs

variable {α : Type*} [DecidableEq α]

/-! ## Coronas (`thm:corona`)

A graph is a corona `H ∘ K_1` iff it has a perfect matching `μ` (an involution without fixed points)
each edge `{v, μ v}` of which has an endpoint of degree one: taking that endpoint as `λ(u)` for the
other endpoint `u` gives the core `C` and the bijection `λ` of the paper, and conversely
`μ = λ ∪ λ⁻¹`. We use the matching form `IsCor`. -/

/-- `p` has `μ p` as its only neighbour in `S`. -/
def Pend (A : α → α → ZMod 2) (S : Finset α) (μ : α → α) (p : α) : Prop :=
  ∀ w ∈ S, A p w ≠ 0 ↔ w = μ p

/-- `G[S]` is a corona, with pendant matching `μ`. -/
def IsCor (A : α → α → ZMod 2) (S : Finset α) (μ : α → α) : Prop :=
  ∀ v ∈ S, μ v ∈ S ∧ μ v ≠ v ∧ μ (μ v) = v ∧ (Pend A S μ v ∨ Pend A S μ (μ v))

lemma pend_mono (A : α → α → ZMod 2) (S S' : Finset α) (μ : α → α) (p : α) (h : S' ⊆ S)
    (hp : Pend A S μ p) : Pend A S' μ p := fun w hw => hp w (h hw)

lemma cor_erase (A : α → α → ZMod 2) (S : Finset α) (μ : α → α) (hc : IsCor A S μ) (p : α)
    (hp : p ∈ S) : IsCor A ((S.erase p).erase (μ p)) μ := by
  have hsub : (S.erase p).erase (μ p) ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  intro v hv
  have hvS := hsub hv
  have hvp : v ≠ p := (mem_erase.1 (mem_of_mem_erase hv)).1
  have hvμ : v ≠ μ p := (mem_erase.1 hv).1
  obtain ⟨h1, h2, h3, h4⟩ := hc v hvS
  refine ⟨mem_erase.2 ⟨fun h => hvp ?_, mem_erase.2 ⟨fun h => hvμ ?_, h1⟩⟩, h2, h3, ?_⟩
  · rw [← h3, h, (hc p hp).2.2.1]
  · rw [← h3, h]
  · rcases h4 with h | h
    · exact Or.inl (pend_mono A S _ μ v hsub h)
    · exact Or.inr (pend_mono A S _ μ _ hsub h)

lemma cor_noIso (A : α → α → ZMod 2) (hA : IsGraph A) (S : Finset α) (μ : α → α)
    (hc : IsCor A S μ) : NoIso A S := by
  intro v hv
  obtain ⟨h1, _, h3, h4⟩ := hc v hv
  refine ⟨μ v, h1, ?_⟩
  rcases h4 with h | h
  · exact (h (μ v) h1).2 rfl
  · rw [hA.symm]; exact (h v hv).2 h3.symm

/-- labels `1` on a pendant endpoint of every matching edge. -/
def CorL (A : α → α → ZMod 2) (S : Finset α) (μ : α → α) (ℓ : α → ZMod 2) : Prop :=
  IsCor A S μ ∧ ∀ v ∈ S, (Pend A S μ v ∧ ℓ v = 1) ∨ (Pend A S μ (μ v) ∧ ℓ (μ v) = 1)

/-- `lem:coronacount`, the case used for `thm:corona` ("if" direction, and more): if a pendant
endpoint of every matching edge has label `1` (whatever the other labels), then
`N_ℓ(G) = 2^{|C|}`. -/
theorem corona_count (A : α → α → ZMod 2) (hA : IsGraph A) (n : ℕ) :
    ∀ (S : Finset α) (μ : α → α) (ℓ : α → ZMod 2), S.card = 2 * n → CorL A S μ ℓ →
      NS A ℓ S = 2 ^ n := by
  induction n with
  | zero =>
    intro S μ ℓ hS _
    rw [mul_zero, card_eq_zero] at hS; subst hS; exact NS_empty A ℓ
  | succ n ih =>
    intro S μ ℓ hS hcl
    obtain ⟨hc, hl⟩ := hcl
    obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
    -- a pendant endpoint `p` of label `1`, with partner `z = μ p`
    obtain ⟨p, hpS, hpend, hp1⟩ : ∃ p ∈ S, Pend A S μ p ∧ ℓ p = 1 := by
      rcases hl v hv with h | h
      · exact ⟨v, hv, h⟩
      · exact ⟨μ v, (hc v hv).1, h⟩
    obtain ⟨hzS, hzp, hzz, _⟩ := hc p hpS
    have hred : RedLeaf A ℓ S p (μ p) := ⟨hpS, hzS, Ne.symm hzp, hpend, hp1⟩
    rw [pair_leaf A hA ℓ S p (μ p) hred]
    set R := (S.erase p).erase (μ p)
    have hRsub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hRc : R.card = 2 * n := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hzp, hzS⟩), card_erase_of_mem hpS]; omega
    have hcR := cor_erase A S μ hc p hpS
    -- the pendant endpoints of `R` are not adjacent to `μ p`
    have hpz : ∀ q ∈ R, Pend A S μ q → A (μ p) q = 0 := by
      intro q hq hqp
      have hqS := hRsub hq
      have hμq : μ q ≠ μ p := by
        intro h
        have : q = p := by rw [← (hc q hqS).2.2.1, h, hzz]
        exact (mem_erase.1 (mem_of_mem_erase hq)).1 this
      rw [hA.symm]
      by_contra hne
      exact (Ne.symm hμq) ((hqp (μ p) hzS).1 hne)
    have h1 : NS A ℓ R = 2 ^ n := by
      refine ih R μ ℓ hRc ⟨hcR, fun w hw => ?_⟩
      rcases hl w (hRsub hw) with h | h
      · exact Or.inl ⟨pend_mono A S R μ w hRsub h.1, h.2⟩
      · exact Or.inr ⟨pend_mono A S R μ _ hRsub h.1, h.2⟩
    have h2 : NS A (fun v => ℓ v + A (μ p) v) R = 2 ^ n := by
      refine ih R μ _ hRc ⟨hcR, fun w hw => ?_⟩
      rcases hl w (hRsub hw) with h | h
      · exact Or.inl ⟨pend_mono A S R μ w hRsub h.1, by simp [h.2, hpz w hw h.1]⟩
      · have hμw : μ w ∈ R := (hcR w hw).1
        exact Or.inr ⟨pend_mono A S R μ _ hRsub h.1, by simp [h.2, hpz _ hμw h.1]⟩
    rw [h1, h2, pow_succ]; ring

lemma NS_pend (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (p z : α)
    (hp : p ∈ S) (hz : z ∈ S) (hpz : p ≠ z) (hN : ∀ w ∈ S, A p w ≠ 0 ↔ w = z) (hl : ℓ p = 0) :
    NS A ℓ S = NS A ℓ (S.erase p) + NS A ℓ ((S.erase p).erase z) := by
  classical
  have hzS' : z ∈ S.erase p := mem_erase.2 ⟨Ne.symm hpz, hz⟩
  have e0 : ((S.erase p).powerset.filter (fun T => adm A ℓ (put 0 p T))).card
      = NS A ℓ (S.erase p) := by unfold NS Sol; simp [put]
  have e1 : ((S.erase p).powerset.filter (fun T => adm A ℓ (put 1 p T))).card
      = NS A ℓ ((S.erase p).erase z) := by
    rw [← branchX A ℓ (S.erase p) z hzS', Sol, filter_filter]
    congr 1
    refine filter_congr fun T hT => ?_
    have hpT : p ∉ T := fun h => by simpa using mem_powerset.1 hT h
    have hTS : T ⊆ S := (mem_powerset.1 hT).trans (erase_subset _ _)
    have hkp : ∀ k ∈ T, A k p = if k = z then 1 else 0 := by
      intro k hk
      have hkS := hTS hk
      rw [hA.symm]
      by_cases h : k = z
      · rw [if_pos h]; exact z_ne_zero _ ((hN k hkS).2 h)
      · rw [if_neg h]; by_contra hne; exact h ((hN k hkS).1 hne)
    have hsp : sdeg A T p = if z ∈ T then 1 else 0 := by
      unfold sdeg
      rw [← sum_filter_add_sum_filter_not T (fun k => k = z)]
      have e1 : ∑ k ∈ T.filter (fun k => ¬ k = z), A p k = 0 :=
        sum_eq_zero fun k hk => by
          rw [hA.symm, hkp k (mem_filter.1 hk).1, if_neg (mem_filter.1 hk).2]
      rw [e1, add_zero]
      by_cases hzT : z ∈ T
      · have : T.filter (fun k => k = z) = {z} := by
          ext k; simp only [mem_filter, mem_singleton]; constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨hzT, rfl⟩
        rw [this, sum_singleton, if_pos hzT, hA.symm, hkp z hzT, if_pos rfl]
      · have : T.filter (fun k => k = z) = ∅ := by
          ext k; simp only [mem_filter, notMem_empty, iff_false, not_and]; rintro hk rfl; exact hzT hk
        rw [this, sum_empty, if_neg hzT]
    rw [admPut1 A hA ℓ p T hpT, hsp, hl]
    simp only [true_implies]
    unfold CX
    constructor
    · rintro ⟨h1, h2⟩
      have hzT : z ∉ T := fun h => by rw [if_pos h] at h2; exact absurd h2 (by decide)
      refine ⟨fun k hk => ?_, hzT⟩
      have := h1 k hk
      rwa [hkp k hk, if_neg (fun h : k = z => hzT (h ▸ hk)), mul_zero, add_zero] at this
    · rintro ⟨h1, hzT⟩
      refine ⟨fun k hk => ?_, by rw [if_neg hzT]⟩
      rw [hkp k hk, if_neg (fun h : k = z => hzT (h ▸ hk)), mul_zero, add_zero]; exact h1 k hk
  rw [NS, Sol, card_split S p, card_bit S p hp, card_bit S p hp, e0, e1]

lemma Φ_lt_succ (m : ℕ) : Φ m < Φ (m + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [Φ_even, Φ_odd, pow_succ]; have : 0 < 2 ^ k := by positivity
    omega
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Φ_even, Φ_odd, pow_succ, pow_succ]
    have : 0 < 2 ^ k := by positivity
    omega

/-- In an extremal pair, a pendant vertex `p` of label `0` (neighbour `z`) forces `ℓ_z = 1` and
`N(z) = {p}`, provided `G - p - z` has no isolated vertex (the step of `lem:coronacount` used in the
proof of `thm:corona`). -/
lemma pend0 (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S : Finset α) (p z : α)
    (hp : p ∈ S) (hz : z ∈ S) (hpz : p ≠ z) (hN : ∀ w ∈ S, A p w ≠ 0 ↔ w = z) (hl : ℓ p = 0)
    (hext : Ext A ℓ S) (hR : NoIso A ((S.erase p).erase z)) :
    ℓ z = 1 ∧ ∀ w ∈ S, A z w ≠ 0 ↔ w = p := by
  have hdec := NS_pend A hA ℓ S p z hp hz hpz hN hl
  have hzS' : z ∈ S.erase p := mem_erase.2 ⟨Ne.symm hpz, hz⟩
  have hc1 : (S.erase p).card = ((S.erase p).erase z).card + 1 := (card_erase_add_one hzS').symm
  have hc2 : S.card = ((S.erase p).erase z).card + 2 := by rw [← card_erase_add_one hp, hc1]
  have hΦ : Φ S.card = 2 * Φ ((S.erase p).erase z).card := by rw [hc2, Φ_add_two]
  have bR := main_Φ _ A hA ((S.erase p).erase z) rfl hR ℓ
  unfold Ext at hext
  have hNz : ∀ w ∈ S, A z w ≠ 0 ↔ w = p := by
    intro w hw
    constructor
    · intro hzw
      by_contra hwp
      have hno : NoIso A (S.erase p) := by
        intro v hv
        by_cases hvz : v = z
        · subst hvz; exact ⟨w, mem_erase.2 ⟨hwp, hw⟩, hzw⟩
        · obtain ⟨u, hu, huv⟩ := hR v (mem_erase.2 ⟨hvz, hv⟩)
          exact ⟨u, mem_of_mem_erase hu, huv⟩
      have b1 := main_Φ _ A hA (S.erase p) rfl hno ℓ
      rw [hc1] at b1
      have := Φ_lt_succ ((S.erase p).erase z).card
      omega
    · rintro rfl; rw [hA.symm]; exact (hN z hz).2 rfl
  refine ⟨?_, hNz⟩
  have hiso : ∀ u ∈ S.erase p, A z u = 0 := by
    intro u hu
    by_contra hne
    exact (mem_erase.1 hu).1 ((hNz u (mem_of_mem_erase hu)).1 hne)
  have h1 := NS_iso_one A hA ℓ (S.erase p) z hzS' hiso
  rw [h1] at hdec
  by_contra hz1
  have hz0 : ℓ z = 0 := by rcases zmod2_cases (ℓ z) with h | h; exact h; exact absurd h hz1
  rw [if_pos hz0] at hdec
  have := Φ_pos ((S.erase p).erase z).card
  omega

/-- the matching `μ` extended by the edge `{i, j}`. -/
def swapM (i j : α) (μ : α → α) (v : α) : α := if v = i then j else if v = j then i else μ v

lemma swapM_i (i j : α) (μ : α → α) : swapM i j μ i = j := by simp [swapM]
lemma swapM_j (i j : α) (μ : α → α) (h : i ≠ j) : swapM i j μ j = i := by simp [swapM, Ne.symm h]
lemma swapM_o (i j : α) (μ : α → α) (v : α) (hi : v ≠ i) (hj : v ≠ j) : swapM i j μ v = μ v := by
  simp [swapM, hi, hj]

/-- `thm:corona` ("only if"): an extremal graph for `ℓ ≡ 1` with an even number of vertices and no
isolated vertex is a corona. -/
theorem corona_onlyif (A : α → α → ZMod 2) (hA : IsGraph A) (n : ℕ) :
    ∀ S : Finset α, S.card = 2 * n → NoIso A S → Ext A (fun _ => 1) S → ∃ μ, IsCor A S μ := by
  classical
  induction n with
  | zero =>
    intro S hS _ _
    rw [mul_zero, card_eq_zero] at hS; subst hS
    exact ⟨id, fun v hv => absurd hv (notMem_empty v)⟩
  | succ n ih =>
    intro S hS hno hext
    obtain ⟨i, j, hred⟩ := equality_even_has_red A hA _ S hno (by omega) ⟨n + 1, by omega⟩ hext
    rcases hred with hL | hT
    swap
    · exact absurd rfl hT.2.2.2.2
    obtain ⟨hi, hj, hij, hN, _⟩ := hL
    set R := (S.erase i).erase j
    set c : α → ZMod 2 := fun v => A j v
    have hRsub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hRc : R.card + 2 = S.card := by
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hj⟩), card_erase_of_mem hi]; omega
    have hpair := pair_leaf A hA (fun _ => (1 : ZMod 2)) S i j ⟨hi, hj, hij, hN, rfl⟩
    have hciso := pair_leaf_iso A hA (fun _ => (1 : ZMod 2)) S hno i j ⟨hi, hj, hij, hN, rfl⟩
    have heq := (equality_pair A hA (fun _ => 1) c S R hRc hpair hciso).1 hext
    obtain ⟨hpar, ⟨_, hw⟩, hE1, hE2⟩ := heq
    -- no isolated vertex in `R`
    have hu0 : ((Iso A R).filter (fun _ => (1 : ZMod 2) = 0)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro _ _; decide
    have hw' : ((Iso A R).filter (fun _ => ¬ (1 : ZMod 2) = 0)).card = (Iso A R).card := by
      congr 1; exact filter_true_of_mem fun _ _ => by decide
    rw [hu0, hw'] at hw
    have hsub : Iso A R ⊆ R := filter_subset _ _
    have hcard : (R \ Iso A R).card + (Iso A R).card = R.card := by
      rw [card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (card_le_card hsub)
    have hI0 : Iso A R = ∅ := by
      rw [← card_eq_zero]
      rcases Nat.lt_or_ge (Iso A R).card 1 with h | h
      · omega
      · exfalso
        have h1 : (Iso A R).card = 1 := by omega
        rcases hpar with he | he
        · rw [h1] at he; exact absurd he (by decide)
        · rw [Nat.even_iff] at he; omega
    rw [hI0, sdiff_empty] at hE1 hE2
    have hnoR : NoIso A R := by
      have := noIso_sdiff A hA R; rwa [hI0, sdiff_empty] at this
    obtain ⟨μ, hμ⟩ := ih R (by omega) hnoR hE1
    -- the new matching
    refine ⟨swapM i j μ, ?_⟩
    have hiR : ∀ v ∈ R, v ≠ i ∧ v ≠ j := fun v hv =>
      ⟨(mem_erase.1 (mem_of_mem_erase hv)).1, (mem_erase.1 hv).1⟩
    have hAi : ∀ v ∈ R, A i v = 0 := fun v hv => by
      by_contra h; exact (hiR v hv).2 ((hN v (hRsub hv)).1 h)
    -- pendants of `R` become pendants of `S`
    have key : ∀ q ∈ R, Pend A R μ q →
        Pend A S (swapM i j μ) q ∨ Pend A S (swapM i j μ) (μ q) := by
      intro q hq hpq
      obtain ⟨hqi, hqj⟩ := hiR q hq
      obtain ⟨hzR, hzq, hzz, _⟩ := hμ q hq
      obtain ⟨hzi, hzj⟩ := hiR (μ q) hzR
      by_cases hjq : A j q = 0
      · left
        intro w hw
        rw [swapM_o i j μ q hqi hqj]
        by_cases hwR : w ∈ R
        · exact hpq w hwR
        · have : w = i ∨ w = j := by
            by_contra h; push Not at h
            exact hwR (mem_erase.2 ⟨h.2, mem_erase.2 ⟨h.1, hw⟩⟩)
          rcases this with rfl | rfl
          · rw [hA.symm, hAi q hq]; simp [Ne.symm hzi]
          · rw [hA.symm, hjq]; simp [Ne.symm hzj]
      · right
        have hc0 : (fun v => (1 : ZMod 2) + c v) q = 0 := by
          simp only [c, z_ne_zero _ hjq]; decide
        have hnoRR : NoIso A ((R.erase q).erase (μ q)) :=
          cor_noIso A hA _ μ (cor_erase A R μ hμ q hq)
        obtain ⟨hz1, hNz⟩ := pend0 A hA _ R q (μ q) hq hzR (Ne.symm hzq) hpq hc0 hE2 hnoRR
        have hjz : A j (μ q) = 0 := by
          simp only [c] at hz1
          revert hz1; generalize A j (μ q) = a; revert a; decide
        intro w hw
        rw [swapM_o i j μ (μ q) hzi hzj, hzz]
        by_cases hwR : w ∈ R
        · exact hNz w hwR
        · have : w = i ∨ w = j := by
            by_contra h; push Not at h
            exact hwR (mem_erase.2 ⟨h.2, mem_erase.2 ⟨h.1, hw⟩⟩)
          rcases this with rfl | rfl
          · rw [hA.symm, hAi _ hzR]; simp [Ne.symm hqi]
          · rw [hA.symm, hjz]; simp [Ne.symm hqj]
    intro v hv
    by_cases hvi : v = i
    · rw [hvi, swapM_i, swapM_j i j μ hij]
      exact ⟨hj, Ne.symm hij, rfl, Or.inl (fun w hw => by rw [swapM_i]; exact hN w hw)⟩
    by_cases hvj : v = j
    · rw [hvj, swapM_j i j μ hij, swapM_i]
      exact ⟨hi, hij, rfl, Or.inr (fun w hw => by rw [swapM_i]; exact hN w hw)⟩
    · have hvR : v ∈ R := mem_erase.2 ⟨hvj, mem_erase.2 ⟨hvi, hv⟩⟩
      obtain ⟨hzR, hzv, hzz, hpd⟩ := hμ v hvR
      obtain ⟨hzi, hzj⟩ := hiR _ hzR
      rw [swapM_o i j μ v hvi hvj, swapM_o i j μ (μ v) hzi hzj]
      refine ⟨hRsub hzR, hzv, hzz, ?_⟩
      rcases hpd with h | h
      · rcases key v hvR h with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
      · rcases key (μ v) hzR h with h' | h'
        · exact Or.inr h'
        · rw [hzz] at h'; exact Or.inl h'

/-- `thm:corona` (= `thm:corona-intro`): for a graph on an even number of vertices without
isolated vertices, `N_1(G) = 2^{n/2}` iff `G` is a corona (matching form `IsCor`). -/
theorem thm_corona (A : α → α → ZMod 2) (hA : IsGraph A) (S : Finset α) (n : ℕ)
    (hS : S.card = 2 * n) (hno : NoIso A S) :
    NS A (fun _ => 1) S = 2 ^ n ↔ ∃ μ, IsCor A S μ := by
  constructor
  · intro h
    refine corona_onlyif A hA n S hS hno ?_
    unfold Ext; rw [h, hS, Φ_even]; ring
  · rintro ⟨μ, hμ⟩
    refine corona_count A hA n S μ _ hS ⟨hμ, fun v hv => ?_⟩
    rcases (hμ v hv).2.2.2 with h | h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

/-- The paper's definition: `V(G) = C ⊔ L` with a bijection `λ : C → L` and `N(λ(u)) = {u}`. -/
def IsCorona (A : α → α → ZMod 2) (S : Finset α) : Prop :=
  ∃ C ⊆ S, ∃ lam : α → α, (∀ u ∈ C, lam u ∈ S ∧ lam u ∉ C) ∧
    (∀ u ∈ C, ∀ u' ∈ C, lam u = lam u' → u = u') ∧ (∀ w ∈ S, w ∉ C → ∃ u ∈ C, lam u = w) ∧
    (∀ u ∈ C, ∀ w ∈ S, A (lam u) w ≠ 0 ↔ w = u)

/-- The paper's coronas are exactly the graphs with a pendant perfect matching. -/
theorem isCorona_iff (A : α → α → ZMod 2) (S : Finset α) : IsCorona A S ↔ ∃ μ, IsCor A S μ := by
  classical
  constructor
  · rintro ⟨C, hCS, lam, h1, h2, h3, h4⟩
    let μ0 : α → α := fun v => if v ∈ C then lam v else if h : ∃ u ∈ C, lam u = v then h.choose else v
    have m1 : ∀ v ∈ C, μ0 v = lam v := fun v hv => by simp only [μ0, if_pos hv]
    have m2 : ∀ v, v ∉ C → ∀ h : ∃ u ∈ C, lam u = v, μ0 v ∈ C ∧ lam (μ0 v) = v := by
      intro v hv h
      simp only [μ0, if_neg hv, dif_pos h]
      exact h.choose_spec
    refine ⟨μ0, fun v hv => ?_⟩
    by_cases hvC : v ∈ C
    · have hlv : lam v ∉ C := (h1 v hvC).2
      obtain ⟨hm, hml⟩ := m2 (lam v) hlv ⟨v, hvC, rfl⟩
      have hback : μ0 (lam v) = v := h2 _ hm _ hvC hml
      rw [m1 v hvC, hback]
      refine ⟨(h1 v hvC).1, fun h => hlv (by rw [h]; exact hvC), rfl, Or.inr ?_⟩
      intro w hw
      rw [hback]
      exact h4 v hvC w hw
    · obtain ⟨hm, hml⟩ := m2 v hvC (h3 v hv hvC)
      rw [m1 _ hm, hml]
      refine ⟨hCS hm, fun h => hvC (h ▸ hm), rfl, Or.inl ?_⟩
      intro w hw
      have := h4 _ hm w hw
      rwa [hml] at this
  · rintro ⟨μ, hμ⟩
    let r : α → α → Prop := WellOrderingRel
    let P : α → Prop := fun x => Pend A S μ x
    let Q : α → Prop := fun v => P (μ v) ∧ (P v → r v (μ v))
    have hpair : ∀ v ∈ S, (Q v ↔ ¬ Q (μ v)) := by
      intro v hv
      obtain ⟨_, hne, hμμ, hp⟩ := hμ v hv
      have htri := trichotomous_of r v (μ v)
      have hasym : r v (μ v) → ¬ r (μ v) v := asymm_of r
      have hR : r v (μ v) ∨ r (μ v) v := by
        rcases htri with h | h | h
        · exact Or.inl h
        · exact absurd h.symm hne
        · exact Or.inr h
      simp only [Q, hμμ]
      change P (μ v) ∧ (P v → r v (μ v)) ↔ ¬(P v ∧ (P (μ v) → r (μ v) v))
      have hp' : P v ∨ P (μ v) := hp
      clear_value P r Q
      generalize P v = a at *
      generalize P (μ v) = b at *
      generalize r v (μ v) = R1 at *
      generalize r (μ v) v = R2 at *
      tauto
    refine ⟨S.filter Q, filter_subset _ _, μ, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [mem_filter] at hu
      refine ⟨(hμ u hu.1).1, fun h => ?_⟩
      rw [mem_filter] at h
      exact ((hpair u hu.1).1 hu.2) h.2
    · intro u hu u' hu' h
      rw [← (hμ u (mem_filter.1 hu).1).2.2.1, h, (hμ u' (mem_filter.1 hu').1).2.2.1]
    · intro w hw hwC
      refine ⟨μ w, ?_, (hμ w hw).2.2.1⟩
      rw [mem_filter] at hwC ⊢
      refine ⟨(hμ w hw).1, ?_⟩
      by_contra hc
      exact hwC ⟨hw, (hpair w hw).2 hc⟩
    · intro u hu w hw
      have := (mem_filter.1 hu).2.1 w hw
      rwa [(hμ u (mem_filter.1 hu).1).2.2.1] at this

/-- `thm:corona` with the paper's definition of a corona. Faithful. -/
theorem thm_corona' (A : α → α → ZMod 2) (hA : IsGraph A) (S : Finset α) (n : ℕ)
    (hS : S.card = 2 * n) (hno : NoIso A S) :
    NS A (fun _ => 1) S = 2 ^ n ↔ IsCorona A S := by
  rw [isCorona_iff]; exact thm_corona A hA S n hS hno

/-- From the paper's data `(C, λ)`, a pendant matching extending `λ`. -/
lemma cor_of_data (A : α → α → ZMod 2) (S C : Finset α) (hCS : C ⊆ S) (lam : α → α)
    (h1 : ∀ u ∈ C, lam u ∈ S ∧ lam u ∉ C) (h2 : ∀ u ∈ C, ∀ u' ∈ C, lam u = lam u' → u = u')
    (h3 : ∀ w ∈ S, w ∉ C → ∃ u ∈ C, lam u = w) (h4 : ∀ u ∈ C, ∀ w ∈ S, A (lam u) w ≠ 0 ↔ w = u) :
    ∃ μ, IsCor A S μ ∧ ∀ u ∈ C, μ u = lam u ∧ μ (lam u) = u := by
  classical
  let μ0 : α → α := fun v => if v ∈ C then lam v else if h : ∃ u ∈ C, lam u = v then h.choose else v
  have m1 : ∀ v ∈ C, μ0 v = lam v := fun v hv => by simp only [μ0, if_pos hv]
  have m2 : ∀ v, v ∉ C → ∀ h : ∃ u ∈ C, lam u = v, μ0 v ∈ C ∧ lam (μ0 v) = v := by
    intro v hv h
    simp only [μ0, if_neg hv, dif_pos h]
    exact h.choose_spec
  have m3 : ∀ u ∈ C, μ0 (lam u) = u := fun u hu => by
    obtain ⟨hm, hml⟩ := m2 (lam u) (h1 u hu).2 ⟨u, hu, rfl⟩
    exact h2 _ hm _ hu hml
  refine ⟨μ0, fun v hv => ?_, fun u hu => ⟨m1 u hu, m3 u hu⟩⟩
  by_cases hvC : v ∈ C
  · have hlv : lam v ∉ C := (h1 v hvC).2
    rw [m1 v hvC, m3 v hvC]
    refine ⟨(h1 v hvC).1, fun h => hlv (by rw [h]; exact hvC), rfl, Or.inr ?_⟩
    intro w hw
    rw [m3 v hvC]
    exact h4 v hvC w hw
  · obtain ⟨hm, hml⟩ := m2 v hvC (h3 v hv hvC)
    rw [m1 _ hm, hml]
    refine ⟨hCS hm, fun h => hvC (h ▸ hm), rfl, Or.inl ?_⟩
    intro w hw
    have := h4 _ hm w hw
    rwa [hml] at this

/-- `lem:coronacount`, "Consequently" part: for a corona with core `C` and every `ℓ`,
`N_ℓ(G) ≥ 2^{|C|} = F(|V|)`, with equality iff every `z ∈ Z = {u ∈ C : ℓ_{λ(u)} = 0}` has `ℓ_z = 1`
and no neighbour in `C`. Faithful (the sum formula itself is not formalised). -/
theorem coronacount_eq (A : α → α → ZMod 2) (hA : IsGraph A) (ℓ : α → ZMod 2) (S C : Finset α)
    (hCS : C ⊆ S) (lam : α → α)
    (h1 : ∀ u ∈ C, lam u ∈ S ∧ lam u ∉ C) (h2 : ∀ u ∈ C, ∀ u' ∈ C, lam u = lam u' → u = u')
    (h3 : ∀ w ∈ S, w ∉ C → ∃ u ∈ C, lam u = w) (h4 : ∀ u ∈ C, ∀ w ∈ S, A (lam u) w ≠ 0 ↔ w = u) :
    S.card = 2 * C.card ∧ 2 ^ C.card ≤ NS A ℓ S ∧
    (NS A ℓ S = 2 ^ C.card ↔ ∀ z ∈ C, ℓ (lam z) = 0 → (ℓ z = 1 ∧ ∀ w ∈ C, A z w = 0)) := by
  classical
  obtain ⟨μ, hμ, hμl⟩ := cor_of_data A S C hCS lam h1 h2 h3 h4
  have hcard : S.card = 2 * C.card := by
    have e : S \ C = C.image lam := by
      ext w; simp only [mem_sdiff, mem_image]
      constructor
      · rintro ⟨hw, hwC⟩; exact h3 w hw hwC
      · rintro ⟨u, hu, rfl⟩; exact (h1 u hu)
    have hi : (C.image lam).card = C.card := card_image_of_injOn (fun u hu u' hu' h => h2 u hu u' hu' h)
    have := card_sdiff_add_card_eq_card hCS
    rw [e, hi] at this; omega
  have hno := cor_noIso A hA S μ hμ
  refine ⟨hcard, ?_, ?_⟩
  · have := main_bound A hA S hno ℓ
    rw [hcard] at this
    unfold F at this; rw [if_pos (by omega), show 2 * C.card / 2 = C.card by omega] at this
    exact this
  constructor
  · intro heq z hz hl0
    have hext : Ext A ℓ S := by unfold Ext; rw [heq, hcard, Φ_even]; ring
    obtain ⟨hlS, hlC⟩ := h1 z hz
    have hpz : lam z ≠ z := fun h => hlC (by rw [h]; exact hz)
    have hnoRR : NoIso A ((S.erase (lam z)).erase z) := by
      have := cor_noIso A hA _ μ (cor_erase A S μ hμ (lam z) hlS)
      rwa [(hμl z hz).2] at this
    obtain ⟨hz1, hNz⟩ := pend0 A hA ℓ S (lam z) z hlS (hCS hz) hpz (h4 z hz) hl0 hext hnoRR
    refine ⟨hz1, fun w hw => ?_⟩
    by_contra hne
    have := (hNz w (hCS hw)).1 hne
    exact hlC (this ▸ hw)
  · intro hZ
    refine corona_count A hA C.card S μ ℓ hcard ⟨hμ, fun v hv => ?_⟩
    -- a core vertex `u` with `N(u) = {λ u}` when `u ∈ Z`
    have pendCore : ∀ u ∈ C, ℓ (lam u) = 0 → Pend A S μ u ∧ ℓ u = 1 := by
      intro u hu hl0
      obtain ⟨hu1, hu2⟩ := hZ u hu hl0
      refine ⟨fun w hw => ?_, hu1⟩
      rw [(hμl u hu).1]
      constructor
      · intro hne
        by_cases hwC : w ∈ C
        · exact absurd (hu2 w hwC) hne
        · obtain ⟨u', hu', rfl⟩ := h3 w hw hwC
          rw [hA.symm] at hne
          rw [(h4 u' hu' u (hCS hu)).1 hne]
      · rintro rfl; rw [hA.symm]; exact (h4 u hu u (hCS hu)).2 rfl
    by_cases hvC : v ∈ C
    · by_cases hl : ℓ (lam v) = 0
      · exact Or.inl (pendCore v hvC hl)
      · refine Or.inr ⟨?_, ?_⟩
        · intro w hw; rw [(hμl v hvC).1, (hμl v hvC).2]; exact h4 v hvC w hw
        · rw [(hμl v hvC).1]; exact z_ne_zero _ hl
    · obtain ⟨u, hu, rfl⟩ := h3 v hv hvC
      by_cases hl : ℓ (lam u) = 0
      · refine Or.inr ?_
        rw [(hμl u hu).2]; exact pendCore u hu hl
      · refine Or.inl ⟨?_, z_ne_zero _ hl⟩
        intro w hw; rw [(hμl u hu).2]; exact h4 u hu w hw

end Fs
end ParitySets

#print axioms ParitySets.Fs.thm_corona
#print axioms ParitySets.Fs.thm_corona'
#print axioms ParitySets.Fs.coronacount_eq
