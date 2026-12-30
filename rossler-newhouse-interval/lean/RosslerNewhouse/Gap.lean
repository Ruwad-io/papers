import Mathlib

/-!
# A gap lemma for a function on a product of two Cantor sets

This file proves the general form of the argument of Proposition `pr:tang`. There are two sets.

* The thin set is a family of leaves indexed by the symbols `φ : ℕ → Bool`. Its nodes are the
  cylinders `child ω n c`. The leaf `φ` has the height `h φ`.
* The thick set is a compact set `K` of real numbers. Its holes are its bounded gaps, `IsHole`.

A function `M s φ` is decreasing in `s ∈ K` and increasing in the height of `φ`. The theorem
`gap_lemma` says that `M` has a zero if the product of the two thicknesses is large enough:
`θ₂ ≤ N r θ₁`, where `N` is the ratio (distance of two holes) / (width of one of them), `r` is the
ratio (size of a child) / (gap of the node), and `θ₁`, `θ₂` are bounds for the rate at which `M`
increases with the height. No number of the paper is used in this file.
-/

open Set Filter Topology

namespace RosslerNewhouse.Gap

/-- The symbols of a leaf. -/
abbrev Sym := ℕ → Bool

/-- The child `c` of the node given by the first `n` symbols of `ω`. -/
def child (ω : Sym) (n : ℕ) (c : Bool) : Set Sym := {η | (∀ i < n, η i = ω i) ∧ η n = c}

/-- `(e, e')` are the ends of a hole, that is, of a bounded gap of `K`. -/
def IsHole (K : Set ℝ) (e e' : ℝ) : Prop := e ∈ K ∧ e' ∈ K ∧ e < e' ∧ ∀ s ∈ K, s ≤ e ∨ e' ≤ s

/-! ### The binary tree -/

/-- "As `𝓛_B` is compact, `U_φ` is constant on all nodes that are deep enough." -/
lemma exists_depth {β : Type*} {U : Sym → β} (hU : IsLocallyConstant U) :
    ∃ n : ℕ, ∀ φ ψ : Sym, (∀ i < n, φ i = ψ i) → U φ = U ψ := by
  have h1 : ∀ φ : Sym, ∃ n : ℕ, PiNat.cylinder φ n ⊆ U ⁻¹' {U φ} := by
    intro φ
    obtain ⟨v, ⟨x, n, rfl⟩, hφ, hv⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open
        (show φ ∈ U ⁻¹' {U φ} from rfl) (hU.isOpen_fiber (U φ))
    refine ⟨n, ?_⟩
    rwa [PiNat.mem_cylinder_iff_eq.1 hφ]
  choose n hn using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun φ : Sym => PiNat.cylinder φ (n φ))
    (fun φ => PiNat.isOpen_cylinder _ φ (n φ))
    (fun φ _ => mem_iUnion.2 ⟨φ, PiNat.self_mem_cylinder φ (n φ)⟩)
  refine ⟨t.sup n, fun φ ψ h => ?_⟩
  obtain ⟨χ, hχ, hφ⟩ := mem_iUnion₂.1 (ht (mem_univ φ))
  have hψ : ψ ∈ PiNat.cylinder χ (n χ) := fun i hi =>
    (h i (lt_of_lt_of_le hi (Finset.le_sup hχ))).symm.trans (hφ i hi)
  exact (hn χ hφ).trans (hn χ hψ).symm

/-- "So there is a node on which `U_φ` is not constant, but is constant on each of its two
children." -/
lemma exists_node {β : Type*} {U : Sym → β} (hU : IsLocallyConstant U)
    (hne : ∃ φ ψ, U φ ≠ U ψ) :
    ∃ (ω : Sym) (n : ℕ) (u v : β), u ≠ v ∧ ∃ c, (∀ η ∈ child ω n c, U η = u) ∧
      ∀ η ∈ child ω n (!c), U η = v := by
  classical
  have hex := exists_depth hU
  obtain ⟨φ₀, ψ₀, h₀⟩ := hne
  have hspec := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  rcases hN : Nat.find hex with _ | m
  · rw [hN] at hspec
    exact absurd (hspec φ₀ ψ₀ fun i hi => absurd hi (Nat.not_lt_zero i)) h₀
  · rw [hN] at hspec
    have := hmin m (by omega)
    push Not at this
    obtain ⟨φ, ψ, h1, h2⟩ := this
    have hm : φ m ≠ ψ m := by
      intro h
      refine h2 (hspec φ ψ fun i hi => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact h1 i h'
      · exact h
    refine ⟨φ, m, U φ, U ψ, h2, φ m, ?_, ?_⟩
    · rintro η ⟨h3, h4⟩
      refine hspec η φ fun i hi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact h3 i h'
      · exact h4
    · rintro η ⟨h3, h4⟩
      refine hspec η ψ fun i hi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact (h3 i h').trans (h1 i h')
      · rw [h4]
        cases h5 : φ i <;> cases h6 : ψ i <;> simp_all

lemma isCompact_child (ω : Sym) (n : ℕ) (c : Bool) : IsCompact (child ω n c) := by
  refine IsClosed.isCompact ?_
  have : child ω n c = (⋂ i, ⋂ (_ : i < n), {η : Sym | η i = ω i}) ∩ {η : Sym | η n = c} := by
    ext η; simp [child]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ => ?_) ?_
  · exact isClosed_eq (continuous_apply i) continuous_const
  · exact isClosed_eq (continuous_apply n) continuous_const

lemma child_nonempty (ω : Sym) (n : ℕ) (c : Bool) : (child ω n c).Nonempty :=
  ⟨fun i => if i < n then ω i else c, fun i hi => by simp [hi], by simp⟩

/-- The extreme leaves of a compact set of leaves. -/
lemma exists_extreme {h : Sym → ℝ} (hh : Continuous h) {A : Set Sym} (hA : IsCompact A)
    (hne : A.Nonempty) :
    ∃ φ₁ ∈ A, ∃ φ₂ ∈ A, IsLeast (h '' A) (h φ₁) ∧ IsGreatest (h '' A) (h φ₂) := by
  obtain ⟨φ₁, h1, h1'⟩ := hA.exists_isMinOn hne hh.continuousOn
  obtain ⟨φ₂, h2, h2'⟩ := hA.exists_isMaxOn hne hh.continuousOn
  refine ⟨φ₁, h1, φ₂, h2, ⟨⟨φ₁, h1, rfl⟩, ?_⟩, ⟨φ₂, h2, rfl⟩, ?_⟩
  · rintro _ ⟨η, hη, rfl⟩; exact isMinOn_iff.1 h1' η hη
  · rintro _ ⟨η, hη, rfl⟩; exact isMaxOn_iff.1 h2' η hη

/-! ### The hypotheses -/

/-- The hypotheses of the gap lemma. -/
structure Linked (K : Set ℝ) (M : ℝ → Sym → ℝ) (h : Sym → ℝ) (Xm Xp N r θ₁ θ₂ : ℝ) : Prop where
  /-- The thick set is compact. -/
  compact : IsCompact K
  /-- `M` is continuous. -/
  cont : ContinuousOn (fun p : ℝ × Sym => M p.1 p.2) (K ×ˢ univ)
  /-- `M` is decreasing on the thick set. -/
  anti : ∀ s ∈ K, ∀ t ∈ K, s < t → ∀ φ, M t φ < M s φ
  /-- The height of a leaf is a continuous function of the symbols. -/
  height_cont : Continuous h
  /-- Different leaves have different heights. -/
  height_inj : Function.Injective h
  /-- `M` increases with the height, at a rate between `θ₁` and `θ₂`. -/
  slope : ∀ s ∈ K, ∀ φ ψ, h φ < h ψ →
    θ₁ * (h ψ - h φ) ≤ M s ψ - M s φ ∧ M s ψ - M s φ ≤ θ₂ * (h ψ - h φ)
  /-- The thin set: the size of each of the two children of a node is at least `r` times the gap of
  the node. Here the child `c` is the lower one. -/
  thin : ∀ ω n c, (∀ φ ∈ child ω n c, ∀ ψ ∈ child ω n (!c), h φ < h ψ) →
    r * (sInf (h '' child ω n (!c)) - sSup (h '' child ω n c))
        ≤ sSup (h '' child ω n c) - sInf (h '' child ω n c) ∧
    r * (sInf (h '' child ω n (!c)) - sSup (h '' child ω n c))
        ≤ sSup (h '' child ω n (!c)) - sInf (h '' child ω n (!c))
  /-- The thick set: for two holes `(e, e')` and `(f, f')`, the first one to the left of the second
  one, the distance is at least `N` times the width of one of them. Distances and widths are
  measured by `M`, for any two leaves. -/
  thick : ∀ e e' f f', IsHole K e e' → IsHole K f f' → e' ≤ f →
    (∀ φ ψ, N * (M e φ - M e' φ) ≤ M e' ψ - M f ψ) ∨
    (∀ φ ψ, N * (M f φ - M f' φ) ≤ M e' ψ - M f ψ)
  /-- The ends of the thick set. -/
  left_mem : Xm ∈ K
  /-- See `left_mem`. -/
  right_mem : Xp ∈ K
  /-- `M` is positive at the left end. -/
  left_pos : ∀ φ, 0 < M Xm φ
  /-- `M` is negative at the right end. -/
  right_neg : ∀ φ, M Xp φ < 0
  /-- The thin set is not contained in a hole of the thick set: there are two leaves whose distance
  is larger than the width of each hole. -/
  link : ∃ φ ψ, h φ < h ψ ∧ ∀ e e', IsHole K e e' → M e φ - M e' φ ≤ θ₁ * (h ψ - h φ)

variable {K : Set ℝ} {M : ℝ → Sym → ℝ} {h : Sym → ℝ} {Xm Xp N r θ₁ θ₂ : ℝ}

/-! ### The hole `U_φ` -/

/-- "Let `e` be the largest point of `K₁` with `M(e,φ) > 0`, and `e'` the smallest one with
`M(e',φ) < 0`. [...] There is no point of `K₁` between them, so they are the ends of a hole
`U_φ`." -/
lemma Linked.exists_hole (H : Linked K M h Xm Xp N r θ₁ θ₂) {φ : Sym}
    (hne : ∀ s ∈ K, M s φ ≠ 0) : ∃ e e', IsHole K e e' ∧ 0 < M e φ ∧ M e' φ < 0 := by
  have hc : ContinuousOn (fun s => M s φ) K :=
    H.cont.comp (f := fun s => (s, φ)) (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
  have hA : IsCompact (K ∩ (fun s => M s φ) ⁻¹' Ici 0) :=
    H.compact.of_isClosed_subset (hc.preimage_isClosed_of_isClosed H.compact.isClosed
      isClosed_Ici) inter_subset_left
  have hB : IsCompact (K ∩ (fun s => M s φ) ⁻¹' Iic 0) :=
    H.compact.of_isClosed_subset (hc.preimage_isClosed_of_isClosed H.compact.isClosed
      isClosed_Iic) inter_subset_left
  obtain ⟨e, ⟨heK, he0⟩, he⟩ := hA.exists_isGreatest ⟨Xm, H.left_mem, (H.left_pos φ).le⟩
  obtain ⟨e', ⟨heK', he0'⟩, he'⟩ := hB.exists_isLeast ⟨Xp, H.right_mem, (H.right_neg φ).le⟩
  have hpos : 0 < M e φ := lt_of_le_of_ne he0 (hne e heK).symm
  have hneg : M e' φ < 0 := lt_of_le_of_ne he0' (hne e' heK')
  refine ⟨e, e', ⟨heK, heK', ?_, fun s hs => ?_⟩, hpos, hneg⟩
  · by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · rw [h] at hneg; linarith
    · have := H.anti e' heK' e heK h φ; linarith
  · rcases le_total 0 (M s φ) with h | h
    · exact Or.inl (he ⟨hs, h⟩)
    · exact Or.inr (he' ⟨hs, h⟩)

/-- The hole is characterized by `M(e,φ) > 0 > M(e',φ)`. -/
lemma Linked.hole_unique (H : Linked K M h Xm Xp N r θ₁ θ₂) {φ : Sym} {e e' f f' : ℝ}
    (hU : IsHole K e e') (hV : IsHole K f f') (h1 : 0 < M e φ) (h2 : M e' φ < 0) (h3 : 0 < M f φ)
    (h4 : M f' φ < 0) : e = f ∧ e' = f' := by
  have key : ∀ {s t : ℝ}, s ∈ K → t ∈ K → 0 < M s φ → M t φ < 0 → s < t := by
    intro s t hs ht hs0 ht0
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · rw [h] at ht0; linarith
    · have := H.anti t ht s hs h φ; linarith
  have a1 := key hU.1 hV.2.1 h1 h4
  have a2 := key hV.1 hU.2.1 h3 h2
  constructor
  · apply le_antisymm
    · rcases hV.2.2.2 e hU.1 with h | h <;> linarith
    · rcases hU.2.2.2 f hV.1 with h | h <;> linarith
  · apply le_antisymm
    · rcases hU.2.2.2 f' hV.2.1 with h | h <;> linarith
    · rcases hV.2.2.2 e' hU.2.1 with h | h <;> linarith

/-! ### The comparison of the two gaps -/

/-- Steps 2 and 3 of the proof of Proposition `pr:tang`: two holes `U = (e, e')` and
`V = (f, f')`, with `U` to the left of `V`, cannot be the holes of the two children of a node. -/
lemma Linked.comparison (H : Linked K M h Xm Xp N r θ₁ θ₂) (hN : 0 < N) (hprod : θ₂ ≤ N * r * θ₁)
    {e e' f f' : ℝ} (hU : IsHole K e e') (hV : IsHole K f f') (hUV : e' ≤ f) {ω : Sym} {n : ℕ}
    {c : Bool} (hA : ∀ η ∈ child ω n c, 0 < M e η ∧ M e' η < 0)
    (hB : ∀ η ∈ child ω n (!c), 0 < M f η ∧ M f' η < 0) (hθ : 0 < θ₁) : False := by
  have hord : ∀ φ ∈ child ω n c, ∀ ψ ∈ child ω n (!c), h φ < h ψ := by
    intro φ hφ ψ hψ
    have h1 : M f ψ ≤ M e' ψ := by
      rcases hUV.eq_or_lt with h | h
      · rw [h]
      · exact (H.anti _ hU.2.1 _ hV.1 h ψ).le
    have h2 := (hB ψ hψ).1
    have h3 := (hA φ hφ).2
    rcases lt_trichotomy (h φ) (h ψ) with h | h | h
    · exact h
    · rw [H.height_inj h] at h3; linarith
    · have h4 := (H.slope e' hU.2.1 ψ φ h).1
      have h5 := mul_pos hθ (sub_pos.2 h)
      linarith
  obtain ⟨φ₁, hφ₁, φ₂, hφ₂, m1, m2⟩ :=
    exists_extreme H.height_cont (isCompact_child ω n c) (child_nonempty ω n c)
  obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, m3, m4⟩ :=
    exists_extreme H.height_cont (isCompact_child ω n (!c)) (child_nonempty ω n (!c))
  have hthin := H.thin ω n c hord
  rw [m1.csInf_eq, m2.csSup_eq, m3.csInf_eq, m4.csSup_eq] at hthin
  have hgap := hord φ₂ hφ₂ ψ₁ hψ₁
  -- the slope for two leaves that may be equal
  have hslope : ∀ s ∈ K, ∀ φ ψ, h φ ≤ h ψ → θ₁ * (h ψ - h φ) ≤ M s ψ - M s φ := by
    intro s hs φ ψ hle
    rcases hle.eq_or_lt with h' | h'
    · rw [H.height_inj h']; simp
    · exact (H.slope s hs φ ψ h').1
  have g1 := (H.slope e' hU.2.1 φ₂ ψ₁ hgap).2
  have g2 := hslope e' hU.2.1 φ₁ φ₂ (m1.2 ⟨φ₂, hφ₂, rfl⟩)
  have g3 := hslope f hV.1 ψ₁ ψ₂ (m3.2 ⟨ψ₂, hψ₂, rfl⟩)
  have p1 := (hA φ₁ hφ₁).1
  have p2 := (hA φ₂ hφ₂).2
  have p3 := (hB ψ₁ hψ₁).1
  have p4 := (hB ψ₂ hψ₂).2
  have hpos := sub_pos.2 hgap
  have hle := mul_le_mul_of_nonneg_right hprod hpos.le
  rcases H.thick e e' f f' hU hV hUV with ht | ht
  · have q1 := ht φ₁ ψ₁
    have q2 : N * (θ₁ * (h φ₂ - h φ₁)) < N * (M e φ₁ - M e' φ₁) := by
      apply mul_lt_mul_of_pos_left _ hN; linarith
    have q3 : N * (θ₁ * (r * (h ψ₁ - h φ₂))) ≤ N * (θ₁ * (h φ₂ - h φ₁)) := by
      have := hthin.1; gcongr
    nlinarith
  · have q1 := ht ψ₂ ψ₁
    have q2 : N * (θ₁ * (h ψ₂ - h ψ₁)) < N * (M f ψ₂ - M f' ψ₂) := by
      apply mul_lt_mul_of_pos_left _ hN; linarith
    have q3 : N * (θ₁ * (r * (h ψ₁ - h φ₂))) ≤ N * (θ₁ * (h ψ₂ - h ψ₁)) := by
      have := hthin.2; gcongr
    nlinarith

/-- **Gap lemma.** If the product of the thicknesses satisfies `θ₂ ≤ N r θ₁`, then `M` has a zero.
This is the argument of the proof of Proposition `pr:tang`. -/
theorem gap_lemma (H : Linked K M h Xm Xp N r θ₁ θ₂) (hN : 0 < N) (hθ : 0 < θ₁)
    (hprod : θ₂ ≤ N * r * θ₁) : ∃ φ : Sym, ∃ s ∈ K, M s φ = 0 := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ φ : Sym, ∃ u : ℝ × ℝ, IsHole K u.1 u.2 ∧ 0 < M u.1 φ ∧ M u.2 φ < 0 := fun φ => by
    obtain ⟨e, e', h⟩ := H.exists_hole (hcon φ)
    exact ⟨(e, e'), h⟩
  choose U hU hU1 hU2 using hex
  -- "By continuity `U_φ` is locally constant in `φ`."
  have hloc : IsLocallyConstant U := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro φ
    have hc : ∀ s ∈ K, Continuous fun ψ => M s ψ := fun s hs => by
      rw [← continuousOn_univ]
      exact H.cont.comp (f := fun ψ => (s, ψ)) (by fun_prop) fun ψ _ => ⟨hs, mem_univ _⟩
    filter_upwards [(hc _ (hU φ).1).continuousAt.eventually_const_lt (hU1 φ),
      (hc _ (hU φ).2.1).continuousAt.eventually_lt_const (hU2 φ)] with ψ h1 h2
    obtain ⟨h3, h4⟩ := H.hole_unique (hU ψ) (hU φ) (hU1 ψ) (hU2 ψ) h1 h2
    exact Prod.ext h3 h4
  -- Step 1: "`U_φ` is not constant on `𝓛_B`."
  have hne : ∃ φ ψ, U φ ≠ U ψ := by
    by_contra hall
    push Not at hall
    obtain ⟨φ, ψ, h5, h6⟩ := H.link
    have h7 := h6 _ _ (hU φ)
    have h8 := (H.slope _ (hU φ).2.1 φ ψ h5).1
    have h9 := hU1 φ
    have h10 : M (U φ).2 ψ < 0 := hall φ ψ ▸ hU2 ψ
    linarith
  obtain ⟨ω, n, u, v, huv, c, hA, hB⟩ := exists_node hloc hne
  obtain ⟨φ, hφ⟩ := child_nonempty ω n c
  obtain ⟨ψ, hψ⟩ := child_nonempty ω n (!c)
  have hu : IsHole K u.1 u.2 := hA φ hφ ▸ hU φ
  have hv : IsHole K v.1 v.2 := hB ψ hψ ▸ hU ψ
  have hA' : ∀ η ∈ child ω n c, 0 < M u.1 η ∧ M u.2 η < 0 := fun η hη =>
    hA η hη ▸ ⟨hU1 η, hU2 η⟩
  have hB' : ∀ η ∈ child ω n (!c), 0 < M v.1 η ∧ M v.2 η < 0 := fun η hη =>
    hB η hη ▸ ⟨hU1 η, hU2 η⟩
  rcases hv.2.2.2 u.2 hu.2.1 with h | h
  · exact H.comparison hN hprod hu hv h hA' hB' hθ
  · rcases hu.2.2.2 v.2 hv.2.1 with h' | h'
    · refine H.comparison hN hprod hv hu h' (ω := ω) (n := n) (c := !c) hB' ?_ hθ
      simpa using hA'
    · -- the two holes have the same right end, hence are equal
      have h2 : u.2 = v.2 := le_antisymm h' h
      refine huv (Prod.ext ?_ h2)
      apply le_antisymm
      · rcases hv.2.2.2 u.1 hu.1 with h | h
        · exact h
        · have := hu.2.2.1; linarith
      · rcases hu.2.2.2 v.1 hv.1 with h | h
        · exact h
        · have := hv.2.2.1; linarith

end RosslerNewhouse.Gap
