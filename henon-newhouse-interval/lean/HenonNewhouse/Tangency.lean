import Mathlib

/-!
# Two linked Cantor sets: a tangency at `a = 7/5`

This file proves Proposition 9.4 (label `pr:tang`), "there are `φ ∈ C₀` and `s ∈ K₁(S)` such that
`F(φ)` is tangent to the stable leaf `g_s`", and Proposition 9.3 (label `pr:thick`), from the facts
and lemmas that precede them.

* The thin set `C₀` is a compact family of graphs `L φ` indexed by the symbols `φ : ℕ → Bool`
  that remain free once the first 21 symbols are fixed. Its nodes are the cylinders.
* The thick set is a compact set `K` of points of the segment `S`, whose complementary gaps in
  `S` are the holes. Each `s ∈ K` carries a stable graph `X = g s Y`, `Y ∈ 𝒴`.
* `M s φ` is the maximum over `𝒴` of `1 - a x² + φ(x) - g_s(b x)`.

The computed facts (C1), (C12) and the results of the earlier sections are the fields of the
structures `ThinSet`, `StableLeaves`, `Thick` and `StartingSegment`; each field quotes the
sentence of the paper it stands for. None of them mentions a zero of `M` or a tangency.
-/

open Set Filter Topology

namespace HenonNewhouse.Tangency

/-- The parameter `a = 7/5`. -/
noncomputable def a : ℝ := 7 / 5

/-- The parameter `b = 3/10`. -/
noncomputable def b : ℝ := 3 / 10

/-- The half-length `h₀ = 1.01e-33` of the interval of ordinates `𝒴`. -/
noncomputable def h0 : ℝ := 1.01e-33

/-- The symbols of a leaf of `C₀` beyond the 21 fixed ones. -/
abbrev Sym := ℕ → Bool

/-- `𝒴 = {Y : |Y - Y_T| ≤ h₀}`. -/
noncomputable def strip (YT : ℝ) : Set ℝ := Icc (YT - h0) (YT + h0)

/-- The abscissas `x` with `b x ∈ 𝒴`. -/
noncomputable def win (YT : ℝ) : Set ℝ := Icc ((YT - h0) / b) ((YT + h0) / b)

/-- The abscissas `-0.086 ≤ x ≤ -0.066` of fact (C1). -/
def base : Set ℝ := Icc (-0.086) (-0.066)

/-- The child `c` of the node of `C₀` given by the first `n` free symbols of `ω`. -/
def child (ω : Sym) (n : ℕ) (c : Bool) : Set Sym := {η | (∀ i < n, η i = ω i) ∧ η n = c}

/-- `Δ_{s,φ}(x) = 1 - a x² + φ(x) - g_s(b x)`. -/
noncomputable def Delta (g : ℝ → ℝ → ℝ) (L : Sym → ℝ → ℝ) (s : ℝ) (φ : Sym) (x : ℝ) : ℝ :=
  1 - a * x ^ 2 + L φ x - g s (b * x)

/-- `M(s,φ) = max_{b x ∈ 𝒴} Δ_{s,φ}(x)`. -/
noncomputable def M (g : ℝ → ℝ → ℝ) (L : Sym → ℝ → ℝ) (YT s : ℝ) (φ : Sym) : ℝ :=
  sSup (Delta g L s φ '' win YT)

/-- `(e, e')` are the ends of a hole of `S`, that is, of a gap of `K`. -/
def IsHole (K : Set ℝ) (e e' : ℝ) : Prop := e ∈ K ∧ e' ∈ K ∧ e < e' ∧ ∀ s ∈ K, s ≤ e ∨ e' ≤ s

/-- Fact (C1), the thin set, for the nodes of `C₀`. -/
structure ThinSet (L : Sym → ℝ → ℝ) : Prop where
  /-- (C1): "The unstable leaves of `K₂` cross each vertical line `x = x₀`,
  `-0.086 ≤ x₀ ≤ -0.066`, in a Cantor set presented as a binary tree": the leaves are graphs that
  depend continuously on the symbols. -/
  cont : ContinuousOn (fun p : Sym × ℝ => L p.1 p.2) (univ ×ˢ base)
  /-- (C1): two different leaves are disjoint. -/
  disj : ∀ φ ψ, φ ≠ ψ → ∀ x ∈ base, L φ x ≠ L ψ x
  /-- (C1): "As soon as 14 symbols are fixed, each of the two children of a node has length at
  least `0.00834` times the length of the gap between them." Here child `c` is the lower one, and
  the length of a child is measured on the vertical line of abscissa `x`. -/
  gap : ∀ ω n c, ∀ x ∈ base, (∀ φ ∈ child ω n c, ∀ ψ ∈ child ω n (!c), L φ x < L ψ x) →
    0.00834 * (sInf ((L · x) '' child ω n (!c)) - sSup ((L · x) '' child ω n c))
        ≤ sSup ((L · x) '' child ω n c) - sInf ((L · x) '' child ω n c) ∧
    0.00834 * (sInf ((L · x) '' child ω n (!c)) - sSup ((L · x) '' child ω n c))
        ≤ sSup ((L · x) '' child ω n (!c)) - sInf ((L · x) '' child ω n (!c))
  /-- (C1): "the derivative of `ln |φ - ψ|` is at most 300 in absolute value." -/
  logder : ∀ φ ψ, φ ≠ ψ → ∀ x ∈ base, ∃ d : ℝ, |d| ≤ 300 ∧
    HasDerivWithinAt (fun x => Real.log |L φ x - L ψ x|) d base x

/-- Lemma 9.2 (label `le:stable`), (1): the stable leaves of the points of `K₁(S)`. -/
structure StableLeaves (K : Set ℝ) (g : ℝ → ℝ → ℝ) (YT : ℝ) : Prop where
  /-- "Let `K₁(S)` be the complement in `S` of all holes. It is a compact set." -/
  compact : IsCompact K
  /-- "Every `s ∈ K₁(S)` has a local stable manifold that is a graph `X = g_s(Y)` over `𝒴`. These
  graphs are pairwise disjoint and depend continuously on `s`." -/
  cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (K ×ˢ strip YT)
  /-- "These graphs are pairwise disjoint", hence "if `s < s̃`, then `g_s < g_s̃`". -/
  mono : ∀ s ∈ K, ∀ t ∈ K, s < t → ∀ Y ∈ strip YT, g s Y < g t Y

/-- Proposition 9.3 (label `pr:thick`): "Let `U ≠ V` be two holes of `S`, where `U` was not created
before `V`. The horizontal distance between the strips of `U` and `V` at any ordinate in `𝒴` is at
least 140 times the horizontal width of the strip of `U` at any ordinate in `𝒴`." The time of
creation of the hole with ends `e, e'` is `birth e e'`; the two fields are the two possible
positions. -/
structure Thick (K : Set ℝ) (g : ℝ → ℝ → ℝ) (YT : ℝ) (birth : ℝ → ℝ → ℕ) : Prop where
  /-- `U = (e, e')` is to the left of `V = (f, f')`. -/
  left : ∀ e e' f f', IsHole K e e' → IsHole K f f' → e' ≤ f → birth f f' ≤ birth e e' →
    ∀ Y ∈ strip YT, ∀ Y' ∈ strip YT, 140 * (g e' Y' - g e Y') ≤ g f Y - g e' Y
  /-- `U = (f, f')` is to the right of `V = (e, e')`. -/
  right : ∀ e e' f f', IsHole K e e' → IsHole K f f' → e' ≤ f → birth e e' ≤ birth f f' →
    ∀ Y ∈ strip YT, ∀ Y' ∈ strip YT, 140 * (g f' Y' - g f Y') ≤ g f Y - g e' Y

/-- Fact (C12), the starting segment, and the choice of the ends `X⁻`, `X⁺` of `S`. The length at
time 142 of the arc of `S` between `e` and `e'` is `len e e'`. -/
structure StartingSegment (K : Set ℝ) (g : ℝ → ℝ → ℝ) (L : Sym → ℝ → ℝ) (YT c0 Xm Xp : ℝ)
    (len : ℝ → ℝ → ℝ) : Prop where
  /-- (C12)(1): "`c₀ = -0.0690833686590…`". -/
  c0_mem : |c0 + 0.069083368659| ≤ 1e-12
  /-- (C12)(1): the folds of the leaves of `C₀` have "an abscissa at distance less than
  `1.683e-33` from `c₀`", `T` is the tip of one of them, and "the tip of a fold `c` has the
  ordinate `0.3` times the abscissa of `c`". -/
  tip : |YT - b * c0| ≤ b * 1.683e-33
  /-- The ends of `S = [X⁻, X⁺]` are in `K₁(S)`, which is contained in `S`. -/
  left_mem : Xm ∈ K
  /-- See `left_mem`. -/
  right_mem : Xp ∈ K
  /-- (C12)(4): "If `s ∈ K₁(S)` is to the left of `S'`, then `M(s,φ) > 0` for all `φ ∈ C₀`",
  applied to `X⁻`. -/
  left_pos : ∀ φ, 0 < M g L YT Xm φ
  /-- (C12)(4): "if `s` is to the right of `S'`, then `M(s,φ) < 0` for all `φ ∈ C₀`", applied
  to `X⁺`. -/
  right_neg : ∀ φ, M g L YT Xp φ < 0
  /-- (C12)(5): "There are `φ, ψ ∈ C₀` with the following property. If `e, e' ∈ K₁(S)` and if
  `M(e,·) > 0 > M(e',·)` at both `φ` and `ψ`, then the distance between `e` and `e'` along the
  leaf is at least `10⁻³` at time 142." -/
  two_leaves : ∃ φ ψ, ∀ e ∈ K, ∀ e' ∈ K, 0 < M g L YT e φ → M g L YT e' φ < 0 →
    0 < M g L YT e ψ → M g L YT e' ψ < 0 → 1e-3 ≤ len e e'
  /-- In the proof of Proposition 9.4, from the results of Section 8.1 (label `ss:pass`): "the
  length of `U` at time 142 is at most `2.74e-5`", for every hole `U`. -/
  hole_short : ∀ e e', IsHole K e e' → len e e' ≤ 2.74e-5

variable {K : Set ℝ} {g : ℝ → ℝ → ℝ} {L : Sym → ℝ → ℝ} {YT c0 Xm Xp : ℝ} {len : ℝ → ℝ → ℝ}
  {birth : ℝ → ℝ → ℕ}

/-! ### Elementary facts on the window -/

lemma b_mul_mem {x : ℝ} (hx : x ∈ win YT) : b * x ∈ strip YT := by
  have hb : (0 : ℝ) < b := by norm_num [b]
  obtain ⟨h1, h2⟩ := hx
  rw [div_le_iff₀ hb] at h1
  rw [le_div_iff₀ hb] at h2
  exact ⟨by linarith, by linarith⟩

lemma isCompact_win : IsCompact (win YT) := isCompact_Icc

lemma win_nonempty : (win YT).Nonempty := by
  refine nonempty_Icc.2 ?_
  norm_num [h0, b]
  linarith

/-- "`|x₀ - x₁| < 10⁻³²`". -/
lemma abs_sub_lt_of_mem_win {x y : ℝ} (hx : x ∈ win YT) (hy : y ∈ win YT) : |x - y| < 1e-32 := by
  have h : (YT + h0) / b - (YT - h0) / b < 1e-32 := by
    rw [← sub_div]; norm_num [h0, b]
  rw [abs_lt]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> linarith

/-- The points of the window are at distance at most `5.05e-33` from `c₀`. -/
lemma abs_sub_c0_le (hT : |YT - b * c0| ≤ b * 1.683e-33) {x : ℝ} (hx : x ∈ win YT) :
    |x - c0| ≤ 5.05e-33 := by
  have hb := b_mul_mem hx
  rw [abs_le] at hT ⊢
  obtain ⟨h1, h2⟩ := hb
  obtain ⟨h3, h4⟩ := hT
  norm_num [h0, b] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

lemma win_subset_base (hc : |c0 + 0.069083368659| ≤ 1e-12)
    (hT : |YT - b * c0| ≤ b * 1.683e-33) : win YT ⊆ base := by
  intro x hx
  have h := abs_sub_c0_le hT hx
  rw [abs_le] at h hc
  constructor <;> norm_num at h hc ⊢ <;> linarith

/-! ### The function `M` -/

lemma continuousOn_Delta (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base) :
    ContinuousOn (fun p : (ℝ × Sym) × ℝ => Delta g L p.1.1 p.1.2 p.2)
      ((K ×ˢ univ) ×ˢ win YT) := by
  have h1 : ContinuousOn (fun p : (ℝ × Sym) × ℝ => L p.1.2 p.2) ((K ×ˢ univ) ×ˢ win YT) := by
    refine hL.cont.comp (f := fun p : (ℝ × Sym) × ℝ => (p.1.2, p.2)) (by fun_prop) ?_
    rintro ⟨⟨s, φ⟩, x⟩ ⟨-, hx⟩
    exact ⟨mem_univ _, hw hx⟩
  have h2 : ContinuousOn (fun p : (ℝ × Sym) × ℝ => g p.1.1 (b * p.2))
      ((K ×ˢ univ) ×ˢ win YT) := by
    refine hg.cont.comp (f := fun p : (ℝ × Sym) × ℝ => (p.1.1, b * p.2)) (by fun_prop) ?_
    rintro ⟨⟨s, φ⟩, x⟩ ⟨⟨hs, -⟩, hx⟩
    exact ⟨hs, b_mul_mem hx⟩
  unfold Delta
  exact ((by fun_prop : ContinuousOn (fun p : (ℝ × Sym) × ℝ => 1 - a * p.2 ^ 2) _).add h1).sub h2

/-- "The function `M` is continuous." -/
lemma continuousOn_M (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base) :
    ContinuousOn (fun p : ℝ × Sym => M g L YT p.1 p.2) (K ×ˢ univ) := by
  have : CompactSpace (win YT) := isCompact_iff_compactSpace.1 isCompact_win
  rw [continuousOn_iff_continuous_domRestrict]
  let f : (K ×ˢ (univ : Set Sym) : Set (ℝ × Sym)) → win YT → ℝ :=
    fun p x => Delta g L p.val.1 p.val.2 x.val
  have hf : Continuous ↿f := by
    have := continuousOn_iff_continuous_domRestrict.1 (continuousOn_Delta hL hg hw)
    exact this.comp (f := fun q : (K ×ˢ (univ : Set Sym) : Set (ℝ × Sym)) × win YT =>
      (⟨(q.1.val, q.2.val), ⟨q.1.property, q.2.property⟩⟩ :
        ((K ×ˢ univ) ×ˢ win YT : Set ((ℝ × Sym) × ℝ))))
      (by fun_prop)
  have h := isCompact_univ.continuous_sSup hf
  refine h.congr fun p => ?_
  simp only [domRestrict_apply, M, f, image_univ]
  congr 1
  ext y
  simp [mem_image]

lemma continuousOn_Delta_x (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base)
    {s : ℝ} (hs : s ∈ K) (φ : Sym) : ContinuousOn (Delta g L s φ) (win YT) := by
  refine (continuousOn_Delta hL hg hw).comp (f := fun x => ((s, φ), x)) (by fun_prop) ?_
  exact fun x hx => ⟨⟨hs, mem_univ _⟩, hx⟩

/-- The maximum `M(s,φ)` is attained. -/
lemma exists_max (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base)
    {s : ℝ} (hs : s ∈ K) (φ : Sym) :
    ∃ x ∈ win YT, Delta g L s φ x = M g L YT s φ ∧
      ∀ y ∈ win YT, Delta g L s φ y ≤ M g L YT s φ := by
  obtain ⟨x, hx, h1, h2⟩ := isCompact_win.exists_sSup_image_eq_and_ge win_nonempty
    (continuousOn_Delta_x hL hg hw hs φ)
  exact ⟨x, hx, h1.symm, fun y hy => (h2 y hy).trans_eq h1.symm⟩

/-- "If `s < s̃`, then ... `M(s,φ) > M(s̃,φ)`." -/
lemma M_anti (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base) {s t : ℝ}
    (hs : s ∈ K) (ht : t ∈ K) (hst : s < t) (φ : Sym) : M g L YT t φ < M g L YT s φ := by
  obtain ⟨x, hx, h1, -⟩ := exists_max hL hg hw ht φ
  obtain ⟨-, -, -, h2⟩ := exists_max hL hg hw hs φ
  have h3 := hg.mono s hs t ht hst _ (b_mul_mem hx)
  have h4 := h2 x hx
  unfold Delta at h1 h4
  linarith

/-! ### The hole `U_φ` -/

/-- "Let `e` be the largest element of the first one and `e'` the smallest element of the second
one. There is no point of `K₁(S)` between them." -/
lemma exists_hole (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base)
    (hm : Xm ∈ K) (hp : Xp ∈ K) {φ : Sym} (h1 : 0 < M g L YT Xm φ) (h2 : M g L YT Xp φ < 0)
    (hne : ∀ s ∈ K, M g L YT s φ ≠ 0) :
    ∃ e e', IsHole K e e' ∧ 0 < M g L YT e φ ∧ M g L YT e' φ < 0 := by
  have hc : ContinuousOn (fun s => M g L YT s φ) K :=
    (continuousOn_M hL hg hw).comp (f := fun s => (s, φ)) (by fun_prop)
      fun s hs => ⟨hs, mem_univ _⟩
  have hA : IsCompact (K ∩ (fun s => M g L YT s φ) ⁻¹' Ici 0) :=
    hg.compact.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hg.compact.isClosed
      isClosed_Ici) inter_subset_left
  have hB : IsCompact (K ∩ (fun s => M g L YT s φ) ⁻¹' Iic 0) :=
    hg.compact.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hg.compact.isClosed
      isClosed_Iic) inter_subset_left
  obtain ⟨e, ⟨heK, he0⟩, he⟩ := hA.exists_isGreatest ⟨Xm, hm, h1.le⟩
  obtain ⟨e', ⟨heK', he0'⟩, he'⟩ := hB.exists_isLeast ⟨Xp, hp, h2.le⟩
  have hpos : 0 < M g L YT e φ := lt_of_le_of_ne he0 (hne e heK).symm
  have hneg : M g L YT e' φ < 0 := lt_of_le_of_ne he0' (hne e' heK')
  refine ⟨e, e', ⟨heK, heK', ?_, fun s hs => ?_⟩, hpos, hneg⟩
  · by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · rw [h] at hneg; linarith
    · have := M_anti hL hg hw heK' heK h φ; linarith
  · rcases le_total 0 (M g L YT s φ) with h | h
    · exact Or.inl (he ⟨hs, h⟩)
    · exact Or.inr (he' ⟨hs, h⟩)

/-- The hole is "characterized by `M(e,φ) > 0 > M(e',φ)`". -/
lemma hole_unique (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base) {φ : Sym}
    {e e' f f' : ℝ} (h : IsHole K e e') (h' : IsHole K f f')
    (h1 : 0 < M g L YT e φ) (h2 : M g L YT e' φ < 0) (h3 : 0 < M g L YT f φ)
    (h4 : M g L YT f' φ < 0) : e = f ∧ e' = f' := by
  have key : ∀ {s t : ℝ}, s ∈ K → t ∈ K → 0 < M g L YT s φ → M g L YT t φ < 0 → s < t := by
    intro s t hs ht hs0 ht0
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · rw [h] at ht0; linarith
    · have := M_anti hL hg hw ht hs h φ; linarith
  have a1 := key h.1 h'.2.1 h1 h4
  have a2 := key h'.1 h.2.1 h3 h2
  constructor
  · apply le_antisymm
    · rcases h'.2.2.2 e h.1 with h | h <;> linarith
    · rcases h.2.2.2 f h'.1 with h | h <;> linarith
  · apply le_antisymm
    · rcases h.2.2.2 f' h'.2.1 with h | h <;> linarith
    · rcases h'.2.2.2 e' h.2.1 with h | h <;> linarith

/-! ### The binary tree -/

/-- "As `C₀` is compact, `U_φ` is constant on each node of the binary tree of `C₀` that is deep
enough." -/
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
children `A` and `B`." -/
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

/-- Disjoint leaves are ordered in the same way on all vertical lines. -/
lemma order_consistent (hL : ThinSet L) {φ ψ : Sym} {x : ℝ} (hx : x ∈ base)
    (h : L φ x < L ψ x) {y : ℝ} (hy : y ∈ base) : L φ y < L ψ y := by
  have hne : φ ≠ ψ := by rintro rfl; exact lt_irrefl _ h
  have hc : ∀ χ : Sym, ContinuousOn (L χ) base := fun χ =>
    hL.cont.comp (f := fun x => (χ, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  by_contra hle
  have hle : 0 ≤ L φ y - L ψ y := by linarith
  have hpre : IsPreconnected base := isPreconnected_Icc
  obtain ⟨z, hz, h0⟩ := hpre.intermediate_value hx hy ((hc φ).sub (hc ψ))
    (show (0 : ℝ) ∈ Icc (L φ x - L ψ x) (L φ y - L ψ y) from ⟨by linarith, hle⟩)
  exact hL.disj φ ψ hne z hz (by simpa [sub_eq_zero] using h0)

/-- "Let `φ₁` and `φ₂` be the lowest and the highest leaf of `A`." -/
lemma exists_extreme (hL : ThinSet L) (ω : Sym) (n : ℕ) (c : Bool) :
    ∃ φ₁ ∈ child ω n c, ∃ φ₂ ∈ child ω n c, ∀ x ∈ base,
      IsLeast ((L · x) '' child ω n c) (L φ₁ x) ∧ IsGreatest ((L · x) '' child ω n c) (L φ₂ x) := by
  have hx0 : (-0.07 : ℝ) ∈ base := by constructor <;> norm_num
  have hc : ContinuousOn (fun η => L η (-0.07)) (child ω n c) :=
    hL.cont.comp (f := fun η => (η, (-0.07 : ℝ))) (by fun_prop) fun η _ => ⟨mem_univ _, hx0⟩
  obtain ⟨φ₁, h1, h1'⟩ := (isCompact_child ω n c).exists_isMinOn (child_nonempty ω n c) hc
  obtain ⟨φ₂, h2, h2'⟩ := (isCompact_child ω n c).exists_isMaxOn (child_nonempty ω n c) hc
  refine ⟨φ₁, h1, φ₂, h2, fun x hx => ⟨⟨⟨φ₁, h1, rfl⟩, ?_⟩, ⟨φ₂, h2, rfl⟩, ?_⟩⟩
  · rintro _ ⟨η, hη, rfl⟩
    by_contra hlt
    have := order_consistent hL hx (not_le.1 hlt) hx0
    have h3 := isMinOn_iff.1 h1' η hη
    linarith
  · rintro _ ⟨η, hη, rfl⟩
    by_contra hlt
    have := order_consistent hL hx (not_le.1 hlt) hx0
    have h3 := isMaxOn_iff.1 h2' η hη
    linarith

/-- "By (C1), `ln (φ₂ - φ₁)` has a derivative at most 300, and `|x₀ - x₁| < 10⁻³²`": the
difference of two leaves changes by a factor at least `139/140` in the window. -/
lemma transfer (hL : ThinSet L) (hw : win YT ⊆ base) {φ ψ : Sym} {x0 x1 : ℝ} (h0 : x0 ∈ win YT)
    (h1 : x1 ∈ win YT) (hle : L φ x0 ≤ L ψ x0) :
    139 * (L ψ x0 - L φ x0) ≤ 140 * (L ψ x1 - L φ x1) := by
  rcases eq_or_ne ψ φ with rfl | hne
  · simp
  have hlt : L φ x0 < L ψ x0 := lt_of_le_of_ne hle (hL.disj φ ψ hne.symm x0 (hw h0))
  have hlt1 := order_consistent hL (hw h0) hlt (hw h1)
  choose! d hd hd' using hL.logder ψ φ hne
  have hmv := (convex_Icc (-0.086 : ℝ) (-0.066)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => Real.log |L ψ x - L φ x|) (C := 300) (x := x1) (y := x0)
    (fun x hx => hd' x hx) (fun x hx => hd x hx) (hw h1) (hw h0)
  have hdist := abs_sub_lt_of_mem_win h0 h1
  rw [abs_of_pos (sub_pos.2 hlt), abs_of_pos (sub_pos.2 hlt1), Real.norm_eq_abs,
    Real.norm_eq_abs] at hmv
  have h2 : Real.log (L ψ x0 - L φ x0) - Real.log (L ψ x1 - L φ x1) ≤ 1 / 200 := by
    refine (le_abs_self _).trans (hmv.trans ?_)
    norm_num at hdist ⊢
    linarith
  rw [← Real.log_div (sub_pos.2 hlt).ne' (sub_pos.2 hlt1).ne',
    Real.log_le_iff_le_exp (div_pos (sub_pos.2 hlt) (sub_pos.2 hlt1)),
    div_le_iff₀ (sub_pos.2 hlt1)] at h2
  have h3 : Real.exp (1 / 200) ≤ 140 / 139 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 200) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have h4 := sub_pos.2 hlt1
  nlinarith

/-! ### The comparison of the gap of `C₀` and of the gap of `K₁(S)` -/

/-- The paragraphs "Two children" and "Comparison": two holes `U = (e,e')`, `V = (f,f')`, with
`U` to the left of `V`, cannot be the holes of the two children of a node. -/
lemma comparison (hL : ThinSet L) (hg : StableLeaves K g YT) (hw : win YT ⊆ base)
    (hK : Thick K g YT birth) {e e' f f' : ℝ} (hU : IsHole K e e') (hV : IsHole K f f')
    (hUV : e' ≤ f) {ω : Sym} {n : ℕ} {c : Bool}
    (hA : ∀ η ∈ child ω n c, 0 < M g L YT e η ∧ M g L YT e' η < 0)
    (hB : ∀ η ∈ child ω n (!c), 0 < M g L YT f η ∧ M g L YT f' η < 0) : False := by
  have hbase := fun x (hx : x ∈ win YT) => hw hx
  -- "As the leaves `φ` and `ψ` are disjoint, `φ < ψ`."
  have hord : ∀ φ ∈ child ω n c, ∀ ψ ∈ child ω n (!c), ∀ x ∈ base, L φ x < L ψ x := by
    intro φ hφ ψ hψ x hx
    have h1 : M g L YT f ψ ≤ M g L YT e' ψ := by
      rcases hUV.eq_or_lt with h | h
      · rw [h]
      · exact (M_anti hL hg hw hU.2.1 hV.1 h ψ).le
    obtain ⟨y, hy, h2, -⟩ := exists_max hL hg hw hU.2.1 ψ
    obtain ⟨-, -, -, h3⟩ := exists_max hL hg hw hU.2.1 φ
    have h4 := h3 y hy
    have h5 := (hB ψ hψ).1
    have h6 := (hA φ hφ).2
    refine order_consistent hL (hbase y hy) ?_ hx
    unfold Delta at h2 h4
    linarith
  obtain ⟨φ₁, hφ₁, φ₂, hφ₂, hφ⟩ := exists_extreme hL ω n c
  obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, hψ⟩ := exists_extreme hL ω n (!c)
  -- "Let `x₀` be the point where `Δ_{e_V,ψ₁}` is maximal, and let `x₁` be the one of
  -- `Δ_{e_U,φ₁}`."
  obtain ⟨x0, hx0, h0, -⟩ := exists_max hL hg hw hV.1 ψ₁
  obtain ⟨x1, hx1, h1, -⟩ := exists_max hL hg hw hU.1 φ₁
  have p1 := (hB ψ₁ hψ₁).1
  have p2 := (hA φ₁ hφ₁).1
  have neg : ∀ {s : ℝ} {η : Sym}, s ∈ K → M g L YT s η < 0 → ∀ x ∈ win YT,
      Delta g L s η x < 0 := by
    intro s η hs h x hx
    obtain ⟨-, -, -, h3⟩ := exists_max hL hg hw hs η
    exact (h3 x hx).trans_lt h
  have q1 := neg hU.2.1 (hA φ₂ hφ₂).2 x0 hx0
  have q2 := neg hU.2.1 (hA φ₂ hφ₂).2 x1 hx1
  have q3 := neg hV.2.1 (hB ψ₂ hψ₂).2 x0 hx0
  rw [← h0] at p1
  rw [← h1] at p2
  unfold Delta at p1 p2 q1 q2 q3
  have r1 : g f (b * x0) - g e' (b * x0) < L ψ₁ x0 - L φ₂ x0 := by linarith
  have r2 : L φ₂ x1 - L φ₁ x1 < g e' (b * x1) - g e (b * x1) := by linarith
  have r3 : L ψ₂ x0 - L ψ₁ x0 < g f' (b * x0) - g f (b * x0) := by linarith
  have hgap := hL.gap ω n c x0 (hbase x0 hx0) fun φ hφ ψ hψ => hord φ hφ ψ hψ x0 (hbase x0 hx0)
  rw [(hφ x0 (hbase x0 hx0)).1.csInf_eq, (hφ x0 (hbase x0 hx0)).2.csSup_eq,
    (hψ x0 (hbase x0 hx0)).1.csInf_eq, (hψ x0 (hbase x0 hx0)).2.csSup_eq] at hgap
  have hpos := hord φ₂ hφ₂ ψ₁ hψ₁ x0 (hbase x0 hx0)
  rcases le_total (birth f f') (birth e e') with hb | hb
  · -- `U` was not created before `V`
    have h2 := hK.left e e' f f' hU hV hUV hb _ (b_mul_mem hx0) _ (b_mul_mem hx1)
    have h3 := transfer hL hw hx0 hx1 ((hφ x0 (hbase x0 hx0)).1.2 ⟨φ₂, hφ₂, rfl⟩)
    norm_num at hgap
    linarith [hgap.1]
  · -- `V` was not created before `U`
    have h2 := hK.right e e' f f' hU hV hUV hb _ (b_mul_mem hx0) _ (b_mul_mem hx0)
    norm_num at hgap
    linarith [hgap.2]

/-- **Two linked Cantor sets** (Proposition 9.4, label `pr:tang`, first part). Under the facts (C1)
and (C12), Lemma 9.2 (1) on stable leaves and Proposition 9.3 on the thickness of `K₁(S)`, there are
`φ ∈ C₀` and `s ∈ K₁(S)` with `M(s,φ) = 0`. -/
theorem exists_M_eq_zero (hL : ThinSet L) (hg : StableLeaves K g YT) (hK : Thick K g YT birth)
    (hS : StartingSegment K g L YT c0 Xm Xp len) : ∃ φ : Sym, ∃ s ∈ K, M g L YT s φ = 0 := by
  have hw : win YT ⊆ base := win_subset_base hS.c0_mem hS.tip
  by_contra hcon
  push Not at hcon
  have hex : ∀ φ : Sym, ∃ u : ℝ × ℝ, IsHole K u.1 u.2 ∧ 0 < M g L YT u.1 φ ∧
      M g L YT u.2 φ < 0 := fun φ => by
    obtain ⟨e, e', h⟩ := exists_hole hL hg hw hS.left_mem hS.right_mem (hS.left_pos φ)
      (hS.right_neg φ) (hcon φ)
    exact ⟨(e, e'), h⟩
  choose U hU hU1 hU2 using hex
  -- "By continuity `U_φ` is locally constant in `φ`."
  have hloc : IsLocallyConstant U := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro φ
    have hc : ∀ s ∈ K, Continuous fun ψ => M g L YT s ψ := fun s hs => by
      rw [← continuousOn_univ]
      exact (continuousOn_M hL hg hw).comp (f := fun ψ => (s, ψ)) (by fun_prop)
        fun ψ _ => ⟨hs, mem_univ _⟩
    filter_upwards [(hc _ (hU φ).1).continuousAt.eventually_const_lt (hU1 φ),
      (hc _ (hU φ).2.1).continuousAt.eventually_lt_const (hU2 φ)] with ψ h1 h2
    obtain ⟨h3, h4⟩ := hole_unique hL hg hw (hU ψ) (hU φ) (hU1 ψ) (hU2 ψ) h1 h2
    exact Prod.ext h3 h4
  -- "`U_φ` is not constant on `C₀`."
  have hne : ∃ φ ψ, U φ ≠ U ψ := by
    by_contra h
    push Not at h
    obtain ⟨φ, ψ, h5⟩ := hS.two_leaves
    have h6 := h5 _ (hU φ).1 _ (hU φ).2.1 (hU1 φ) (hU2 φ) (h φ ψ ▸ hU1 ψ) (h φ ψ ▸ hU2 ψ)
    have h7 := hS.hole_short _ _ (hU φ)
    norm_num at h6 h7
    linarith
  obtain ⟨ω, n, u, v, huv, c, hA, hB⟩ := exists_node hloc hne
  obtain ⟨φ, hφ⟩ := child_nonempty ω n c
  obtain ⟨ψ, hψ⟩ := child_nonempty ω n (!c)
  have hu : IsHole K u.1 u.2 := hA φ hφ ▸ hU φ
  have hv : IsHole K v.1 v.2 := hB ψ hψ ▸ hU ψ
  have hA' : ∀ η ∈ child ω n c, 0 < M g L YT u.1 η ∧ M g L YT u.2 η < 0 := fun η hη =>
    hA η hη ▸ ⟨hU1 η, hU2 η⟩
  have hB' : ∀ η ∈ child ω n (!c), 0 < M g L YT v.1 η ∧ M g L YT v.2 η < 0 := fun η hη =>
    hB η hη ▸ ⟨hU1 η, hU2 η⟩
  rcases hv.2.2.2 u.2 hu.2.1 with h | h
  · exact comparison hL hg hw hK hu hv h hA' hB'
  · rcases hu.2.2.2 v.2 hv.2.1 with h' | h'
    · refine comparison hL hg hw hK hv hu h' (ω := ω) (n := n) (c := !c) hB' ?_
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

/-! ### From a zero of `M` to a tangency -/

/-- Slopes of the leaves and the last statement of (C12)(1). -/
structure Slopes (K : Set ℝ) (g g' : ℝ → ℝ → ℝ) (L L' : Sym → ℝ → ℝ) (YT c0 : ℝ) : Prop where
  /-- The leaves of `C₀` are differentiable graphs. -/
  leaf : ∀ φ, ∀ x ∈ base, HasDerivWithinAt (L φ) (L' φ x) base x
  /-- The stable leaves are differentiable graphs; `g' s Y` is the inverse slope `σ`. -/
  stable : ∀ s ∈ K, ∀ Y ∈ strip YT, HasDerivWithinAt (g s) (g' s Y) (strip YT) Y
  /-- (C12)(1): "If `q` is a point of a leaf of `C₀` whose abscissa `x` satisfies
  `1.683e-33 ≤ |x - c₀| ≤ 10⁻³²`, and if `F(q)` is on a stable leaf of Section 9, then the number
  `D(q)`, computed with the direction of this stable leaf, has the sign of `c₀ - x`." Here
  `D(q) = (m - 0.3 σ) / 2.8 - x`, where `m` is the slope of the leaf at `q`. -/
  sign : ∀ s ∈ K, ∀ φ, ∀ x ∈ win YT, 1.683e-33 ≤ |x - c0| → |x - c0| ≤ 1e-32 →
    Delta g L s φ x = 0 → 0 < (c0 - x) * ((L' φ x - 0.3 * g' s (b * x)) / 2.8 - x)

/-- "If `M(s,φ) = 0`, then `F(φ)` is tangent to the stable leaf `g_s`." The curves
`x ↦ (1 - a x² + φ(x), b x)` and `Y ↦ (g_s(Y), Y)` have a common point, over the interior of `𝒴`,
and there the tangent vector `(-2 a x + φ'(x), b)` of the first one is `b` times the tangent
vector `(g_s'(b x), 1)` of the second one. -/
theorem tangent_of_M_eq_zero {g' : ℝ → ℝ → ℝ} {L' : Sym → ℝ → ℝ} (hL : ThinSet L)
    (hg : StableLeaves K g YT) (hS : StartingSegment K g L YT c0 Xm Xp len)
    (hD : Slopes K g g' L L' YT c0) {s : ℝ} (hs : s ∈ K) {φ : Sym} (h : M g L YT s φ = 0) :
    ∃ x ∈ interior (win YT), 1 - a * x ^ 2 + L φ x = g s (b * x) ∧
      -2 * a * x + L' φ x = b * g' s (b * x) := by
  have hw : win YT ⊆ base := win_subset_base hS.c0_mem hS.tip
  obtain ⟨x, hx, h1, h2⟩ := exists_max hL hg hw hs φ
  rw [h] at h1 h2
  set d := -2 * a * x + L' φ x - b * g' s (b * x) with hd
  have hder : HasDerivWithinAt (Delta g L s φ) d (win YT) x := by
    have e1 : HasDerivWithinAt (fun x : ℝ => 1 - a * x ^ 2) (-2 * a * x) (win YT) x := by
      have := ((hasDerivAt_pow 2 x).const_mul a).const_sub 1
      exact (this.congr_deriv (by norm_num; ring)).hasDerivWithinAt
    have e2 := (hD.leaf φ x (hw hx)).mono hw
    have e3 : HasDerivWithinAt (fun x => g s (b * x)) (g' s (b * x) * b) (win YT) x := by
      have e4 : HasDerivWithinAt (fun x : ℝ => b * x) b (win YT) x := by
        simpa using ((hasDerivAt_id x).const_mul b).hasDerivWithinAt
      exact (hD.stable s hs _ (b_mul_mem hx)).comp x e4 fun y hy => b_mul_mem hy
    exact ((e1.add e2).sub e3).congr_deriv (by rw [hd]; ring)
  have hloc : IsLocalMaxOn (Delta g L s φ) (win YT) x :=
    (isMaxOn_iff.2 fun y hy => (h2 y hy).trans_eq h1.symm).isLocalMaxOn
  have hT := hS.tip
  -- the maximum is not at an end of `𝒴`
  have hnear : |x - c0| < 1.683e-33 := by
    by_contra hge
    have hc0 : c0 ∈ win YT := by
      rw [abs_le] at hT
      constructor
      · rw [div_le_iff₀ (by norm_num [b])]; norm_num [h0, b] at hT ⊢; linarith
      · rw [le_div_iff₀ (by norm_num [b])]; norm_num [h0, b] at hT ⊢; linarith
    have h3 := hD.sign s hs φ x hx (not_lt.1 hge)
      ((abs_sub_c0_le hT hx).trans (by norm_num)) h1
    have h4 : c0 - x ∈ posTangentConeAt (win YT) x := by
      apply mem_posTangentConeAt_of_segment_subset
      rw [add_sub_cancel]
      exact (convex_Icc _ _).segment_subset hx hc0
    have h5 := hloc.hasFDerivWithinAt_nonpos hder.hasFDerivWithinAt h4
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h5
    have h6 : (c0 - x) * d = 2.8 * ((c0 - x) * ((L' φ x - 0.3 * g' s (b * x)) / 2.8 - x)) := by
      rw [hd]; norm_num [a, b]; ring
    rw [h6] at h5
    norm_num at h3 h5
    linarith
  have hint : win YT ∈ 𝓝 x := by
    rw [abs_lt] at hnear
    rw [abs_le] at hT
    refine Icc_mem_nhds ?_ ?_
    · rw [div_lt_iff₀ (by norm_num [b])]; norm_num [h0, b] at hT hnear ⊢; linarith
    · rw [lt_div_iff₀ (by norm_num [b])]; norm_num [h0, b] at hT hnear ⊢; linarith
  have hzero : d = 0 :=
    (hloc.isLocalMax hint).hasDerivAt_eq_zero (hder.hasDerivAt hint)
  refine ⟨x, mem_interior_iff_mem_nhds.2 hint, ?_, ?_⟩
  · unfold Delta at h1; linarith
  · linarith

/-- **Proposition 9.4** (label `pr:tang`). There are `φ ∈ C₀` and `s ∈ K₁(S)` such that `F(φ)` is
tangent to the stable leaf `g_s`. -/
theorem exists_tangency {g' : ℝ → ℝ → ℝ} {L' : Sym → ℝ → ℝ} (hL : ThinSet L)
    (hg : StableLeaves K g YT) (hK : Thick K g YT birth)
    (hS : StartingSegment K g L YT c0 Xm Xp len) (hD : Slopes K g g' L L' YT c0) :
    ∃ φ : Sym, ∃ s ∈ K, ∃ x ∈ interior (win YT), 1 - a * x ^ 2 + L φ x = g s (b * x) ∧
      -2 * a * x + L' φ x = b * g' s (b * x) := by
  obtain ⟨φ, s, hs, h⟩ := exists_M_eq_zero hL hg hK hS
  exact ⟨φ, s, hs, tangent_of_M_eq_zero hL hg hS hD hs h⟩

/-! ### Proposition 9.3 (label `pr:thick`) from the lemmas that precede it -/

/-- "`0.99 · 450 e^{-1.12} / 1.01 > 140`". -/
lemma ratio_gt : 140 < 0.99 * (450 * Real.exp (-1.12)) / 1.01 := by
  have h1 : Real.exp 1.12 ≤ 3.1 := by
    have h2 : Real.exp 1.12 = Real.exp 1 * Real.exp 0.12 := by
      rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_bound_div_one_sub_of_interval (x := 0.12) (by norm_num) (by norm_num)
    have h5 := Real.exp_pos 0.12
    rw [h2]
    norm_num at h3 h4 ⊢
    nlinarith
  have h6 : (3.1 : ℝ)⁻¹ ≤ Real.exp (-1.12) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h1
  rw [lt_div_iff₀ (by norm_num)]
  norm_num at h6 ⊢
  linarith

/-- Bounded distortion: if `G` maps `[p, q]` and `[p', q']` to segments whose lengths have the
ratio 450, and if `ln |G'|` varies by at most `1.12`, then the ratio of the lengths of `[p, q]`
and `[p', q']` is at least `450 e^{-1.12}`. -/
lemma length_ratio {G G' : ℝ → ℝ} {p q p' q' : ℝ} (hpq : p < q) (hpq' : p' < q')
    (hG : ∀ s ∈ Icc p q ∪ Icc p' q', HasDerivAt G (G' s) s ∧ G' s ≠ 0)
    (hlen : |G q - G p| = 450 * |G q' - G p'|)
    (hdist : ∀ s ∈ Icc p q ∪ Icc p' q', ∀ s' ∈ Icc p q ∪ Icc p' q',
      |Real.log (|G' s|) - Real.log (|G' s'|)| ≤ 1.12) :
    450 * Real.exp (-1.12) * (q' - p') ≤ q - p := by
  have mvt : ∀ {u v : ℝ}, u < v → (∀ s ∈ Icc u v, HasDerivAt G (G' s) s) →
      ∃ c ∈ Icc u v, |G v - G u| = |G' c| * (v - u) := by
    intro u v huv hd
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope G G' huv
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (Ioo_subset_Icc_self hs))
    refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
    rw [h, abs_div, abs_of_pos (sub_pos.2 huv), div_mul_cancel₀ _ (sub_pos.2 huv).ne']
  obtain ⟨c, hc, h1⟩ := mvt hpq fun s hs => (hG s (Or.inl hs)).1
  obtain ⟨c', hc', h2⟩ := mvt hpq' fun s hs => (hG s (Or.inr hs)).1
  have p1 := abs_pos.2 (hG c (Or.inl hc)).2
  have p2 := abs_pos.2 (hG c' (Or.inr hc')).2
  have h3 := (abs_le.1 (hdist c (Or.inl hc) c' (Or.inr hc'))).2
  rw [← Real.log_div p1.ne' p2.ne', Real.log_le_iff_le_exp (div_pos p1 p2), div_le_iff₀ p2] at h3
  rw [h1, h2] at hlen
  have h4 : Real.exp (-1.12) * Real.exp 1.12 = 1 := by rw [← Real.exp_add]; norm_num
  have h5 := sub_pos.2 hpq
  have h6 := Real.exp_pos (-1.12)
  -- `|G' c'| · 450 (q' - p') = |G' c| (q - p) ≤ e^{1.12} |G' c'| (q - p)`
  have h7 : |G' c'| * (450 * Real.exp (-1.12) * (q' - p')) ≤ |G' c'| * (q - p) := by
    calc |G' c'| * (450 * Real.exp (-1.12) * (q' - p'))
        = Real.exp (-1.12) * (|G' c| * (q - p)) := by rw [hlen]; ring
      _ ≤ Real.exp (-1.12) * (Real.exp 1.12 * |G' c'| * (q - p)) := by gcongr
      _ = (Real.exp (-1.12) * Real.exp 1.12) * (|G' c'| * (q - p)) := by ring
      _ = |G' c'| * (q - p) := by rw [h4, one_mul]
  exact le_of_mul_le_mul_left h7 p2

/-- The results used in the proof of Proposition 9.3 (label `pr:thick`). The position along the leaf
at the time `birth e e'` of creation of the hole `(e, e')` is the function `G`. -/
structure Adjacent (K : Set ℝ) (g : ℝ → ℝ → ℝ) (YT : ℝ) (birth : ℝ → ℝ → ℕ) : Prop where
  /-- Lemma 7.1 (label `le:hole`): next to the new hole `U = (e, e')`, on the side of an older hole
  `V = (f, f')` on its right, there is a segment `[e', q]`, "of length `N` times the length of this
  image, that meets no other band and no older hole"; here `N = 450`. Proposition 8.1 (label
  `pr:dist`): on `W = U ∪ [e', q]` the logarithm of the stretch varies by at most `1.12`. Lemma 9.2
  (label `le:stable`), (2): "If `e'' ∈ K₁(S)` and `W ∖ U` is between `e'` and `e''`, then
  `|g_{e''}(Y) - g_{e'}(Y)| ≥ 0.99 |W ∖ U|`", for `e'' = f`. -/
  right_segment : ∀ e e' f f', IsHole K e e' → IsHole K f f' → e' ≤ f → birth f f' ≤ birth e e' →
    ∃ q, e' < q ∧ q ≤ f ∧ (∃ G G' : ℝ → ℝ, (∀ s ∈ Icc e q, HasDerivAt G (G' s) s ∧ G' s ≠ 0) ∧
      |G q - G e'| = 450 * |G e' - G e| ∧
      ∀ s ∈ Icc e q, ∀ s' ∈ Icc e q, |Real.log (|G' s|) - Real.log (|G' s'|)| ≤ 1.12) ∧
      ∀ Y ∈ strip YT, 0.99 * (q - e') ≤ g f Y - g e' Y
  /-- The same for a new hole `U = (f, f')` and an older hole `V = (e, e')` on its left. -/
  left_segment : ∀ e e' f f', IsHole K e e' → IsHole K f f' → e' ≤ f → birth e e' ≤ birth f f' →
    ∃ q, q < f ∧ e' ≤ q ∧ (∃ G G' : ℝ → ℝ, (∀ s ∈ Icc q f', HasDerivAt G (G' s) s ∧ G' s ≠ 0) ∧
      |G f - G q| = 450 * |G f' - G f| ∧
      ∀ s ∈ Icc q f', ∀ s' ∈ Icc q f', |Real.log (|G' s|) - Real.log (|G' s'|)| ≤ 1.12) ∧
      ∀ Y ∈ strip YT, 0.99 * (f - q) ≤ g f Y - g e' Y
  /-- Lemma 9.2 (label `le:stable`), (2): "`|g_e(Y) - g_{e'}(Y)| ≤ 1.01 |U|` for all `Y ∈ 𝒴`." -/
  width : ∀ e e', IsHole K e e' → ∀ Y ∈ strip YT, g e' Y - g e Y ≤ 1.01 * (e' - e)

/-- **Proposition 9.3** (label `pr:thick`), from Lemma 7.1 (`le:hole`), Proposition 8.1 (`pr:dist`)
and Lemma 9.2 (`le:stable`), (2). -/
theorem thick_of_adjacent (h : Adjacent K g YT birth) : Thick K g YT birth := by
  have hr := ratio_gt
  rw [lt_div_iff₀ (by norm_num)] at hr
  constructor
  · intro e e' f f' hU hV hUV hb Y hY Y' hY'
    obtain ⟨q, h1, h2, ⟨G, G', h3, h4, h5⟩, h6⟩ := h.right_segment e e' f f' hU hV hUV hb
    have hsub : Icc e' q ∪ Icc e e' ⊆ Icc e q := union_subset
      (Icc_subset_Icc_left hU.2.2.1.le) (Icc_subset_Icc_right h1.le)
    have h7 := length_ratio h1 hU.2.2.1 (fun s hs => h3 s (hsub hs)) h4
      fun s hs s' hs' => h5 s (hsub hs) s' (hsub hs')
    have h8 := h.width e e' hU Y' hY'
    have h9 := h6 Y hY
    have h10 := sub_pos.2 hU.2.2.1
    have h11 := mul_lt_mul_of_pos_right hr h10
    norm_num at h7 h8 h9 h11 ⊢
    linarith
  · intro e e' f f' hU hV hUV hb Y hY Y' hY'
    obtain ⟨q, h1, h2, ⟨G, G', h3, h4, h5⟩, h6⟩ := h.left_segment e e' f f' hU hV hUV hb
    have hsub : Icc q f ∪ Icc f f' ⊆ Icc q f' := union_subset
      (Icc_subset_Icc_right hV.2.2.1.le) (Icc_subset_Icc_left h1.le)
    have h7 := length_ratio h1 hV.2.2.1 (fun s hs => h3 s (hsub hs)) h4
      fun s hs s' hs' => h5 s (hsub hs) s' (hsub hs')
    have h8 := h.width f f' hV Y' hY'
    have h9 := h6 Y hY
    have h10 := sub_pos.2 hV.2.2.1
    have h11 := mul_lt_mul_of_pos_right hr h10
    norm_num at h7 h8 h9 h11 ⊢
    linarith

end HenonNewhouse.Tangency
