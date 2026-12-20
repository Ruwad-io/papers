import XorUnionCircuits.C_Sidon

set_option linter.style.longLine false

open Finset

namespace XorUnionCircuits

/-- `𝔽₂^n`. -/
abbrev Fw (n : ℕ) := Fin n → ZMod 2

/-- **`def:chain`.** A linear choice chain of length `D` and width `w`: a vector `v₀`, linear maps `A_j, B_j`
of `𝔽₂^w` (steps `j = 0, …, D-1`; the article numbers them `1, …, D`), and an output map `λ`. -/
structure Chain (w N : ℕ) where
  D : ℕ
  v0 : Fw w
  A : ℕ → Fw w →ₗ[ZMod 2] Fw w
  B : ℕ → Fw w →ₗ[ZMod 2] Fw w
  lam : Fw w →ₗ[ZMod 2] Fw N

namespace Chain

variable {w N : ℕ} (K : Chain w N)

/-- `Z₀ = {v₀}`, `Z_{j+1} = A_j(Z_j) ∪ B_j(Z_j)`. -/
def Z : ℕ → Finset (Fw w)
  | 0 => {K.v0}
  | j + 1 => (Z j).image (K.A j) ∪ (Z j).image (K.B j)

/-- The chain produces `λ(Z_D)`. -/
def produces : Finset (Fw N) := (K.Z K.D).image K.lam

/-- The rank of step `j`: `rank (A_j + B_j)`. -/
noncomputable def rk (j : ℕ) : ℕ := Module.finrank (ZMod 2) (LinearMap.range (K.A j + K.B j))

/-- `Q k b = λ A_{b+k-1} ⋯ A_b`. -/
def Q : ℕ → ℕ → (Fw w →ₗ[ZMod 2] Fw N)
  | 0, _ => K.lam
  | k + 1, b => Q k (b + 1) ∘ₗ K.A b

/-- `P b = λ A_{D-1} ⋯ A_b`. -/
def P (b : ℕ) : Fw w →ₗ[ZMod 2] Fw N := K.Q (K.D - b) b

theorem P_succ {b : ℕ} (hb : b < K.D) : K.P b = K.P (b + 1) ∘ₗ K.A b := by
  unfold P
  obtain ⟨k, hk⟩ : ∃ k, K.D - b = k + 1 := ⟨K.D - b - 1, by omega⟩
  rw [hk, Q, show K.D - (b + 1) = k by omega]

theorem P_D : K.P K.D = K.lam := by simp [P, Q]

/-- `T_b = λ A_{D-1} ⋯ A_b (Z_b)`: the words `t(c)` with `c` supported on the first `b` steps. -/
def Tset (b : ℕ) : Finset (Fw N) := (K.Z b).image (K.P b)

/-- `Δ_b = λ A_{D-1} ⋯ A_{b+1} (range (A_b + B_b))`. -/
def Δ (b : ℕ) : Submodule (ZMod 2) (Fw N) := (LinearMap.range (K.A b + K.B b)).map (K.P (b + 1))

theorem Tset_D : K.Tset K.D = K.produces := by simp [Tset, produces, P_D]

theorem Tset_zero : K.Tset 0 = {K.P 0 K.v0} := by simp [Tset, Z]

theorem Tset_mono {b : ℕ} (hb : b < K.D) : K.Tset b ⊆ K.Tset (b + 1) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  refine mem_image.2 ⟨K.A b y, mem_union_left _ (mem_image_of_mem _ hy), ?_⟩
  rw [K.P_succ hb]; rfl

theorem Tset_new {b : ℕ} (hb : b < K.D) {x : Fw N} (hx : x ∈ K.Tset (b + 1)) (hx' : x ∉ K.Tset b) :
    ∃ y ∈ K.Tset b, x + y ∈ K.Δ b := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  rcases mem_union.1 hy with hy | hy
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact absurd (mem_image.2 ⟨z, hz, by rw [K.P_succ hb]; rfl⟩) hx'
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    refine ⟨K.P b z, mem_image_of_mem _ hz, ?_⟩
    refine ⟨(K.A b + K.B b) z, LinearMap.mem_range_self _ _, ?_⟩
    rw [K.P_succ hb, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    exact add_comm _ _

theorem card_Z_le : ∀ b, (K.Z b).card ≤ 2 ^ b
  | 0 => by simp [Z]
  | b + 1 => by
    rw [Z, pow_succ]
    refine (card_union_le _ _).trans ?_
    have := card_Z_le b
    have h1 := card_image_le (s := K.Z b) (f := K.A b)
    have h2 := card_image_le (s := K.Z b) (f := K.B b)
    omega

open Classical in
/-- Ordered pairs of distinct words of `T_b` whose sum lies in some `Δ_j`, `j < b`. -/
noncomputable def Prs (b : ℕ) : Finset (Fw N × Fw N) :=
  ((K.Tset b) ×ˢ (K.Tset b)).filter (fun p => p.1 ≠ p.2 ∧ ∃ j < b, p.1 + p.2 ∈ K.Δ j)

theorem Prs_count : ∀ b ≤ K.D, 2 * ((K.Tset b).card - 1) ≤ (K.Prs b).card
  | 0, _ => by simp [Tset_zero]
  | b + 1, hb => by
    classical
    have ih := Prs_count b (by omega)
    have hb' : b < K.D := by omega
    set New := K.Tset (b + 1) \ K.Tset b with hNew
    have hpart : ∀ x ∈ New, ∃ y ∈ K.Tset b, x + y ∈ K.Δ b := fun x hx =>
      K.Tset_new hb' (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
    choose! y hy hyΔ using hpart
    have hxnot : ∀ x ∈ New, x ∉ K.Tset b := fun x hx => (mem_sdiff.1 hx).2
    have hxin : ∀ x ∈ New, x ∈ K.Tset (b + 1) := fun x hx => (mem_sdiff.1 hx).1
    have hne : ∀ x ∈ New, x ≠ y x := fun x hx h => hxnot x hx (h ▸ hy x hx)
    set I1 := New.image (fun x => (x, y x))
    set I2 := New.image (fun x => (y x, x))
    have hI1 : I1.card = New.card := card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj h).1)
    have hI2 : I2.card = New.card := card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj h).2)
    have hsub : K.Prs b ∪ I1 ∪ I2 ⊆ K.Prs (b + 1) := by
      intro p hp
      simp only [Prs, mem_union, mem_filter, mem_product] at hp ⊢
      rcases hp with (⟨⟨h1, h2⟩, h3, j, hj, h4⟩ | hp) | hp
      · exact ⟨⟨K.Tset_mono hb' h1, K.Tset_mono hb' h2⟩, h3, j, by omega, h4⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        exact ⟨⟨hxin x hx, K.Tset_mono hb' (hy x hx)⟩, hne x hx, b, by omega, hyΔ x hx⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        refine ⟨⟨K.Tset_mono hb' (hy x hx), hxin x hx⟩, (hne x hx).symm, b, by omega, ?_⟩
        rw [add_comm]; exact hyΔ x hx
    have d1 : Disjoint (K.Prs b) I1 := by
      rw [disjoint_left]; intro p hp hp'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp'
      exact hxnot x hx (mem_product.1 (mem_filter.1 hp).1).1
    have d2 : Disjoint (K.Prs b ∪ I1) I2 := by
      rw [disjoint_left]; intro p hp hp'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp'
      rcases mem_union.1 hp with hp | hp
      · exact hxnot x hx (mem_product.1 (mem_filter.1 hp).1).2
      · obtain ⟨x', hx', e⟩ := mem_image.1 hp
        simp only [Prod.mk.injEq] at e
        exact hxnot x hx (e.2 ▸ hy x' hx')
    have hc := card_le_card hsub
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hI1, hI2] at hc
    have hcard : (K.Tset (b + 1)).card = (K.Tset b).card + New.card := by
      rw [hNew, card_sdiff_of_subset (K.Tset_mono hb')]
      have := card_le_card (K.Tset_mono hb'); omega
    omega

open Classical in
/-- The nonzero words of `Δ = ⋃_j Δ_j`. -/
noncomputable def Dstar : Finset (Fw N) :=
  (range K.D).biUnion (fun j => univ.filter (fun v => v ∈ K.Δ j ∧ v ≠ 0))

theorem card_Δ_nonzero (j : ℕ) [DecidablePred (· ∈ K.Δ j)] :
    (univ.filter (fun v => v ∈ K.Δ j ∧ v ≠ 0)).card ≤ 2 ^ K.rk j - 1 := by
  classical
  have h1 : (univ.filter (fun v => v ∈ K.Δ j ∧ v ≠ 0)) = (univ.filter (fun v => v ∈ K.Δ j)).erase 0 := by
    ext v; simp [and_comm]
  have h2 : (univ.filter (fun v => v ∈ K.Δ j)).card = 2 ^ Module.finrank (ZMod 2) (K.Δ j) := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := K.Δ j), ZMod.card]
  have h3 : Module.finrank (ZMod 2) (K.Δ j) ≤ K.rk j := Submodule.finrank_map_le _ _
  have h4 : (0 : Fw N) ∈ univ.filter (fun v => v ∈ K.Δ j) := by simp
  rw [h1, card_erase_of_mem h4, h2]
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h3
  omega

theorem card_Dstar : K.Dstar.card ≤ ∑ j ∈ range K.D, (2 ^ K.rk j - 1) := by
  classical
  refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  convert K.card_Δ_nonzero j

/-- **`thm:rank`.** Let a chain of length `D`, with steps of ranks `r_j`, produce `T`, and let `κ ≥ 1` be such
that every nonzero word is the sum of at most `κ` unordered pairs of words of `T` (equivalently: of at most
`2κ` ordered pairs). Then `|T| - 1 ≤ κ ∑_j (2^{r_j} - 1)`. -/
theorem rank_bound (κ : ℕ)
    (hκ : ∀ v : Fw N, v ≠ 0 → ((K.produces ×ˢ K.produces).filter (fun p => p.1 + p.2 = v)).card ≤ 2 * κ) :
    K.produces.card - 1 ≤ κ * ∑ j ∈ range K.D, (2 ^ K.rk j - 1) := by
  classical
  have h1 := K.Prs_count K.D le_rfl
  rw [Tset_D] at h1
  have hsub : K.Prs K.D ⊆ (K.produces ×ˢ K.produces).filter (fun p => p.1 + p.2 ∈ K.Dstar) := by
    intro p hp
    simp only [Prs, mem_filter, Tset_D] at hp
    obtain ⟨hpp, hne, j, hj, hΔ⟩ := hp
    refine mem_filter.2 ⟨hpp, mem_biUnion.2 ⟨j, mem_range.2 hj, mem_filter.2 ⟨mem_univ _, hΔ, ?_⟩⟩⟩
    intro h0; exact hne (Circuit.eq_of_add_eq_zero' h0)
  have h2 := card_le_card hsub
  have h3 := card_le_mul_card_image ((K.produces ×ˢ K.produces).filter (fun p => p.1 + p.2 ∈ K.Dstar))
    (2 * κ) (f := fun p => p.1 + p.2) (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      have hv0 : p.1 + p.2 ≠ 0 := by
        have := (mem_filter.1 hp).2
        obtain ⟨j, -, hj⟩ := mem_biUnion.1 this
        exact (mem_filter.1 hj).2.2
      refine le_trans (card_le_card ?_) (hκ _ hv0)
      intro q hq
      simp only [mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩)
  have h4 : ((K.produces ×ˢ K.produces).filter (fun p => p.1 + p.2 ∈ K.Dstar)).image (fun p => p.1 + p.2)
      ⊆ K.Dstar := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 hp).2
  have h5 := card_le_card h4
  have h6 := K.card_Dstar
  have h7 : κ * (2 * K.Dstar.card) ≤ κ * (2 * ∑ j ∈ range K.D, (2 ^ K.rk j - 1)) := by
    apply Nat.mul_le_mul_left; omega
  nlinarith


/-- For a Sidon set, every nonzero word is the sum of at most one unordered pair (two ordered pairs). -/
theorem sidon_pairs {T : Finset (Fw N)} (hT : IsSidon (T : Set (Fw N))) (v : Fw N) (hv : v ≠ 0) :
    ((T ×ˢ T).filter (fun p => p.1 + p.2 = v)).card ≤ 2 * 1 := by
  by_cases h : ((T ×ˢ T).filter (fun p => p.1 + p.2 = v)).Nonempty
  · obtain ⟨⟨x, y⟩, hxy⟩ := h
    simp only [mem_filter, mem_product] at hxy
    obtain ⟨⟨hx, hy⟩, rfl⟩ := hxy
    have hne : x ≠ y := fun h => hv (by rw [h]; exact zmod2_add_self y)
    have hsub : (T ×ˢ T).filter (fun p => p.1 + p.2 = x + y) ⊆ {(x, y), (y, x)} := by
      rintro ⟨x', y'⟩ hp
      simp only [mem_filter, mem_product] at hp
      obtain ⟨⟨hx', hy'⟩, e⟩ := hp
      rcases hT x hx y hy x' hx' y' hy' hne e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · rw [not_nonempty_iff_eq_empty] at h; rw [h]; simp

/-- **`thm:rank`, Sidon case.** If `T` is a Sidon set, `∑_j (2^{r_j} - 1) ≥ |T| - 1`. -/
theorem rank_sidon (hT : IsSidon (K.produces : Set (Fw N))) :
    K.produces.card - 1 ≤ ∑ j ∈ range K.D, (2 ^ K.rk j - 1) := by
  have := K.rank_bound 1 (sidon_pairs hT)
  simpa using this

/-- **`thm:rank`, bounded ranks.** If `T` is a Sidon set and all steps have rank at most `r`, then at least
`(|T| - 1)/(2^r - 1)` steps have positive rank. -/
theorem rank_sidon_bounded (hT : IsSidon (K.produces : Set (Fw N))) (r : ℕ)
    (hr : ∀ j < K.D, K.rk j ≤ r) :
    K.produces.card - 1 ≤ (2 ^ r - 1) * ((range K.D).filter (fun j => 0 < K.rk j)).card := by
  refine (K.rank_sidon hT).trans ?_
  rw [← sum_filter_add_sum_filter_not (range K.D) (fun j => 0 < K.rk j)]
  have h0 : ∑ j ∈ (range K.D).filter (fun j => ¬ 0 < K.rk j), (2 ^ K.rk j - 1) = 0 := by
    apply sum_eq_zero; intro j hj
    simp only [mem_filter, not_lt, Nat.le_zero] at hj
    rw [hj.2]; simp
  rw [h0, add_zero, mul_comm]
  refine sum_le_card_nsmul _ _ _ fun j hj => ?_
  have := hr j (mem_range.1 (mem_filter.1 hj).1)
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) this
  omega

/-- **`thm:rank`: some step of large rank.** If `T` is a Sidon set with `|T| = 2^m` and `D ≥ 1`, some step has
`2^m ≤ D · 2^{r_j}`, i.e. rank at least `m - log₂ D`. -/
theorem rank_sidon_large (hT : IsSidon (K.produces : Set (Fw N))) {m : ℕ} (hm : K.produces.card = 2 ^ m)
    (hD : 1 ≤ K.D) : ∃ j < K.D, 2 ^ m ≤ K.D * 2 ^ K.rk j := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range K.D) K.rk ⟨0, mem_range.2 hD⟩
  refine ⟨j, mem_range.1 hj, ?_⟩
  have h1 := K.rank_sidon hT
  have h2 : ∑ i ∈ range K.D, (2 ^ K.rk i - 1) ≤ K.D * (2 ^ K.rk j - 1) := by
    have := sum_le_card_nsmul (range K.D) (fun i => 2 ^ K.rk i - 1) (2 ^ K.rk j - 1) (fun i hi => by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (hmax i hi); omega)
    simpa using this
  have hp : 1 ≤ 2 ^ K.rk j := Nat.one_le_two_pow
  rw [hm] at h1
  have : K.D * (2 ^ K.rk j - 1) = K.D * 2 ^ K.rk j - K.D := by
    rw [Nat.mul_sub, mul_one]
  have h3 : K.D ≤ K.D * 2 ^ K.rk j := Nat.le_mul_of_pos_right _ hp
  omega

theorem Tset_card_le (b : ℕ) : (K.Tset b).card ≤ 2 ^ b := card_image_le.trans (K.card_Z_le b)

theorem Tset_succ_sub {b : ℕ} (hb : b < K.D) :
    K.Tset (b + 1) ⊆ K.Tset b ∪ (K.Z b).image (fun z => K.P (b + 1) (K.B b z)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  rcases mem_union.1 hy with hy | hy
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact mem_union_left _ (mem_image.2 ⟨z, hz, by rw [K.P_succ hb]; rfl⟩)
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact mem_union_right _ (mem_image_of_mem _ hz)

theorem Tset_succ_card {b : ℕ} (hb : b < K.D) : (K.Tset (b + 1)).card ≤ (K.Tset b).card + 2 ^ b := by
  refine (card_le_card (K.Tset_succ_sub hb)).trans ((card_union_le _ _).trans ?_)
  have := card_image_le (s := K.Z b) (f := fun z => K.P (b + 1) (K.B b z))
  have := K.card_Z_le b
  omega

theorem Tset_growth (b : ℕ) : ∀ k, b + k ≤ K.D → (K.Tset (b + k)).card + 2 ^ b ≤ (K.Tset b).card + 2 ^ (b + k)
  | 0, _ => by simp
  | k + 1, h => by
    have ih := Tset_growth b k (by omega)
    have := K.Tset_succ_card (b := b + k) (by omega)
    rw [← add_assoc, pow_succ]
    omega

theorem Tset_sub_D : ∀ k b, b + k = K.D → K.Tset b ⊆ K.produces
  | 0, b, h => by rw [← K.Tset_D, ← h, add_zero]
  | k + 1, b, h => (K.Tset_mono (by omega)).trans (Tset_sub_D k (b + 1) (by omega))

/-- **`thm:rank`, last statement.** If `T` is a Sidon set with `|T| = 2^m` and `D = m`, then the step `b`
(numbered from `1` in the article, from `0` here) has rank at least `b + 1`; hence `∑_j r_j ≥ m(m+1)/2`. -/
theorem rank_sidon_exact (hT : IsSidon (K.produces : Set (Fw N))) (hm : K.produces.card = 2 ^ K.D) :
    (∀ b < K.D, b + 1 ≤ K.rk b) ∧ K.D * (K.D + 1) ≤ 2 * ∑ j ∈ range K.D, K.rk j := by
  classical
  have hT_b : ∀ b ≤ K.D, (K.Tset b).card = 2 ^ b := by
    intro b hb
    have := K.Tset_growth b (K.D - b) (by omega)
    rw [show b + (K.D - b) = K.D by omega, Tset_D, hm] at this
    have := K.Tset_card_le b
    omega
  have hrk : ∀ b < K.D, b + 1 ≤ K.rk b := by
    intro b hb
    set New := K.Tset (b + 1) \ K.Tset b with hNew
    have hcard : New.card = 2 ^ b := by
      rw [hNew, card_sdiff_of_subset (K.Tset_mono hb), hT_b (b + 1) (by omega), hT_b b hb.le, pow_succ]
      omega
    have hpart : ∀ x ∈ New, ∃ y ∈ K.Tset b, x + y ∈ K.Δ b := fun x hx =>
      K.Tset_new hb (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
    choose! y hy hyΔ using hpart
    have hsubT : ∀ b' ≤ K.D, K.Tset b' ⊆ K.produces := fun b' hb' =>
      K.Tset_sub_D (K.D - b') b' (by omega)
    have hinj : Set.InjOn (fun x => x + y x) New := by
      intro x hx x' hx' e
      simp only at e
      have hxT := hsubT (b + 1) hb (mem_sdiff.1 hx).1
      have hx'T := hsubT (b + 1) hb (mem_sdiff.1 hx').1
      have hyT := hsubT b hb.le (hy x hx)
      have hy'T := hsubT b hb.le (hy x' hx')
      have hne : x ≠ y x := fun h => (mem_sdiff.1 hx).2 (h ▸ hy x hx)
      rcases hT x hxT (y x) hyT x' hx'T (y x') hy'T hne e with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (h ▸ hy x' hx') (mem_sdiff.1 hx).2
    have hsub : New.image (fun x => x + y x) ⊆ univ.filter (fun v => v ∈ K.Δ b ∧ v ≠ 0) := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      refine mem_filter.2 ⟨mem_univ _, hyΔ x hx, fun h0 => ?_⟩
      exact (mem_sdiff.1 hx).2 ((Circuit.eq_of_add_eq_zero' h0) ▸ hy x hx)
    have h1 := card_le_card hsub
    rw [card_image_of_injOn hinj, hcard] at h1
    have h2 := K.card_Δ_nonzero b
    have h4 : 1 ≤ 2 ^ K.rk b := Nat.one_le_two_pow
    have h3 : 2 ^ b < 2 ^ K.rk b := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
  refine ⟨hrk, ?_⟩
  have hsum : ∀ n ≤ K.D, n * (n + 1) ≤ 2 * ∑ j ∈ range n, K.rk j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ]
      have := ih (by omega)
      have := hrk n (by omega)
      nlinarith
  exact hsum K.D le_rfl

end Chain

/-- **`cor:rankparabola`(a).** For `m ≥ 1`, every identification `e` of `𝔽_{2^m} × 𝔽_{2^m}` with `𝔽₂^{2m}` and every
chain producing the cubic parabola `e(S_m)` all of whose steps have rank at most `r`: at least
`(2^m - 1)/(2^r - 1)` steps have positive rank; for `r = 1`, at least `2^m - 1` steps of rank one. -/
theorem rank_parabola {m w : ℕ} (hm : m ≠ 0)
    (e : (GaloisField 2 m × GaloisField 2 m) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2))
    (K : Chain w (2 * m)) (hK : K.produces = (cubicParabola m).image e) (r : ℕ)
    (hr : ∀ j < K.D, K.rk j ≤ r) :
    2 ^ m - 1 ≤ (2 ^ r - 1) * ((range K.D).filter (fun j => 0 < K.rk j)).card := by
  have hS : IsSidon ((K.produces : Finset _) : Set (Fin (2 * m) → ZMod 2)) := by
    rw [hK, coe_image]
    exact sidon_image e.toLinearMap.toAddMonoidHom e.injective (cubicParabola_sidon m)
  have hc : K.produces.card = 2 ^ m := by
    rw [hK, card_image_of_injective _ e.injective, cubicParabola_card m hm]
  have := K.rank_sidon_bounded hS r hr
  rwa [hc] at this

end XorUnionCircuits

#print axioms XorUnionCircuits.Chain.rank_bound
#print axioms XorUnionCircuits.Chain.rank_sidon
#print axioms XorUnionCircuits.Chain.rank_sidon_bounded
#print axioms XorUnionCircuits.Chain.rank_sidon_large
#print axioms XorUnionCircuits.Chain.rank_sidon_exact
#print axioms XorUnionCircuits.rank_parabola
