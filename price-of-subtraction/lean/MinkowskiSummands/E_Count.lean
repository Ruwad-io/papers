/-
# Part II — edge directions of Minkowski sums (`cor:count`(b), combinatorial part)

Part II of `paper/main.tex`, § 6, proof of `cor:count`(b).
`δ(Q)` is the number of lines `ℝ e` spanned by the directions `e ∈ L \ {0}` of zero-margin edges of `Q = conv V`.
-/
import MinkowskiSummands.E_Classes

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace MinkowskiSummands.E

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Helper: an edge `[a, b]` of the sum whose face is `F₁ + F₂` with two distinct points `x ≠ x'` in `F₁`. -/
theorem edge_of_sum_aux {V1 V2 : Finset (I → ℝ)} {D a b : I → ℝ}
    (hcol : ∀ z ∈ image₂ (· + ·) (argmaxD V1 D) (argmaxD V2 D), ∃ t : ℝ, z = a + t • (b - a))
    {x x' y : I → ℝ} (hx : x ∈ argmaxD V1 D) (hx' : x' ∈ argmaxD V1 D) (hy : y ∈ argmaxD V2 D) (hxx : x ≠ x') :
    IsEdgeDir V1 (x' - x) ∧ ∃ t : ℝ, t ≠ 0 ∧ b - a = t • (x' - x) := by
  obtain ⟨t1, ht1⟩ := hcol (x + y) (mem_image₂_of_mem hx hy)
  obtain ⟨t2, ht2⟩ := hcol (x' + y) (mem_image₂_of_mem hx' hy)
  have hdiff : x' - x = (t2 - t1) • (b - a) := by
    have : x' - x = (x' + y) - (x + y) := by abel
    rw [this, ht1, ht2, sub_smul]; abel
  have ht : t2 - t1 ≠ 0 := by
    intro h; apply hxx; rw [h, zero_smul, sub_eq_zero] at hdiff; exact hdiff.symm
  refine ⟨⟨D, x, hx, x', hx', hxx, rfl, fun z hz => ?_⟩, (t2 - t1)⁻¹, inv_ne_zero ht, ?_⟩
  · obtain ⟨t3, ht3⟩ := hcol (z + y) (mem_image₂_of_mem hz hy)
    refine ⟨(t3 - t1) / (t2 - t1), ?_⟩
    have hz' : z = x + (t3 - t1) • (b - a) := by
      have : z = (z + y) - (x + y) + x := by abel
      rw [this, ht3, ht1, sub_smul]; abel
    rw [hz', hdiff, smul_smul, div_mul_cancel₀ _ ht]
  · rw [hdiff, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- **Edges of a Minkowski sum** (proof of `cor:count`(b)): every edge of `conv V₁ + conv V₂` is parallel to an edge of
`conv V₁` or of `conv V₂`. -/
theorem edge_of_sum (V1 V2 : Finset (I → ℝ)) (h1 : V1.Nonempty) (h2 : V2.Nonempty) {e : I → ℝ}
    (he : IsEdgeDir (image₂ (· + ·) V1 V2) e) :
    ∃ e', (IsEdgeDir V1 e' ∨ IsEdgeDir V2 e') ∧ ∃ t : ℝ, t ≠ 0 ∧ e = t • e' := by
  obtain ⟨D, a, ha, b, hb, hab, rfl, hcol⟩ := he
  rw [argmaxD_add _ _ h1 h2] at ha hb hcol
  obtain ⟨x1, hx1, y1, hy1, rfl⟩ := mem_image₂.1 ha
  obtain ⟨x2, hx2, y2, hy2, rfl⟩ := mem_image₂.1 hb
  by_cases hx : x1 = x2
  · -- the second summand moves
    have hy : y1 ≠ y2 := by intro h; apply hab; rw [hx, h]
    have hcol' : ∀ z ∈ image₂ (· + ·) (argmaxD V2 D) (argmaxD V1 D), ∃ t : ℝ, z = (x1 + y1) + t • ((x2 + y2) - (x1 + y1)) := by
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_image₂.1 hz
      rw [add_comm u v]; exact hcol _ (mem_image₂_of_mem hv hu)
    obtain ⟨h, t, ht, he⟩ := edge_of_sum_aux hcol' hy1 hy2 hx1 hy
    exact ⟨_, Or.inr h, t, ht, he⟩
  · obtain ⟨h, t, ht, he⟩ := edge_of_sum_aux hcol hx1 hx2 hy1 hx
    exact ⟨_, Or.inl h, t, ht, he⟩

variable {n : ℕ}

/-- The lines `ℝ e` spanned by zero-margin edge directions of `conv V`. -/
noncomputable def zmLines (V : Finset (Fin n × Fin n → ℝ)) : Finset (Submodule ℝ (Fin n × Fin n → ℝ)) :=
  open Classical in
  ((V ×ˢ V).filter (fun ab => IsEdgeDir V (ab.2 - ab.1) ∧ ZM (ab.2 - ab.1))).image
    (fun ab => Submodule.span ℝ {ab.2 - ab.1})

/-- `δ(Q)`. -/
noncomputable def delta (V : Finset (Fin n × Fin n → ℝ)) : ℕ := (zmLines V).card

theorem mem_zmLines {V : Finset (Fin n × Fin n → ℝ)} {Lℓ : Submodule ℝ (Fin n × Fin n → ℝ)} :
    Lℓ ∈ zmLines V ↔ ∃ e, IsEdgeDir V e ∧ ZM e ∧ Lℓ = ℝ ∙ e := by
  classical
  unfold zmLines
  simp only [mem_image, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨-, he, hz⟩, rfl⟩; exact ⟨_, he, hz, rfl⟩
  · rintro ⟨e, he, hz, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := he.exists_mem
    exact ⟨(a, b), ⟨⟨ha, hb⟩, he, hz⟩, rfl⟩

theorem ZM_smul {z : Fin n × Fin n → ℝ} (hz : ZM z) (t : ℝ) : ZM (t • z) :=
  ⟨fun i => by simp [← mul_sum, hz.1 i], fun j => by simp [← mul_sum, hz.2 j]⟩

/-- **`cor:count`(b), first claim, two summands**: `δ(Q₁ + Q₂) ≤ δ(Q₁) + δ(Q₂)`. -/
theorem delta_sum_le (V1 V2 : Finset (Fin n × Fin n → ℝ)) (h1 : V1.Nonempty) (h2 : V2.Nonempty) :
    delta (image₂ (· + ·) V1 V2) ≤ delta V1 + delta V2 := by
  classical
  unfold delta
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro Lℓ hL
  obtain ⟨e, he, hz, rfl⟩ := mem_zmLines.1 hL
  obtain ⟨e', he', t, ht, rfl⟩ := edge_of_sum V1 V2 h1 h2 he
  have hz' : ZM e' := by
    have := ZM_smul hz t⁻¹; rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
  have hspan : (ℝ ∙ (t • e')) = ℝ ∙ e' := Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht) e'
  rw [hspan, mem_union]
  rcases he' with he' | he'
  · exact Or.inl (mem_zmLines.2 ⟨e', he', hz', rfl⟩)
  · exact Or.inr (mem_zmLines.2 ⟨e', he', hz', rfl⟩)

/-- Minkowski sum of a list of finite point sets. -/
noncomputable def msum : List (Finset (Fin n × Fin n → ℝ)) → Finset (Fin n × Fin n → ℝ)
  | [] => {0}
  | V :: Vs => image₂ (· + ·) V (msum Vs)

theorem msum_nonempty : ∀ Vs : List (Finset (Fin n × Fin n → ℝ)), (∀ V ∈ Vs, V.Nonempty) → (msum Vs).Nonempty
  | [], _ => by simp [msum]
  | V :: Vs, h => by
    simp only [msum]
    exact (h V List.mem_cons_self).image₂ (msum_nonempty Vs fun W hW => h W (List.mem_cons_of_mem _ hW))

theorem delta_singleton (q : Fin n × Fin n → ℝ) : delta ({q} : Finset _) = 0 := by
  classical
  rw [delta, card_eq_zero, eq_empty_iff_forall_notMem]
  intro Lℓ hL
  obtain ⟨e, ⟨D, a, ha, b, hb, hab, -⟩, -⟩ := mem_zmLines.1 hL
  exact hab ((mem_singleton.1 (mem_argmaxD.1 ha).1).trans (mem_singleton.1 (mem_argmaxD.1 hb).1).symm)

/-- **`cor:count`(b), first claim**: `δ(Q₁ + ⋯ + Q_r) ≤ ∑ δ(Q_i)`. -/
theorem delta_msum_le : ∀ Vs : List (Finset (Fin n × Fin n → ℝ)), (∀ V ∈ Vs, V.Nonempty) →
    delta (msum Vs) ≤ (Vs.map delta).sum
  | [], _ => by simp [msum, delta_singleton]
  | V :: Vs, h => by
    simp only [msum, List.map_cons, List.sum_cons]
    have hV := h V List.mem_cons_self
    have hVs : ∀ W ∈ Vs, W.Nonempty := fun W hW => h W (List.mem_cons_of_mem _ hW)
    exact (delta_sum_le V _ hV (msum_nonempty Vs hVs)).trans (Nat.add_le_add_left (delta_msum_le Vs hVs) _)

/-- **`cor:count`(b)**: a polytope with at most `v` vertices has `δ ≤ C(v, 2) ≤ v²/2`. -/
theorem delta_le_choose_two (V : Finset (Fin n × Fin n → ℝ)) : delta V ≤ V.card.choose 2 := by
  classical
  unfold delta
  rw [← card_powersetCard]
  set f : Finset (Fin n × Fin n → ℝ) → Submodule ℝ (Fin n × Fin n → ℝ) :=
    fun s => Submodule.span ℝ (((s ×ˢ s).image fun p => p.2 - p.1 : Finset _) : Set (Fin n × Fin n → ℝ))
  refine (card_le_card (t := (powersetCard 2 V).image f) ?_).trans card_image_le
  intro Lℓ hL
  obtain ⟨e, he, -, rfl⟩ := mem_zmLines.1 hL
  obtain ⟨D, a, ha, b, hb, hab, rfl, -⟩ := he
  have ha' := (mem_argmaxD.1 ha).1
  have hb' := (mem_argmaxD.1 hb).1
  refine mem_image.2 ⟨{a, b}, mem_powersetCard.2 ⟨by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
    card_pair hab⟩, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    simp only [coe_image, coe_product, Set.mem_image, Set.mem_prod, mem_coe, mem_insert, mem_singleton] at hz
    obtain ⟨⟨p1, p2⟩, ⟨h1, h2⟩, rfl⟩ := hz
    simp only at h1 h2 ⊢
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    apply Submodule.subset_span
    simp only [coe_image, coe_product, Set.mem_image, Set.mem_prod, mem_coe, mem_insert, mem_singleton]
    exact ⟨(a, b), ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩

/-- `C(v, 2) ≤ v²/2`. -/
theorem choose_two_le (v : ℕ) : 2 * v.choose 2 ≤ v ^ 2 := by
  rw [Nat.choose_two_right]
  have := Nat.div_mul_le_self (v * (v - 1)) 2
  have : v * (v - 1) ≤ v ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-- **`cor:count`(b)**: a Minkowski sum of `r` polytopes with at most `v` vertices each has `δ ≤ r v²/2`, in particular a
zonotope with `m` generators (segments `{0, g}`, `v = 2`) has `δ ≤ m`. -/
theorem delta_msum_vertices (Vs : List (Finset (Fin n × Fin n → ℝ))) (hne : ∀ V ∈ Vs, V.Nonempty) (v : ℕ)
    (hv : ∀ V ∈ Vs, V.card ≤ v) : 2 * delta (msum Vs) ≤ Vs.length * v ^ 2 := by
  have h1 := delta_msum_le Vs hne
  have h2 : ∀ V ∈ Vs, 2 * delta V ≤ v ^ 2 := fun V hV =>
    (Nat.mul_le_mul_left 2 (delta_le_choose_two V)).trans ((choose_two_le _).trans
      (Nat.pow_le_pow_left (hv V hV) 2))
  have h3 : 2 * (Vs.map delta).sum ≤ Vs.length * v ^ 2 := by
    rw [← List.sum_map_mul_left]
    have := List.sum_le_sum (l := Vs) (f := fun V => 2 * delta V) (g := fun _ => v ^ 2) (fun V hV => h2 V hV)
    simpa using this
  omega

theorem delta_zonotope (gs : List (Fin n × Fin n → ℝ)) :
    delta (msum (gs.map fun g => ({0, g} : Finset _))) ≤ gs.length := by
  classical
  have h1 := delta_msum_le (gs.map fun g => ({0, g} : Finset _)) (by simp)
  refine h1.trans ?_
  rw [List.map_map]
  have : ∀ g : Fin n × Fin n → ℝ, delta ({0, g} : Finset _) ≤ 1 := by
    intro g
    refine (delta_le_choose_two _).trans ?_
    by_cases hg : (0 : Fin n × Fin n → ℝ) = g
    · simp [hg]
    · rw [card_pair hg]; norm_num
  have := List.sum_le_sum (l := gs) (f := delta ∘ fun g => ({0, g} : Finset _)) (g := fun _ => 1)
    (fun g _ => this g)
  simpa using this

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.edge_of_sum
#print axioms MinkowskiSummands.E.delta_msum_le
#print axioms MinkowskiSummands.E.delta_le_choose_two
#print axioms MinkowskiSummands.E.delta_msum_vertices
#print axioms MinkowskiSummands.E.delta_zonotope
