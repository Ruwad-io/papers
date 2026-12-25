/-
# Part II — elementary polyhedral facts used in `lem:select`

Part II of `paper/main.tex`, proof of `lem:select`.

* `lex_argmax`: for small `ε > 0`, the maximizers of `φ + ε ψ` are the maximizers of `ψ` among those of `φ`
  (a face of a face is a face);
* `dir_deriv`: for large `t`, `max (φ + t ψ) = t max ψ + max_{argmax ψ} φ` (support function of a face);
* `exists_generic`: finitely many linear forms, each non-zero on a subspace `W`, are simultaneously non-zero at some
  point of `W` (a subspace is not a finite union of proper subspaces — the form used in the article);
* `exists_edge`: a finite set with two distinct points has an edge, i.e. a direction `D` whose maximizers are
  collinear and contain two distinct points.
-/
import MinkowskiSummands.E_Prune

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace MinkowskiSummands.E

theorem dot_comm {I : Type} [Fintype I] (x y : I → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_add_right {I : Type} [Fintype I] (x y w : I → ℝ) : dot x (y + w) = dot x y + dot x w := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_smul_right {I : Type} [Fintype I] (c : ℝ) (x w : I → ℝ) : dot x (c • w) = c * dot x w := by
  simp [dot, mul_sum, mul_left_comm]

theorem dot_sub_left' {I : Type} [Fintype I] (x y w : I → ℝ) : dot (x - y) w = dot x w - dot y w := by
  simp [dot, sub_mul, sum_sub_distrib]

theorem dot_sub_right {I : Type} [Fintype I] (x y w : I → ℝ) : dot x (y - w) = dot x y - dot x w := by
  simp [dot, mul_sub, sum_sub_distrib]

theorem dot_self_pos {I : Type} [Fintype I] {x : I → ℝ} (hx : x ≠ 0) : 0 < dot x x := by
  have : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i, hi⟩ := this
  unfold dot
  have h1 : 0 < x i * x i := mul_self_pos.2 hi
  calc (0 : ℝ) < x i * x i := h1
    _ ≤ ∑ j, x j * x j := single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)

/-- Maximizers of `ψ` on `s`. -/
noncomputable def argmaxR {α : Type*} (s : Finset α) (ψ : α → ℝ) : Finset α :=
  by classical exact s.filter fun a => ∀ b ∈ s, ψ b ≤ ψ a

theorem mem_argmaxR {α : Type*} {s : Finset α} {ψ : α → ℝ} {a : α} :
    a ∈ argmaxR s ψ ↔ a ∈ s ∧ ∀ b ∈ s, ψ b ≤ ψ a := by
  classical
  unfold argmaxR; simp

theorem argmaxR_nonempty {α : Type*} {s : Finset α} (hs : s.Nonempty) (ψ : α → ℝ) :
    (argmaxR s ψ).Nonempty := by
  obtain ⟨a, ha, e⟩ := exists_mem_eq_sup' hs ψ
  exact ⟨a, mem_argmaxR.2 ⟨ha, fun b hb => e ▸ le_sup' ψ hb⟩⟩

/-- Lexicographic maximization: for small `ε > 0`, `a` maximizes `φ + ε ψ` iff it maximizes `φ`, and `ψ` among the
maximizers of `φ`. -/
theorem lex_argmax {α : Type*} (s : Finset α) (φ ψ : α → ℝ) :
    ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → ∀ a ∈ s,
      ((∀ b ∈ s, φ b + ε * ψ b ≤ φ a + ε * ψ a) ↔
        ((∀ b ∈ s, φ b ≤ φ a) ∧ ∀ b ∈ s, (∀ c ∈ s, φ c ≤ φ b) → ψ b ≤ ψ a)) := by
  classical
  set K := ∑ b ∈ s, |ψ b| with hK
  have hK0 : 0 ≤ K := sum_nonneg fun b _ => abs_nonneg _
  have hKb : ∀ b ∈ s, |ψ b| ≤ K := fun b hb =>
    single_le_sum (f := fun b => |ψ b|) (fun b _ => abs_nonneg _) hb
  set P := (s ×ˢ s).filter fun p => φ p.1 < φ p.2 with hP
  have memP : ∀ b ∈ s, ∀ c ∈ s, φ b < φ c → (b, c) ∈ P := by
    intro b hb c hc h; rw [hP, mem_filter, mem_product]; exact ⟨⟨hb, hc⟩, h⟩
  -- the smallest positive gap of `φ`
  obtain ⟨g, hg0, hg⟩ : ∃ g > 0, ∀ b ∈ s, ∀ c ∈ s, φ b < φ c → g ≤ φ c - φ b := by
    by_cases hne : P.Nonempty
    · refine ⟨P.inf' hne (fun p => φ p.2 - φ p.1), ?_, ?_⟩
      · obtain ⟨p, hp, e⟩ := exists_mem_eq_inf' hne (fun p => φ p.2 - φ p.1)
        rw [e]; have := (mem_filter.1 hp).2; linarith
      · intro b hb c hc hbc
        exact inf'_le (fun p : α × α => φ p.2 - φ p.1) (memP b hb c hc hbc)
    · exact ⟨1, one_pos, fun b hb c hc hbc => (hne ⟨(b, c), memP b hb c hc hbc⟩).elim⟩
  refine ⟨g / (2 * K + 1), div_pos hg0 (by linarith), ?_⟩
  intro ε hε hεle a ha
  have h2K : 2 * K * ε < g := by
    have : ε * (2 * K + 1) ≤ g := (le_div_iff₀ (by linarith)).1 hεle
    nlinarith
  constructor
  · intro hmax
    have hφ : ∀ b ∈ s, φ b ≤ φ a := by
      intro b hb
      by_contra hlt; push Not at hlt
      have h1 := hg a ha b hb hlt
      have h2 := hmax b hb
      have h3 := abs_le.1 (hKb a ha)
      have h4 := abs_le.1 (hKb b hb)
      nlinarith
    refine ⟨hφ, fun b hb hbmax => ?_⟩
    have := hmax b hb
    have heq : φ b = φ a := le_antisymm (hφ b hb) (hbmax a ha)
    have : ε * ψ b ≤ ε * ψ a := by linarith
    exact le_of_mul_le_mul_left this hε
  · rintro ⟨hφ, hψ⟩ b hb
    by_cases hlt : φ b < φ a
    · have h1 := hg b hb a ha hlt
      have h3 := abs_le.1 (hKb a ha)
      have h4 := abs_le.1 (hKb b hb)
      nlinarith
    · have heq : φ b = φ a := le_antisymm (hφ b hb) (not_lt.1 hlt)
      have := hψ b hb (fun c hc => heq ▸ hφ c hc)
      nlinarith

/-- **Support function of a face.** For large `t`, `max_s (φ + t ψ) = t · max_s ψ + max_{argmax ψ} φ`. -/
theorem dir_deriv {α : Type*} (s : Finset α) (hs : s.Nonempty) (φ ψ : α → ℝ) :
    ∃ T, ∀ t ≥ T, s.sup' hs (fun a => φ a + t * ψ a) =
      t * s.sup' hs ψ + (argmaxR s ψ).sup' (argmaxR_nonempty hs ψ) φ := by
  obtain ⟨ε0, hε0, hlex⟩ := lex_argmax s ψ φ
  refine ⟨1 / ε0, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hε : 1 / t ≤ ε0 := by
    rw [div_le_iff₀ ht0]; rw [ge_iff_le, div_le_iff₀ hε0] at ht; linarith
  obtain ⟨a, ha, e⟩ := exists_mem_eq_sup' hs (fun a => ψ a + 1 / t * φ a)
  have hamax : ∀ b ∈ s, ψ b + 1 / t * φ b ≤ ψ a + 1 / t * φ a := fun b hb =>
    e ▸ le_sup' (fun a => ψ a + 1 / t * φ a) hb
  obtain ⟨hψa, hφa⟩ := (hlex (1 / t) (by positivity) hε a ha).1 hamax
  have hsupψ : s.sup' hs ψ = ψ a := le_antisymm (sup'_le _ _ hψa) (le_sup' ψ ha)
  have haR : a ∈ argmaxR s ψ := mem_argmaxR.2 ⟨ha, hψa⟩
  have hsupφ : (argmaxR s ψ).sup' (argmaxR_nonempty hs ψ) φ = φ a := by
    refine le_antisymm (sup'_le _ _ fun b hb => ?_) (le_sup' φ haR)
    obtain ⟨hb, hbm⟩ := mem_argmaxR.1 hb
    exact hφa b hb hbm
  rw [hsupψ, hsupφ]
  refine le_antisymm (sup'_le _ _ fun b hb => ?_) ?_
  · have := hamax b hb
    have : t * (ψ b + 1 / t * φ b) ≤ t * (ψ a + 1 / t * φ a) := mul_le_mul_of_nonneg_left this ht0.le
    field_simp at this
    linarith
  · exact le_trans (le_of_eq (by ring)) (le_sup' (fun a => φ a + t * ψ a) ha)

/-- **Generic choice.** If each of finitely many vectors `e k` pairs non-trivially with some element of the subspace
`W`, then some element of `W` pairs non-trivially with all of them. -/
theorem exists_generic {I : Type} {ι : Type*} [Fintype I] [DecidableEq ι] (W : Submodule ℝ (I → ℝ))
    (S : Finset ι) (e : ι → I → ℝ) (h : ∀ k ∈ S, ∃ u ∈ W, dot (e k) u ≠ 0) :
    ∃ D ∈ W, ∀ k ∈ S, dot (e k) D ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | insert k0 S hk0 ih =>
    obtain ⟨D, hDW, hD⟩ := ih fun k hk => h k (mem_insert_of_mem hk)
    by_cases h0 : dot (e k0) D ≠ 0
    · exact ⟨D, hDW, fun k hk => (mem_insert.1 hk).elim (fun h => h ▸ h0) (hD k)⟩
    push Not at h0
    obtain ⟨u, huW, hu⟩ := h k0 (mem_insert_self _ _)
    obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset
      (insert (0 : ℝ) (S.image fun k => -dot (e k) D / dot (e k) u))
    rw [mem_insert, not_or, mem_image] at hδ
    obtain ⟨hδ0, hδS⟩ := hδ
    have hlin : ∀ k, dot (e k) (D + δ • u) = dot (e k) D + δ * dot (e k) u := by
      intro k; rw [dot_add_right, dot_smul_right]
    refine ⟨D + δ • u, W.add_mem hDW (W.smul_mem δ huW), fun k hk => ?_⟩
    rw [hlin]
    rcases mem_insert.1 hk with rfl | hk
    · rw [h0, zero_add]; exact mul_ne_zero hδ0 hu
    · by_cases hku : dot (e k) u = 0
      · rw [hku, mul_zero, add_zero]; exact hD k hk
      · intro hsum
        apply hδS
        refine ⟨k, hk, ?_⟩
        field_simp
        linarith

/-- **Every finite set with two distinct points has an edge**: a direction `D` whose maximizers in `F` are
collinear and contain two distinct points. -/
theorem exists_edge {I : Type} [Fintype I] [DecidableEq I] (F : Finset (I → ℝ)) {p0 q0 : I → ℝ}
    (hp0 : p0 ∈ F) (hq0 : q0 ∈ F) (hpq : p0 ≠ q0) :
    ∃ D : I → ℝ, ∃ a ∈ argmaxD F D, ∃ b ∈ argmaxD F D, a ≠ b ∧
      ∀ x ∈ argmaxD F D, ∃ t : ℝ, x = a + t • (b - a) := by
  classical
  -- a point of maximal norm is exposed by itself
  obtain ⟨a, ha, hamax⟩ := exists_max_image F (fun x => dot x x) ⟨p0, hp0⟩
  set α : (I → ℝ) → ℝ := fun p => dot a a - dot p a with hα
  have hαpos : ∀ p ∈ F, p ≠ a → 0 < α p := by
    intro p hp hpa
    have h1 := dot_self_pos (sub_ne_zero.2 hpa)
    have h2 := hamax p hp
    simp only [dot_sub_left', dot_sub_right] at h1
    rw [dot_comm a p] at h1
    simp only [hα]; nlinarith
  set F' := F.erase a with hF'
  have hF'ne : F'.Nonempty := by
    by_cases h : p0 = a
    · exact ⟨q0, mem_erase.2 ⟨fun h' => hpq (h.trans h'.symm), hq0⟩⟩
    · exact ⟨p0, mem_erase.2 ⟨h, hp0⟩⟩
  -- vectors to avoid
  set S1 := F'.image fun p => p - a
  set S2 := ((F' ×ˢ F').filter fun pq => ¬ ∃ t : ℝ, pq.2 - a = t • (pq.1 - a)).image
    fun pq => α pq.1 • (pq.2 - a) - α pq.2 • (pq.1 - a)
  have hS : ∀ v ∈ S1 ∪ S2, ∃ u ∈ (⊤ : Submodule ℝ (I → ℝ)), dot (id v) u ≠ 0 := by
    intro v hv
    refine ⟨v, trivial, (dot_self_pos ?_).ne'⟩
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      exact sub_ne_zero.2 (mem_erase.1 hp).1
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hv
      obtain ⟨hpq', hnot⟩ := mem_filter.1 hpq
      obtain ⟨hp, hq⟩ := mem_product.1 hpq'
      intro h0
      apply hnot
      have hαp := hαpos p (mem_erase.1 hp).2 (mem_erase.1 hp).1
      refine ⟨α q / α p, ?_⟩
      have : α p • (q - a) = α q • (p - a) := sub_eq_zero.1 h0
      calc q - a = (1 / α p) • (α p • (q - a)) := by
            rw [smul_smul, one_div, inv_mul_cancel₀ hαp.ne', one_smul]
        _ = (α q / α p) • (p - a) := by rw [this, smul_smul]; congr 1; field_simp
  obtain ⟨D1', -, hD1'⟩ := exists_generic ⊤ (S1 ∪ S2) id hS
  -- orient `D1` so that some `p - a` pairs positively
  obtain ⟨D1, hD1, hpos⟩ : ∃ D1 : I → ℝ, (∀ v ∈ S1 ∪ S2, dot v D1 ≠ 0) ∧
      ∃ p ∈ F', 0 < dot (p - a) D1 := by
    obtain ⟨p, hp⟩ := hF'ne
    have hne := hD1' (p - a) (mem_union_left _ (mem_image_of_mem _ hp))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-D1', fun v hv => ?_, p, hp, ?_⟩
      · rw [show -D1' = (-1 : ℝ) • D1' by simp, dot_smul_right]; simpa using hD1' v hv
      · rw [show -D1' = (-1 : ℝ) • D1' by simp, dot_smul_right]; simp only [id] at hlt; linarith
    · exact ⟨D1', hD1', p, hp, hgt⟩
  set d : (I → ℝ) → ℝ := fun p => dot (p - a) D1 with hd
  set P := F'.filter fun p => 0 < d p with hP
  have hPne : P.Nonempty := by
    obtain ⟨p, hp, h⟩ := hpos; exact ⟨p, mem_filter.2 ⟨hp, h⟩⟩
  set r : (I → ℝ) → ℝ := fun p => α p / d p with hr
  set ts := P.inf' hPne r with hts
  obtain ⟨b, hbP, hbr⟩ := exists_mem_eq_inf' hPne r
  have hbF' := (mem_filter.1 hbP).1
  have hrpos : ∀ p ∈ P, 0 < r p := by
    intro p hp
    obtain ⟨hp', hdp⟩ := mem_filter.1 hp
    exact div_pos (hαpos p (mem_erase.1 hp').2 (mem_erase.1 hp').1) hdp
  have hts0 : 0 < ts := by rw [hts, hbr]; exact hrpos b hbP
  set Ds := a + ts • D1 with hDs
  -- `⟨p, D*⟩ - ⟨a, D*⟩ = -α p + t* d p`
  have hdiff : ∀ p, dot p Ds - dot a Ds = - α p + ts * d p := by
    intro p
    simp only [hDs, dot_add_right, dot_smul_right, hα, hd, dot_sub_left']
    ring
  have hle : ∀ p ∈ F, dot p Ds ≤ dot a Ds := by
    intro p hp
    by_cases hpa : p = a
    · rw [hpa]
    have hp' : p ∈ F' := mem_erase.2 ⟨hpa, hp⟩
    have := hdiff p
    by_cases hdp : 0 < d p
    · have hpP : p ∈ P := mem_filter.2 ⟨hp', hdp⟩
      have h1 : ts ≤ r p := inf'_le r hpP
      have : ts * d p ≤ α p := by
        rw [hr] at h1; simp only at h1; rwa [le_div_iff₀ hdp] at h1
      linarith
    · have hdne : d p ≠ 0 := hD1 _ (mem_union_left _ (mem_image_of_mem _ hp'))
      have hdn : d p < 0 := lt_of_le_of_ne (not_lt.1 hdp) hdne
      have := hαpos p hp hpa
      nlinarith
  have haA : a ∈ argmaxD F Ds := mem_argmaxD.2 ⟨ha, hle⟩
  have hbA : b ∈ argmaxD F Ds := by
    refine mem_argmaxD.2 ⟨(mem_erase.1 hbF').2, fun y hy => (hle y hy).trans (le_of_eq ?_)⟩
    have h1 := hdiff b
    have hdb := (mem_filter.1 hbP).2
    have : ts * d b = α b := by rw [hts, hbr, hr]; simp only; field_simp
    linarith
  refine ⟨Ds, a, haA, b, hbA, (mem_erase.1 hbF').1.symm, fun x hx => ?_⟩
  obtain ⟨hxF, hxm⟩ := mem_argmaxD.1 hx
  by_cases hxa : x = a
  · exact ⟨0, by simp [hxa]⟩
  have hx' : x ∈ F' := mem_erase.2 ⟨hxa, hxF⟩
  have hxeq : dot x Ds = dot a Ds := le_antisymm (hle x hxF) (hxm a ha)
  have h1 := hdiff x
  have hαx := hαpos x hxF hxa
  have hdx : 0 < d x := by
    by_contra hneg; push Not at hneg
    nlinarith
  -- `r x = t* = r b`, hence `x - a ∥ b - a`
  have hrx : ts * d x = α x := by linarith
  have hrb : ts * d b = α b := by
    have hdb := (mem_filter.1 hbP).2
    rw [hts, hbr, hr]; simp only; field_simp
  by_contra hnot
  have hmem : α b • (x - a) - α x • (b - a) ∈ S1 ∪ S2 := by
    apply mem_union_right
    refine mem_image.2 ⟨(b, x), mem_filter.2 ⟨mem_product.2 ⟨hbF', hx'⟩, ?_⟩, rfl⟩
    rintro ⟨t, ht⟩
    exact hnot ⟨t, by rw [← ht]; abel⟩
  apply hD1 _ hmem
  rw [dot_sub_left', dot_smul_left, dot_smul_left]
  change α b * d x - α x * d b = 0
  rw [← hrx, ← hrb]; ring

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.lex_argmax
#print axioms MinkowskiSummands.E.dir_deriv
#print axioms MinkowskiSummands.E.exists_generic
#print axioms MinkowskiSummands.E.exists_edge
