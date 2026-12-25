import HenonTree.Separation

/-!
# A tangency without crossing gives infinitely many branch points
-/

open Set Topology Filter

set_option linter.unusedSectionVars false

namespace HenonTree

/-- `F^n` as a homeomorphism. -/
def iter {E : Type*} [TopologicalSpace E] (F : E ≃ₜ E) : ℕ → (E ≃ₜ E)
  | 0 => Homeomorph.refl E
  | n + 1 => (iter F n).trans F

section iter
variable {E : Type*} [TopologicalSpace E] (F : E ≃ₜ E)

lemma iter_succ (n z) : iter F (n + 1) z = F (iter F n z) := rfl

lemma iter_succ' (n z) : iter F (n + 1) z = iter F n (F z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, ih, iter_succ]

lemma iter_mem {D : Set E} (hD : MapsTo F D D) (n) {z} (hz : z ∈ D) : iter F n z ∈ D := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [iter_succ]; exact hD ih

/-- The sets `F^n(D)` decrease. -/
lemma symm_mem_of_le {D : Set E} (hD : MapsTo F D D) {m n : ℕ} (h : m ≤ n) {z}
    (hz : (iter F n).symm z ∈ D) : (iter F m).symm z ∈ D := by
  induction n, h using Nat.le_induction with
  | base => exact hz
  | succ n _ ih =>
    apply ih
    have : (iter F n).symm z = F ((iter F (n + 1)).symm z) := by
      apply (iter F n).injective
      rw [Homeomorph.apply_symm_apply, ← iter_succ', Homeomorph.apply_symm_apply]
    rw [this]; exact hD hz
end iter

/-- The hypotheses of the tangency theorem.  `E` is the plane, `D` the trapping disc, `F` an
iterate of the map, `S` the family of separating arcs in `D`, `o` the saddle point and `γo` the
component of its stable manifold in `D`.  In the chart `e` the stable arc is `t = 0` and the
unstable curve is the graph of `ψ`, which touches it at `(0,0)` only. -/
structure TangencyData (E : Type*) [TopologicalSpace E] where
  F : E ≃ₜ E
  D : Set E
  D_compact : IsCompact D
  D_conn : IsConnected D
  /-- the complement of `D` is connected and is not contained in a compact set -/
  Dc_conn : IsPreconnected Dᶜ
  Dc_unbdd : ∀ K, IsCompact K → ¬ Dᶜ ⊆ K
  maps : MapsTo F D D
  /-- the attracting set has empty interior (it has area zero) -/
  interior_empty : ∀ U : Set E, IsOpen U → (∀ n, ∀ z ∈ U, (iter F n).symm z ∈ D) → U = ∅
  S : SepFamily D
  /-- components of preimages of separating arcs are separating arcs -/
  inv : ∀ γ ∈ S.Γ, ∀ z : D, (⟨F z, maps z.2⟩ : D) ∈ γ →
    connectedComponentIn {w : D | (⟨F w, maps w.2⟩ : D) ∈ γ} z ∈ S.Γ
  o : D
  o_int : D ∈ 𝓝 (o : E)
  γo : Set D
  o_mem : o ∈ γo
  γo_closed : IsClosed γo
  /-- elements of `Γ` are equal to `γo` or disjoint from it -/
  γo_disj : ∀ γ ∈ S.Γ, γ = γo ∨ Disjoint γ γo
  /-- condition (H) -/
  H : ∀ K : Set D, IsCompact K → IsConnected K → Disjoint K γo →
    ∃ δ ∈ S.Γ, ∃ i, γo ⊆ S.side δ i ∧ K ⊆ S.side δ (!i)
  e : OpenPartialHomeomorph (ℝ × ℝ) E
  r : ℝ
  q : ℝ
  r_pos : 0 < r
  q_pos : 0 < q
  box : Icc (-r) r ×ˢ Icc (-q) q ⊆ e.source
  ψ : ℝ → ℝ
  ψ_cont : ContinuousOn ψ (Icc (-r) r)
  ψ_zero : ψ 0 = 0
  ψ_pos : ∀ s ∈ Icc (-r) r, s ≠ 0 → 0 < ψ s
  ψ_le : ∀ s ∈ Icc (-r) r, ψ s ≤ q
  /-- the piece of unstable manifold is contracted to `o` by the inverse iterates -/
  unst : ∀ O ∈ 𝓝 (o : E), ∀ᶠ n in atTop, ∀ s ∈ Icc (-r) r, (iter F n).symm (e (s, ψ s)) ∈ O
  /-- and its preimages do not meet the stable arc of `o` -/
  unst' : ∀ᶠ n in atTop, ∀ s ∈ Icc (-r) r, ∀ w ∈ γo, iter F n w ≠ e (s, ψ s)
  /-- separating arcs close to the stable arc, above it -/
  up : ∀ ε > 0, ∃ γ ∈ S.Γ, ∃ h : ℝ → ℝ, ContinuousOn h (Icc (-r) r) ∧
    (∀ s ∈ Icc (-r) r, 0 < h s ∧ h s < ε) ∧
    (∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-q) q, e (s, t) ∈ ((↑) '' γ : Set E) ↔ t = h s) ∧
    ∃ c : Icc (0 : ℝ) 1 → E, IsEmbedding c ∧ range c = ((↑) '' γ : Set E)
  /-- and below it -/
  down : ∀ ε > 0, ∃ γ ∈ S.Γ, ∃ h : ℝ → ℝ,
    (∀ s ∈ Icc (-r) r, h s < 0 ∧ -ε < h s) ∧
    (∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-q) q, e (s, t) ∈ ((↑) '' γ : Set E) ↔ t = h s)

/-- first intersection of the two graphs on one side -/
lemma first_meet {r : ℝ} (hr : 0 < r) {ψ h : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 r))
    (hh : ContinuousOn h (Icc 0 r)) (h0 : ψ 0 < h 0) (h1 : h r < ψ r) :
    ∃ s, 0 < s ∧ s ≤ r ∧ ψ s = h s ∧ ∀ t, 0 ≤ t → t < s → ψ t < h t := by
  have hc : ContinuousOn (fun s => ψ s - h s) (Icc 0 r) := hψ.sub hh
  set Z := {s ∈ Icc 0 r | ψ s - h s = 0} with hZ
  have hcl : IsClosed Z := by
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    exact this
  have hne : Z.Nonempty := by
    have := intermediate_value_Icc hr.le hc
    obtain ⟨s, hs, e⟩ := this (show (0 : ℝ) ∈ Icc (ψ 0 - h 0) (ψ r - h r) from
      ⟨by linarith, by linarith⟩)
    exact ⟨s, hs, e⟩
  have hbd : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
  have hm : sInf Z ∈ Z := hcl.csInf_mem hne hbd
  refine ⟨sInf Z, ?_, hm.1.2, by linarith [hm.2], ?_⟩
  · rcases hm.1.1.eq_or_lt with h2 | h2
    · have := hm.2; rw [← h2] at this; linarith
    · exact h2
  · intro t ht0 ht
    by_contra hcon
    push Not at hcon
    have hsub : Icc 0 t ⊆ Icc 0 r := Icc_subset_Icc_right (ht.le.trans hm.1.2)
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht0 (hc.mono hsub)
      (show (0 : ℝ) ∈ Icc (ψ 0 - h 0) (ψ t - h t) from ⟨by linarith, by linarith⟩)
    have : sInf Z ≤ s := csInf_le hbd ⟨hsub hs, e⟩
    linarith [hs.2]

/-- **The filling argument.** If an open set `U` is contained in a compact set `R` and `R \ U ⊆ D`,
then `U ⊆ D`. This replaces the Jordan curve theorem. -/
lemma filling {E : Type*} [TopologicalSpace E] [T2Space E] {D U R : Set E}
    (hD : IsPreconnected Dᶜ) (hD' : ∀ K, IsCompact K → ¬ Dᶜ ⊆ K) (hU : IsOpen U)
    (hR : IsCompact R) (hUR : U ⊆ R) (h : R \ U ⊆ D) : U ⊆ D := by
  have h1 : Dᶜ ⊆ Rᶜ := by
    refine hD.subset_left_of_subset_union hR.isClosed.isOpen_compl hU
      (disjoint_left.2 fun x hx hx' => hx (hUR hx')) ?_ ?_
    · intro x hx
      by_cases hxR : x ∈ R
      · by_cases hxU : x ∈ U
        · exact Or.inr hxU
        · exact absurd (h ⟨hxR, hxU⟩) hx
      · exact Or.inl hxR
    · obtain ⟨x, hx, hx'⟩ := not_subset.1 (hD' R hR)
      exact ⟨x, hx, hx'⟩
  intro x hx
  by_contra hcon
  exact h1 hcon (hUR hx)

namespace TangencyData
variable {E : Type*} [TopologicalSpace E] [T2Space E] (A : TangencyData E)

/-- `F^{-n}` -/
def back (n : ℕ) (z : E) : E := (iter A.F n).symm z

lemma back_cont (n) : Continuous (A.back n) := (iter A.F n).symm.continuous

lemma iter_back (n z) : iter A.F n (A.back n z) = z := (iter A.F n).apply_symm_apply z

lemma zero_mem : (0 : ℝ) ∈ Icc (-A.r) A.r := ⟨by linarith [A.r_pos], A.r_pos.le⟩
lemma zero_mem' : (0 : ℝ) ∈ Icc (-A.q) A.q := ⟨by linarith [A.q_pos], A.q_pos.le⟩

lemma ψ_nonneg {s} (hs : s ∈ Icc (-A.r) A.r) : 0 ≤ A.ψ s := by
  by_cases h : s = 0
  · rw [h, A.ψ_zero]
  · exact (A.ψ_pos s hs h).le

lemma ψ_mem {s} (hs : s ∈ Icc (-A.r) A.r) : A.ψ s ∈ Icc (-A.q) A.q :=
  ⟨by linarith [A.q_pos, A.ψ_nonneg hs], A.ψ_le s hs⟩

lemma e_cont : ContinuousOn A.e (Icc (-A.r) A.r ×ˢ Icc (-A.q) A.q) := A.e.continuousOn.mono A.box

lemma e_inj {x y} (hx : x ∈ Icc (-A.r) A.r ×ˢ Icc (-A.q) A.q)
    (hy : y ∈ Icc (-A.r) A.r ×ˢ Icc (-A.q) A.q) (h : A.e x = A.e y) : x = y :=
  A.e.injOn (A.box hx) (A.box hy) h

/-- a graph in the box is a continuous curve -/
lemma graph_cont {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (-A.r) A.r))
    (hm : ∀ s ∈ Icc (-A.r) A.r, h s ∈ Icc (-A.q) A.q) :
    ContinuousOn (fun s => A.e (s, h s)) (Icc (-A.r) A.r) :=
  A.e_cont.comp (continuousOn_id.prodMk hh) fun s hs => ⟨hs, hm s hs⟩

/-- **Step 1.** An arc `J` above the unstable curve, with the same endpoints, leaves `F^n(D)`. -/
theorem step_one {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (-A.r) A.r))
    (hm : ∀ s ∈ Icc (-A.r) A.r, h s ∈ Icc (-A.q) A.q) {a b : ℝ} (ha : -A.r ≤ a) (ha0 : a < 0)
    (hb0 : 0 < b) (hb : b ≤ A.r) (ea : A.ψ a = h a) (eb : A.ψ b = h b)
    (hlt : ∀ s, a < s → s < b → A.ψ s < h s) :
    ∀ᶠ n in atTop, ∃ s, a < s ∧ s < b ∧ A.back n (A.e (s, h s)) ∉ A.D := by
  by_contra hcon
  rw [not_eventually] at hcon
  have hfreq := hcon.and_eventually (A.unst A.D A.o_int)
  have hsub : Icc a b ⊆ Icc (-A.r) A.r := Icc_subset_Icc ha hb
  set V : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo a b ∧ x.2 ∈ Ioo (A.ψ x.1) (h x.1)} with hV
  set W : Set (ℝ × ℝ) := {x | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (A.ψ x.1) (h x.1)} with hW
  have hWbox : W ⊆ Icc (-A.r) A.r ×ˢ Icc (-A.q) A.q := fun x hx =>
    ⟨hsub hx.1, (A.ψ_mem (hsub hx.1)).1.trans hx.2.1, hx.2.2.trans (hm _ (hsub hx.1)).2⟩
  have hVW : V ⊆ W := fun x hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hVo : IsOpen V := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => A.ψ x.1) (Ioo a b ×ˢ univ) :=
      A.ψ_cont.comp continuousOn_fst fun x hx => hsub (Ioo_subset_Icc_self hx.1)
    have h2 : ContinuousOn (fun x : ℝ × ℝ => h x.1) (Ioo a b ×ˢ univ) :=
      hh.comp continuousOn_fst fun x hx => hsub (Ioo_subset_Icc_self hx.1)
    have ho : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have o1 := (continuousOn_snd.sub h1).isOpen_inter_preimage ho (isOpen_Ioi (a := (0 : ℝ)))
    have o2 := (h2.sub continuousOn_snd).isOpen_inter_preimage ho (isOpen_Ioi (a := (0 : ℝ)))
    convert o1.inter o2 using 1
    ext x
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨⟨h3, trivial⟩, sub_pos.2 h4⟩, ⟨h3, trivial⟩, sub_pos.2 h5⟩
    · rintro ⟨⟨⟨h3, -⟩, h4⟩, -, h5⟩
      exact ⟨h3, sub_pos.1 h4, sub_pos.1 h5⟩
  have hWc : IsCompact W := by
    have hK : IsCompact (Icc a b ×ˢ Icc (-A.q) A.q) := isCompact_Icc.prod isCompact_Icc
    have h1 : ContinuousOn (fun x : ℝ × ℝ => A.ψ x.1) (Icc a b ×ˢ Icc (-A.q) A.q) :=
      A.ψ_cont.comp continuousOn_fst fun x hx => hsub hx.1
    have h2 : ContinuousOn (fun x : ℝ × ℝ => h x.1) (Icc a b ×ˢ Icc (-A.q) A.q) :=
      hh.comp continuousOn_fst fun x hx => hsub hx.1
    have c1 := (continuousOn_snd.sub h1).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (h2.sub continuousOn_snd).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_Ici (a := (0 : ℝ)))
    refine IsCompact.of_isClosed_subset (t := W) hK ?_ fun x hx => ⟨hx.1, (hWbox hx).2⟩
    convert c1.inter c2 using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨⟨hx.1, (hWbox hx).2⟩, sub_nonneg.2 hx.2.1⟩, ⟨hx.1, (hWbox hx).2⟩,
        sub_nonneg.2 hx.2.2⟩
    · rintro ⟨⟨hx, h3⟩, -, h4⟩
      exact ⟨hx.1, sub_nonneg.1 h3, sub_nonneg.1 h4⟩
  have hUo : IsOpen (A.e '' V) :=
    A.e.isOpen_image_of_subset_source hVo ((hVW.trans hWbox).trans A.box)
  have hempty : A.e '' V = ∅ := by
    refine A.interior_empty _ hUo fun n z hz => ?_
    obtain ⟨N, hnN, hJ, hψ⟩ := frequently_atTop.1 hfreq n
    push Not at hJ
    refine symm_mem_of_le A.F A.maps hnN ?_
    have hfill : A.back N '' (A.e '' V) ⊆ A.D := by
      refine filling A.Dc_conn A.Dc_unbdd ((iter A.F N).symm.isOpenMap _ hUo)
        (R := A.back N '' (A.e '' W))
        ((hWc.image_of_continuousOn (A.e_cont.mono hWbox)).image (A.back_cont N))
        (image_mono (image_mono hVW)) ?_
      rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hnot⟩
      have hxV : x ∉ V := fun hxV => hnot ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
      obtain ⟨s, t⟩ := x
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      simp only at h1 h2 h3 h4
      have onψ : t = A.ψ s → A.back N (A.e (s, t)) ∈ A.D := by
        rintro rfl; exact hψ s (hsub ⟨h1, h2⟩)
      rcases h1.eq_or_lt with h5 | h5
      · subst h5; exact onψ (le_antisymm (ea ▸ h4) h3)
      rcases h2.eq_or_lt with h6 | h6
      · subst h6; exact onψ (le_antisymm (eb ▸ h4) h3)
      rcases h3.eq_or_lt with h7 | h7
      · exact onψ h7.symm
      rcases h4.eq_or_lt with h8 | h8
      · rw [h8]; exact hJ s h5 h6
      · exact absurd ⟨⟨h5, h6⟩, h7, h8⟩ hxV
    exact hfill ⟨z, hz, rfl⟩
  have h0 := hlt 0 ha0 hb0
  have : ((0 : ℝ), (A.ψ 0 + h 0) / 2) ∈ V := ⟨⟨ha0, hb0⟩, by constructor <;> simp only <;> linarith⟩
  have : A.e (0, (A.ψ 0 + h 0) / 2) ∈ A.e '' V := ⟨_, this, rfl⟩
  rw [hempty] at this
  exact this

end TangencyData
end HenonTree
