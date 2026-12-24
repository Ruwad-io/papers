import HenonTree.Tangency

/-!
# The main theorem
-/

open Set Topology Filter

set_option linter.unusedSectionVars false

namespace HenonTree
namespace TangencyData
variable {E : Type*} [TopologicalSpace E] [T2Space E] (A : TangencyData E)

/-- the restriction of `F` to the disc -/
def f (z : A.D) : A.D := ⟨A.F z, A.maps z.2⟩

/-- the restriction of `F^n` to the disc -/
def fn (n : ℕ) (z : A.D) : A.D := ⟨iter A.F n z, iter_mem A.F A.maps n z.2⟩

lemma f_cont : Continuous A.f :=
  (A.F.continuous.comp continuous_subtypeVal).subtype_mk _

lemma fn_cont (n) : Continuous (A.fn n) :=
  ((iter A.F n).continuous.comp continuous_subtypeVal).subtype_mk _

lemma fn_succ' (n z) : A.fn (n + 1) z = A.fn n (A.f z) := Subtype.ext (iter_succ' A.F n z)

/-- the component of `F^{-n}(γ) ∩ D` that contains `z` -/
noncomputable def comp (γ : Set A.D) (n : ℕ) (z : A.D) : Set A.D := connectedComponentIn (A.fn n ⁻¹' γ) z

lemma comp_subset (γ n z) : A.comp γ n z ⊆ A.fn n ⁻¹' γ := connectedComponentIn_subset _ _

/-- components of `F^{-n}(γ) ∩ D` are separating arcs -/
lemma comp_mem {γ} (hγ : γ ∈ A.S.Γ) (n z) (hz : A.fn n z ∈ γ) : A.comp γ n z ∈ A.S.Γ := by
  induction n generalizing z with
  | zero =>
    have h0 : A.fn 0 ⁻¹' γ = γ := rfl
    have hz : z ∈ γ := hz
    have : A.comp γ 0 z = γ := by
      refine (connectedComponentIn_subset _ _).antisymm ?_
      exact (A.S.conn γ hγ).isPreconnected.subset_connectedComponentIn hz h0.ge
    rw [this]; exact hγ
  | succ n ih =>
    rw [fn_succ'] at hz
    have h1 := ih (A.f z) hz
    have hmem : A.f z ∈ A.comp γ n (A.f z) := mem_connectedComponentIn hz
    have h2 := A.inv _ h1 z hmem
    have : A.comp γ (n + 1) z =
        connectedComponentIn {w : A.D | (⟨A.F w, A.maps w.2⟩ : A.D) ∈ A.comp γ n (A.f z)} z := by
      apply Subset.antisymm
      · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (by rw [mem_preimage, fn_succ']; exact hz)) ?_
        intro w hw
        have hp : IsPreconnected (A.f '' A.comp γ (n + 1) z) :=
          isPreconnected_connectedComponentIn.image _ A.f_cont.continuousOn
        refine hp.subset_connectedComponentIn (x := A.f z)
          ⟨z, mem_connectedComponentIn (by rw [mem_preimage, fn_succ']; exact hz), rfl⟩ ?_
          ⟨w, hw, rfl⟩
        rintro _ ⟨v, hv, rfl⟩
        have := A.comp_subset _ _ _ hv
        rwa [mem_preimage, fn_succ'] at this
      · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hmem) ?_
        intro w hw
        have h2 := connectedComponentIn_subset _ _ hw
        have h3 : A.f w ∈ A.comp γ n (A.f z) := h2
        have := A.comp_subset _ _ _ h3
        rw [mem_preimage, fn_succ']; exact this
    rw [this]; exact h2

/-- In an arc, a connected set that contains the endpoints of a sub-arc contains the sub-arc. -/
lemma arc_between {c : Icc (0 : ℝ) 1 → E} (hc : IsEmbedding c) {j : ℝ → E} {a b : ℝ} (hab : a < b)
    (hj : ContinuousOn j (Icc a b)) (hinj : InjOn j (Icc a b)) (hr : ∀ s ∈ Icc a b, j s ∈ range c)
    {K : Set E} (hK : IsPreconnected K) (hKc : K ⊆ range c) (ha : j a ∈ K) (hb : j b ∈ K) :
    ∀ s ∈ Icc a b, j s ∈ K := by
  classical
  -- lift the curve to the interval
  let e := hc.toHomeomorph
  let g : ℝ → ℝ := fun s => if h : j s ∈ range c then (e.symm ⟨j s, h⟩ : ℝ) else 0
  have hgr : ∀ s ∈ Icc a b, ∃ x : Icc (0 : ℝ) 1, c x = j s ∧ g s = x := by
    intro s hs
    refine ⟨e.symm ⟨j s, hr s hs⟩, ?_, ?_⟩
    · have : e (e.symm ⟨j s, hr s hs⟩) = ⟨j s, hr s hs⟩ := e.apply_symm_apply _
      exact congrArg Subtype.val this
    · simp only [g, dite_eq_left (hr s hs)]
  have hgc : ContinuousOn g (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict] at hj ⊢
    have h1 : Continuous fun s : Icc a b => (⟨j s, hr s s.2⟩ : range c) := hj.subtype_mk _
    have h2 := continuous_subtypeVal.comp (e.symm.continuous.comp h1)
    convert h2 using 1
    ext s
    simp only [domRestrict_apply, g, dite_eq_left (hr s s.2), Function.comp_apply]
  have hgi : InjOn g (Icc a b) := by
    intro s hs t ht hst
    obtain ⟨x, hx, hx'⟩ := hgr s hs
    obtain ⟨y, hy, hy'⟩ := hgr t ht
    apply hinj hs ht
    rw [← hx, ← hy]
    congr 1
    exact Subtype.ext (by rw [← hx', ← hy', hst])
  -- the preimage of `K` is an interval
  have hK' : IsPreconnected (c ⁻¹' K) := by
    rw [← hc.isInducing.isPreconnected_image, image_preimage_eq_of_subset hKc]; exact hK
  have hK'' := hK'.ordConnected
  intro s hs
  obtain ⟨x, hx, hx'⟩ := hgr s hs
  obtain ⟨p, hp, hp'⟩ := hgr a (left_mem_Icc.2 hab.le)
  obtain ⟨q, hq, hq'⟩ := hgr b (right_mem_Icc.2 hab.le)
  have hpK : p ∈ c ⁻¹' K := by rw [mem_preimage, hp]; exact ha
  have hqK : q ∈ c ⁻¹' K := by rw [mem_preimage, hq]; exact hb
  have hxK : x ∈ c ⁻¹' K := by
    rcases hgc.strictMonoOn_of_injOn_Icc' hab.le hgi with hm | hm
    · refine hK''.out hpK hqK ⟨?_, ?_⟩
      · have := hm.monotoneOn (left_mem_Icc.2 hab.le) hs hs.1
        rw [hx', hp'] at this; exact this
      · have := hm.monotoneOn hs (right_mem_Icc.2 hab.le) hs.2
        rw [hx', hq'] at this; exact this
    · refine hK''.out hqK hpK ⟨?_, ?_⟩
      · have := hm.antitoneOn hs (right_mem_Icc.2 hab.le) hs.2
        rw [hx', hq'] at this; exact this
      · have := hm.antitoneOn (left_mem_Icc.2 hab.le) hs hs.1
        rw [hx', hp'] at this; exact this
  rw [← hx]; exact hxK

/-- a connected set that meets `B` and `C` and avoids `γ` shows that `γ` does not separate them -/
lemma not_separates {Y : Type*} [TopologicalSpace Y] {S : SepFamily Y} {γ B C K : Set Y}
    (hγ : γ ∈ S.Γ) (hK : IsPreconnected K) (hd : Disjoint K γ) (hB : (K ∩ B).Nonempty)
    (hC : (K ∩ C).Nonempty) : ¬ S.SeparatesSets γ B C ∧ ¬ S.SeparatesSets γ C B := by
  have key : ∀ B C : Set Y, (K ∩ B).Nonempty → (K ∩ C).Nonempty → ¬ S.SeparatesSets γ B C := by
    rintro B C ⟨x, hx, hxB⟩ ⟨y, hy, hyC⟩ ⟨i, h1, h2⟩
    have := SepFamily.subset_side hγ hK hd ⟨x, hx, h1 hxB⟩
    exact (SepFamily.side_disj' hγ i).le_bot ⟨this hy, h2 hyC⟩
  exact ⟨key B C hB hC, key C B hC hB⟩

/-- A triple is good if it is separated from the stable arc of `o`. -/
def Good (T : A.S.Triple) : Prop :=
  ∃ δ ∈ A.S.Γ, ∃ i, A.γo ⊆ A.S.side δ i ∧ ∀ a, T.t a ⊆ A.S.side δ (!i)

/-- **Step 2.** There are good triples that meet any neighbourhood of `o`. -/
theorem exists_good {W : Set A.D} (hW : W ∈ 𝓝 A.o) :
    ∃ T : A.S.Triple, A.Good T ∧ ∀ a, (T.t a ∩ W).Nonempty := by
  classical
  have hr := A.r_pos
  have hq := A.q_pos
  have hrr : A.r ∈ Icc (-A.r) A.r := ⟨by linarith, le_rfl⟩
  have hrl : -A.r ∈ Icc (-A.r) A.r := ⟨le_rfl, by linarith⟩
  -- the arc above
  obtain ⟨γ, hγ, h, hh, hhε, hchart, c, hc, hcr⟩ := A.up (min A.q (min (A.ψ A.r) (A.ψ (-A.r))))
    (lt_min hq (lt_min (A.ψ_pos _ hrr hr.ne') (A.ψ_pos _ hrl (by linarith))))
  have hhq : ∀ s ∈ Icc (-A.r) A.r, h s ∈ Icc (-A.q) A.q := fun s hs =>
    ⟨by linarith [(hhε s hs).1], ((hhε s hs).2.trans_le (min_le_left _ _)).le⟩
  -- first intersections
  obtain ⟨b, hb0, hbr, hbe, hblt⟩ := first_meet hr
    (A.ψ_cont.mono (Icc_subset_Icc_left (by linarith)))
    (hh.mono (Icc_subset_Icc_left (by linarith)))
    (by rw [A.ψ_zero]; exact (hhε 0 A.zero_mem).1)
    ((hhε _ hrr).2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hneg : MapsTo (fun s : ℝ => -s) (Icc 0 A.r) (Icc (-A.r) A.r) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨a', ha0, har, hae, halt⟩ := first_meet (ψ := fun s => A.ψ (-s)) (h := fun s => h (-s)) hr
    (A.ψ_cont.comp continuous_neg.continuousOn hneg) (hh.comp continuous_neg.continuousOn hneg)
    (by simp only [neg_zero]; rw [A.ψ_zero]; exact (hhε 0 A.zero_mem).1)
    ((hhε _ hrl).2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨a, rfl⟩ : ∃ a, a' = -a := ⟨-a', by ring⟩
  simp only [neg_neg] at hae
  have ha0 : a < 0 := by linarith
  have har : -A.r ≤ a := by linarith
  have hlt : ∀ s, a < s → s < b → A.ψ s < h s := by
    intro s h1 h2
    rcases le_total 0 s with h3 | h3
    · exact hblt s h3 h2
    · have := halt (-s) (by linarith) (by linarith)
      simpa using this
  have hsub : Icc a b ⊆ Icc (-A.r) A.r := Icc_subset_Icc har hbr
  have hab : a < b := ha0.trans hb0
  have haI : a ∈ Icc (-A.r) A.r := hsub (left_mem_Icc.2 hab.le)
  have hbI : b ∈ Icc (-A.r) A.r := hsub (right_mem_Icc.2 hab.le)
  -- choice of `n`
  obtain ⟨W', hW', hWW⟩ := (mem_nhds_subtype _ _ _).1 hW
  obtain ⟨n, hJ, hl, hlo⟩ := ((A.step_one hh hhq har ha0 hb0 hbr hae hbe hlt).and
    ((A.unst _ (inter_mem (interior_mem_nhds.2 A.o_int) (interior_mem_nhds.2 hW'))).and
      A.unst')).exists
  -- the vertical segment
  set O : Set E := (interior A.D ∩ interior W') ∩ {z | iter A.F n z ∉ iter A.F n '' ((↑) '' A.γo)}
    with hO
  have hOo : IsOpen O := by
    refine (isOpen_interior.inter isOpen_interior).inter ?_
    have hcl : IsClosed (iter A.F n '' ((↑) '' A.γo : Set E)) := by
      have := A.D_compact
      have hcp : CompactSpace A.D := isCompact_iff_compactSpace.1 this
      exact ((A.γo_closed.isCompact.image continuous_subtypeVal).image
        (iter A.F n).continuous).isClosed
    exact hcl.isOpen_compl.preimage (iter A.F n).continuous
  have hlO : ∀ s ∈ Icc (-A.r) A.r, A.back n (A.e (s, A.ψ s)) ∈ O := by
    refine fun s hs => ⟨hl s hs, ?_⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, h3⟩
    exact hlo s hs w hw (h3.trans (A.iter_back _ _))
  have hOD : O ⊆ A.D := fun z hz => interior_subset hz.1.1
  have hOW : ∀ z (hz : z ∈ O), (⟨z, hOD hz⟩ : A.D) ∈ W := fun z hz =>
    hWW (interior_subset hz.1.2 : z ∈ W')
  have hOγ : ∀ z (hz : z ∈ O), (⟨z, hOD hz⟩ : A.D) ∉ A.γo := fun z hz h3 =>
    hz.2 ⟨z, ⟨⟨z, hOD hz⟩, h3, rfl⟩, rfl⟩
  obtain ⟨ε, hε0, hεq, hε⟩ : ∃ ε > 0, ε ≤ A.q ∧ ∀ t ∈ Icc (-ε) 0, A.back n (A.e (0, t)) ∈ O := by
    have hcont : ContinuousAt (fun t : ℝ => A.back n (A.e (0, t))) 0 := by
      refine (A.back_cont n).continuousAt.comp ?_
      have h1 : ContinuousAt A.e (0, 0) := A.e.continuousAt (A.box ⟨A.zero_mem, A.zero_mem'⟩)
      exact ContinuousAt.comp (f := fun t : ℝ => ((0 : ℝ), t)) h1
        (continuous_const.prodMk continuous_id).continuousAt
    have h0 : A.back n (A.e (0, 0)) ∈ O := by
      have := hlO 0 A.zero_mem; rwa [A.ψ_zero] at this
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (hOo.mem_nhds h0))
    refine ⟨min (ε / 2) A.q, lt_min (by linarith) hq, min_le_right _ _, fun t ht => h3 ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
    linarith [ht.1, min_le_left (ε / 2) A.q]
  -- the arc below
  obtain ⟨β, hβ, k, hk, hkchart⟩ := A.down ε hε0
  have hkq : ∀ s ∈ Icc (-A.r) A.r, k s ∈ Icc (-A.q) A.q := fun s hs =>
    ⟨by linarith [(hk s hs).2], by linarith [(hk s hs).1]⟩
  -- curves in the disc
  let u : ℝ → A.D := fun s => if hs : A.back n (A.e (s, A.ψ s)) ∈ A.D then ⟨_, hs⟩ else A.o
  have hu : ∀ s ∈ Icc (-A.r) A.r, (u s : E) = A.back n (A.e (s, A.ψ s)) := fun s hs => by
    simp only [u, dite_eq_left (hOD (hlO s hs))]
  let v : ℝ → A.D := fun t => if ht : A.back n (A.e (0, t)) ∈ A.D then ⟨_, ht⟩ else A.o
  have hv : ∀ t ∈ Icc (-ε) 0, (v t : E) = A.back n (A.e (0, t)) := fun t ht => by
    simp only [v, dite_eq_left (hOD (hε t ht))]
  have hucont : ContinuousOn u (Icc (-A.r) A.r) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ hu
    exact (A.back_cont n).comp_continuousOn (A.graph_cont A.ψ_cont fun s hs => A.ψ_mem hs)
  have hvcont : ContinuousOn v (Icc (-ε) 0) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ hv
    refine (A.back_cont n).comp_continuousOn (A.e_cont.comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨A.zero_mem, ?_⟩)
    exact ⟨by linarith [ht.1], ht.2.trans hq.le⟩
  have huO : ∀ s ∈ Icc (-A.r) A.r, (u s : E) ∈ O := fun s hs => hu s hs ▸ hlO s hs
  have hvO : ∀ t ∈ Icc (-ε) 0, (v t : E) ∈ O := fun t ht => hv t ht ▸ hε t ht
  have huv : u 0 = v 0 := by
    apply Subtype.ext
    rw [hu 0 A.zero_mem, hv 0 ⟨by linarith, le_rfl⟩, A.ψ_zero]
  -- membership tests
  have huγ : ∀ s ∈ Icc (-A.r) A.r, A.fn n (u s) ∈ γ ↔ A.ψ s = h s := by
    intro s hs
    rw [← hchart s hs _ (A.ψ_mem hs), ← Subtype.val_injective.mem_set_image]
    have : ((A.fn n (u s) : A.D) : E) = A.e (s, A.ψ s) := by
      change iter A.F n (u s) = _; rw [hu s hs, A.iter_back]
    rw [this]
  have huβ : ∀ s ∈ Icc (-A.r) A.r, A.fn n (u s) ∉ β := by
    intro s hs
    rw [← Subtype.val_injective.mem_set_image]
    have : ((A.fn n (u s) : A.D) : E) = A.e (s, A.ψ s) := by
      change iter A.F n (u s) = _; rw [hu s hs, A.iter_back]
    rw [this, hkchart s hs _ (A.ψ_mem hs)]
    linarith [A.ψ_nonneg hs, (hk s hs).1]
  have hvval : ∀ t ∈ Icc (-ε) 0, ((A.fn n (v t) : A.D) : E) = A.e (0, t) := by
    intro t ht
    change iter A.F n (v t) = _; rw [hv t ht, A.iter_back]
  have hvbox : ∀ t ∈ Icc (-ε) 0, t ∈ Icc (-A.q) A.q := fun t ht =>
    ⟨by linarith [ht.1], ht.2.trans hq.le⟩
  have hvγ : ∀ t ∈ Icc (-ε) 0, A.fn n (v t) ∉ γ := by
    intro t ht
    rw [← Subtype.val_injective.mem_set_image, hvval t ht,
      hchart 0 A.zero_mem _ (hvbox t ht)]
    linarith [ht.2, (hhε 0 A.zero_mem).1]
  have hk0 : k 0 ∈ Icc (-ε) 0 := ⟨(hk 0 A.zero_mem).2.le, (hk 0 A.zero_mem).1.le⟩
  have hvβ : A.fn n (v (k 0)) ∈ β := by
    rw [← Subtype.val_injective.mem_set_image, hvval _ hk0,
      hkchart 0 A.zero_mem _ (hvbox _ hk0)]
  -- the three arcs
  set L := A.comp γ n (u a) with hL
  set R := A.comp γ n (u b) with hR
  set T := A.comp β n (v (k 0)) with hT
  have huaγ : A.fn n (u a) ∈ γ := (huγ a haI).2 hae
  have hubγ : A.fn n (u b) ∈ γ := (huγ b hbI).2 hbe
  have mL : L ∈ A.S.Γ := A.comp_mem hγ n _ huaγ
  have mR : R ∈ A.S.Γ := A.comp_mem hγ n _ hubγ
  have mT : T ∈ A.S.Γ := A.comp_mem hβ n _ hvβ
  have aL : u a ∈ L := mem_connectedComponentIn huaγ
  have bR : u b ∈ R := mem_connectedComponentIn hubγ
  have kT : v (k 0) ∈ T := mem_connectedComponentIn hvβ
  have dγβ : Disjoint γ β := by
    refine A.S.disj γ hγ β hβ ?_
    rintro rfl
    exact hvγ _ hk0 hvβ
  have dLT : Disjoint L T := disjoint_left.2 fun x hx hx' =>
    dγβ.le_bot ⟨A.comp_subset _ _ _ hx, A.comp_subset _ _ _ hx'⟩
  have dRT : Disjoint R T := disjoint_left.2 fun x hx hx' =>
    dγβ.le_bot ⟨A.comp_subset _ _ _ hx, A.comp_subset _ _ _ hx'⟩
  have hLR : L ≠ R := by
    intro hLR
    obtain ⟨s, hs1, hs2, hs⟩ := hJ
    apply hs
    set K : Set E := (fun z : A.D => iter A.F n z) '' L with hK
    have hKp : IsPreconnected K := isPreconnected_connectedComponentIn.image _
      ((iter A.F n).continuous.comp continuous_subtypeVal).continuousOn
    have hKγ : K ⊆ range c := by
      rw [hcr]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨A.fn n z, A.comp_subset _ _ _ hz, rfl⟩
    have := arc_between hc (j := fun s => A.e (s, h s)) hab ((A.graph_cont hh hhq).mono hsub)
      (fun x hx y hy hxy => congrArg Prod.fst
        (A.e_inj ⟨hsub hx, hhq x (hsub hx)⟩ ⟨hsub hy, hhq y (hsub hy)⟩ hxy))
      (fun x hx => by rw [hcr]; exact (hchart x (hsub hx) _ (hhq x (hsub hx))).2 rfl) hKp hKγ
      ⟨u a, aL, by change iter A.F n (u a) = _; rw [hu a haI, A.iter_back, hae]⟩
      ⟨u b, hLR ▸ bR, by change iter A.F n (u b) = _; rw [hu b hbI, A.iter_back, hbe]⟩
      s ⟨hs1.le, hs2.le⟩
    obtain ⟨z, -, hz⟩ := this
    have hz' : iter A.F n z = A.e (s, h s) := hz
    rw [← hz']
    change (iter A.F n).symm (iter A.F n z) ∈ A.D
    rw [Homeomorph.symm_apply_apply]; exact z.2
  have dLR : Disjoint L R := A.S.disj L mL R mR hLR
  -- connected sets
  have pu : ∀ x y, Icc x y ⊆ Icc (-A.r) A.r → IsPreconnected (u '' Icc x y) := fun x y hxy =>
    isPreconnected_Icc.image _ (hucont.mono hxy)
  have pv : IsPreconnected (v '' Icc (k 0) 0) :=
    isPreconnected_Icc.image _ (hvcont.mono (Icc_subset_Icc_left hk0.1))
  have hkv : Icc (k 0) 0 ⊆ Icc (-ε) 0 := Icc_subset_Icc_left hk0.1
  have s0b : Icc 0 b ⊆ Icc (-A.r) A.r := (Icc_subset_Icc_left ha0.le).trans hsub
  have sa0 : Icc a 0 ⊆ Icc (-A.r) A.r := (Icc_subset_Icc_right hb0.le).trans hsub
  have v0 : v 0 ∈ v '' Icc (k 0) 0 := ⟨0, ⟨hk0.2, le_rfl⟩, rfl⟩
  have vk : v (k 0) ∈ v '' Icc (k 0) 0 := ⟨k 0, ⟨le_rfl, hk0.2⟩, rfl⟩
  have pB : IsPreconnected (v '' Icc (k 0) 0 ∪ u '' Icc 0 b) :=
    pv.union (v 0) v0 ⟨0, ⟨le_rfl, hb0.le⟩, huv⟩ (pu 0 b s0b)
  have pA : IsPreconnected (v '' Icc (k 0) 0 ∪ u '' Icc a 0) :=
    pv.union (v 0) v0 ⟨0, ⟨ha0.le, le_rfl⟩, huv⟩ (pu a 0 sa0)
  -- `T` does not separate `L` and `R`
  have n1 := not_separates (B := L) (C := R) mT (pu a b hsub)
    (disjoint_left.2 (by
      rintro _ ⟨s, hs, rfl⟩ hx; exact huβ s (hsub hs) (A.comp_subset _ _ _ hx)))
    ⟨u a, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, aL⟩ ⟨u b, ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, bR⟩
  -- `L` does not separate `R` and `T`
  have n2 := not_separates (B := R) (C := T) mL pB
    (disjoint_left.2 (by
      rintro _ (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩) hx
      · exact hvγ t (hkv ht) (A.comp_subset _ _ _ hx)
      · have h3 := (huγ s (s0b hs)).1 (A.comp_subset _ _ _ hx)
        rcases hs.2.eq_or_lt with h4 | h4
        · rw [h4] at hx; exact dLR.le_bot ⟨hx, bR⟩
        · linarith [hlt s (ha0.trans_le hs.1) h4]))
    ⟨u b, Or.inr ⟨b, ⟨hb0.le, le_rfl⟩, rfl⟩, bR⟩ ⟨v (k 0), Or.inl vk, kT⟩
  -- `R` does not separate `L` and `T`
  have n3 := not_separates (B := L) (C := T) mR pA
    (disjoint_left.2 (by
      rintro _ (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩) hx
      · exact hvγ t (hkv ht) (A.comp_subset _ _ _ hx)
      · have h3 := (huγ s (sa0 hs)).1 (A.comp_subset _ _ _ hx)
        rcases hs.1.eq_or_lt with h4 | h4
        · rw [← h4] at hx; exact dLR.le_bot ⟨aL, hx⟩
        · linarith [hlt s h4 (hs.2.trans_lt hb0)]))
    ⟨u a, Or.inr ⟨a, ⟨le_rfl, ha0.le⟩, rfl⟩, aL⟩ ⟨v (k 0), Or.inl vk, kT⟩
  have hLT : L ≠ T := fun e3 => dLT.le_bot ⟨aL, e3 ▸ aL⟩
  have hRT : R ≠ T := fun e3 => dRT.le_bot ⟨bR, e3 ▸ bR⟩
  let Tr : A.S.Triple :=
    { t := ![L, R, T]
      mem := by intro x; fin_cases x <;> assumption
      inj := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> first
          | rfl
          | exact absurd hxy hLR | exact absurd hxy hLR.symm
          | exact absurd hxy hLT | exact absurd hxy hLT.symm
          | exact absurd hxy hRT | exact absurd hxy hRT.symm
      nosep := by
        intro x y z hxy hxz hyz
        fin_cases x <;> fin_cases y <;> fin_cases z <;> first
          | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz
          | exact n1.1 | exact n1.2 | exact n2.1 | exact n2.2 | exact n3.1 | exact n3.2 }
  refine ⟨Tr, ?_, ?_⟩
  · -- the triple is separated from `γo`
    have hcp : CompactSpace A.D := isCompact_iff_compactSpace.1 A.D_compact
    have out : ∀ Z ∈ A.S.Γ, ∀ x ∈ Z, x ∉ A.γo → Disjoint Z A.γo := by
      intro Z hZ x hx hxo
      rcases A.γo_disj Z hZ with e3 | e3
      · exact absurd (e3 ▸ hx) hxo
      · exact e3
    have uo : ∀ s ∈ Icc (-A.r) A.r, u s ∉ A.γo := fun s hs => hOγ _ (huO s hs)
    have vo : ∀ t ∈ Icc (-ε) 0, v t ∉ A.γo := fun t ht => hOγ _ (hvO t ht)
    set K := ((u '' Icc a b ∪ L) ∪ R) ∪ (v '' Icc (k 0) 0 ∪ T) with hKdef
    have ua : u a ∈ u '' Icc a b := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    have ub : u b ∈ u '' Icc a b := ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
    have cL := (A.S.conn L mL).isPreconnected
    have cR := (A.S.conn R mR).isPreconnected
    have cT := (A.S.conn T mT).isPreconnected
    have k1 : IsPreconnected (u '' Icc a b ∪ L) := (pu a b hsub).union (u a) ua aL cL
    have k2 : IsPreconnected ((u '' Icc a b ∪ L) ∪ R) := k1.union (u b) (Or.inl ub) bR cR
    have k3 : IsPreconnected (v '' Icc (k 0) 0 ∪ T) := pv.union (v (k 0)) vk kT cT
    have k4 : IsPreconnected K := k2.union (v 0)
      (Or.inl (Or.inl ⟨0, ⟨ha0.le, hb0.le⟩, huv⟩)) (Or.inl v0) k3
    have kc : IsCompact K :=
      (((isCompact_Icc.image_of_continuousOn (hucont.mono hsub)).union
        (A.S.closed L mL).isCompact).union (A.S.closed R mR).isCompact).union
        ((isCompact_Icc.image_of_continuousOn (hvcont.mono hkv)).union
          (A.S.closed T mT).isCompact)
    have kd : Disjoint K A.γo := by
      rw [disjoint_left]
      rintro x (((⟨s, hs, rfl⟩ | hx) | hx) | (⟨t, ht, rfl⟩ | hx)) hxo
      · exact uo s (hsub hs) hxo
      · exact (out L mL _ aL (uo a haI)).le_bot ⟨hx, hxo⟩
      · exact (out R mR _ bR (uo b hbI)).le_bot ⟨hx, hxo⟩
      · exact vo t (hkv ht) hxo
      · exact (out T mT _ kT (vo _ hk0)).le_bot ⟨hx, hxo⟩
    obtain ⟨δ, hδ, i, h1, h2⟩ := A.H K kc ⟨⟨u a, Or.inl (Or.inl (Or.inl ua))⟩, k4⟩ kd
    refine ⟨δ, hδ, i, h1, ?_⟩
    intro x
    fin_cases x
    · exact fun z hz => h2 (Or.inl (Or.inl (Or.inr hz)))
    · exact fun z hz => h2 (Or.inl (Or.inr hz))
    · exact fun z hz => h2 (Or.inr (Or.inr hz))
  · intro x
    fin_cases x
    · exact ⟨u a, aL, hOW _ (huO a haI)⟩
    · exact ⟨u b, bR, hOW _ (huO b hbI)⟩
    · exact ⟨v (k 0), kT, hOW _ (hvO _ hk0)⟩

/-- **Theorem 6.2.** A tangency without crossing gives infinitely many branch points. -/
theorem infinite_branchPoints : {b : A.S.Tree | SepFamily.IsBranchPoint b}.Infinite := by
  have hcp : CompactSpace A.D := isCompact_iff_compactSpace.1 A.D_compact
  have hpc : PreconnectedSpace A.D := isPreconnected_iff_preconnectedSpace.1 A.D_conn.isPreconnected
  set B : Set A.S.Tree := {b | SepFamily.IsBranchPoint b ∧
    ∃ T : A.S.Triple, A.Good T ∧ ∃ z ∈ SepFamily.core T, A.S.proj z = b} with hB
  suffices hinf : B.Infinite from hinf.mono (fun b (hb : b ∈ B) => hb.1)
  intro hfin
  -- a neighbourhood of `o` that avoids all triples already used
  have h1 : ∀ b ∈ B, ∃ U ∈ 𝓝 A.o, ∀ T : A.S.Triple, (∀ a, (T.t a ∩ U).Nonempty) →
      ∀ z ∈ SepFamily.core T, A.S.proj z ≠ b := by
    rintro b ⟨-, T, ⟨δ, hδ, i, ho, hT⟩, z, hz, rfl⟩
    refine ⟨A.S.side δ i, (A.S.side_open δ hδ i).mem_nhds (ho A.o_mem), ?_⟩
    intro T' hT' z' hz'
    have hside : ∀ a, T'.t a ⊆ A.S.side δ i := by
      intro a
      rcases SepFamily.elem_subset_or_disjoint hδ (T'.mem a) i with h3 | h3
      · exact h3
      · obtain ⟨x, hx, hx'⟩ := hT' a
        exact absurd ⟨hx, hx'⟩ fun h4 => h3.le_bot h4
    exact SepFamily.core_ne hδ hside hT hz' hz
  choose! U hU hU' using h1
  have hW : (⋂ b ∈ B, U b) ∈ 𝓝 A.o := (biInter_mem hfin).2 hU
  obtain ⟨T, hT, hTW⟩ := A.exists_good hW
  obtain ⟨z, hz, hbr⟩ := SepFamily.exists_branchPoint T
  have hzB : A.S.proj z ∈ B := ⟨hbr, T, hT, z, hz, rfl⟩
  refine hU' _ hzB T (fun a => ?_) z hz rfl
  exact (hTW a).mono (inter_subset_inter_right _ (biInter_subset_of_mem hzB))

end TangencyData
end HenonTree

#print axioms HenonTree.TangencyData.infinite_branchPoints
