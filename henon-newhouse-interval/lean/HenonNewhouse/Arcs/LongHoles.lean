import HenonNewhouse.Arcs.Lines

/-!
# Step 3: long half-holes give durable arcs

* `ArcModel.regular_of_safe`: "The points of `Λ'` are regular until `m'`, or we have (ii)".
* `ArcModel.durable_of_safe`: an arc of length at least `4e-3` is durable, by Lemma 5.10(2).
* `ArcModel.durable_of_longPassage`: the situation of (C7)(4), by Lemma 5.10(1) or (2).
-/

open Set Topology Filter

namespace HenonNewhouse.Arcs

namespace ArcModel

variable {P : Type*} [CompleteLinearOrder P] [TopologicalSpace P] [OrderTopology P]
  [DenselyOrdered P] {M : ArcModel P}

variable (F : M.Facts)

include F in
/-- Let `[a, b]` be an arc of the half-hole of `(μ, c', X)`, at distance at least `3e-9` from
`c'`, that satisfies the guarantee of (C7). Its points in `(c, q)` are regular until `t`, or `(c,
q)` contains a durable arc. Three cases for the date of the line in case (iii) of Lemma 5.15. -/
theorem regular_of_safe {t μ : ℕ} {q c c' X a b u : P} (IH : M.MainLemma t) (hC : M.Central q)
    (hq : M.Free t q) (hF : M.Follow μ c' X t) (hXq : X ∈ uIcc c' q)
    (hnf : M.NoFoldBefore t (uIoo c q)) (ha : a ∈ uIcc c' b) (hb : b ∈ uIcc c' X)
    (hda : 3e-9 ≤ M.len μ c' a) (hS : M.Safe μ t a b) (hu : u ∈ uIcc a b) (hcu : u ∈ uIoo c q) :
    M.Regular t u ∨ M.Durable t (uIoo c q) := by
  have hr : r = 1e-11 := rfl
  rcases IH q u hC hq (hnf.mono le_rfl fun v hv => by btw) with h | ⟨n, hn, h⟩ |
    ⟨μ', c₂, X₂, hμ', hF₂, hX₂, huX, hl⟩
  · exact Or.inl h
  · exact Or.inr (h.mono hn.le fun v hv => by btw)
  · exfalso
    have hL₂ := hF₂.trueLine F huX
    have huX' : u ∈ uIcc c' X := by btw
    rcases lt_trichotomy μ' μ with h | h | h
    · -- `u` has a defect before `μ`, but it is regular until `μ`
      have := (hF.good u huX').1.r_le hL₂ h
      rw [len_comm] at this
      linarith
    · -- `u` is at distance at least `3e-9` from the fold
      subst h
      have h1 := trueLine_unique F hL₂ (hF.trueLine F huX')
      subst h1
      have : M.len μ' c₂ a ≤ M.len μ' c₂ u := len_mono left_mem_uIcc (by btw)
      linarith
    · -- `u` came closer than `2e-9` to a fold after `μ`
      have := (hS.2 u hu μ' _ h hμ'.le (Or.inl ⟨c₂, hL₂, rfl⟩)).1
      rw [len_comm] at this
      linarith

include F in
/-- "If the image of `Λ` has length at least `4e-3` at time `m'`, then `Λ` is durable by Lemma
5.10(2)." -/
theorem durable_of_safe {t μ : ℕ} {q c c' X a b : P} (IH : M.MainLemma t) (hC : M.Central q)
    (hq : M.Free t q) (hF : M.Follow μ c' X t) (hμ : μ < t) (hXq : X ∈ uIcc c' q)
    (hnf : M.NoFoldBefore t (uIoo c q)) (ha : a ∈ uIcc c' b) (hb : b ∈ uIcc c' X)
    (hda : 3e-9 ≤ M.len μ c' a) (hS : M.Safe μ t a b) (hca : c ∈ uIcc c' a)
    (hl : 4e-3 ≤ M.len t a b) : M.Durable t (uIoo c q) := by
  by_cases hD : M.Durable t (uIoo c q)
  · exact hD
  have hsub : uIoo a b ⊆ uIoo c q := fun u hu => by btw
  have hreg : ∀ u ∈ uIoo a b, M.Regular t u := fun u hu =>
    (regular_of_safe F IH hC hq hF hXq hnf ha hb hda hS (by btw) (hsub hu)).resolve_right hD
  refine (F.durable_long t a b hreg hl fun u hu ν hν d hst hd hlast => ?_).mono le_rfl hsub
  have huX : u ∈ uIcc c' X := by btw
  have hL := hF.trueLine F huX
  have hH := F.H_bounds μ c' hF.hole.1 hF.hole.2.1
  have hlu : M.len μ u c' ≤ 1.065e-7 := by
    have : M.len μ u c' ≤ M.len μ c' X := len_mono huX left_mem_uIcc
    rw [hF.hole.2.2] at this
    linarith
  rcases lt_trichotomy ν μ with h | h | h
  · -- the start at the date of the line is a later one
    have := hlast μ h hμ.le _ ⟨hF.stop F huX, Or.inl ⟨c', hL, rfl⟩⟩
    linarith
  · subst h
    refine ⟨?_, hS.1⟩
    rcases hst.2 with ⟨c₂, h2, rfl⟩ | ⟨ν', c₂, X₂, h2, rfl⟩
    · rw [trueLine_unique F h2 hL, len_comm]
      have : M.len ν c' a ≤ M.len ν c' u := len_mono left_mem_uIcc (by btw)
      linarith
    · have := F.c5_dist ν u ν' c₂ X₂ h2
      linarith
  · have h2 := hS.2 u (by btw) ν d h hν hst.2
    exact ⟨by linarith, h2.2 hd⟩

include F in
/-- During the 41 steps before `t` the points of `[a, b]` have not come closer than `3e-5` to a
fold; so the regular ones are healthy at `|D| < 1e-3`, by (C6)(5). -/
theorem healthy_of_safe {t μ : ℕ} {a b u : P} (hS : M.Safe μ t a b) (hu : u ∈ uIcc a b)
    (hr : M.Regular t u) (hn : M.near t u) (hd : |M.D t u| < 1e-3) : M.healthy t u := by
  by_contra h
  obtain ⟨ν, c₂, hL, hl, hB, ht, -⟩ := F.unhealthy t u (controlled F hr) hn hd h
  have hδ : δ = 2e-8 := rfl
  have h1 := hS.1
  have h2 := (hS.2 u hu ν _ (by omega) hB.2.1.le (Or.inl ⟨c₂, hL, rfl⟩)).2 (by linarith)
  omega

include F in
/-- Regular points of `[a, b]` are not zeros of `D` at time `t`. -/
theorem ne_zero_of_safe {t μ : ℕ} {a b u : P} (hμ : μ < t) (hS : M.Safe μ t a b)
    (hu : u ∈ uIcc a b) (hr : M.Regular t u) (hn : M.near t u) : M.D t u ≠ 0 := by
  intro h
  have hf := fold_of_zero F hr ⟨hn, h⟩
  have := (hS.2 u hu t _ hμ le_rfl
    (Or.inl ⟨u, trueLine_self hf hr (healthy_of_fold F hf hr), rfl⟩)).1
  rw [len_self] at this
  linarith

include F in
/-- **Step 3**, in the situation of (C7)(4). The end zone of the line `(μ, c', X)` contains `c`
(Step 2: take `c₁ = c`), or a point `c₁` such that the walk from `c` to `c₁` has length at most
`1.73e-4` (Step 1). If at time `t` the half-hole is longer than `1.2e-3` and `D` vanishes in the
end zone or beyond the tip, then `(c, q)` contains a durable arc. -/
theorem durable_of_longPassage {t μ : ℕ} {q c c₁ c' X : P} (IH : M.MainLemma t) (hC : M.Central q)
    (hq : M.Free t q) (hF : M.Follow μ c' X t) (hμ : μ < t) (hXq : X ∈ uIcc c' q)
    (hcq : c ∈ uIcc c' q) (hnf : M.NoFoldBefore t (uIoo c q)) (hLP : M.LongPassage μ c' X t)
    (hc₁ : c₁ ∈ uIcc c' c) (hd : M.len μ c' c₁ < 3e-9) (hl : M.len t c₁ c ≤ 1.73e-4)
    (hc : c₁ = c ∨ M.Regular t c ∧ M.healthy t c ∧ M.near t c ∧ |M.D t c| ≤ 5e-4) :
    M.Durable t (uIoo c q) := by
  by_cases hD : M.Durable t (uIoo c q)
  · exact hD
  have hH := F.H_bounds μ c' hF.hole.1 hF.hole.2.1
  obtain ⟨hb1, hb2⟩ := F.cut_mem μ c' X t hF.hole
  set b := M.cut μ c' X t with hb
  obtain ⟨p, hp1, hp2⟩ := exists_len (M := M) (t := μ) (c := c') (q := b) (h := 3e-9)
    (by norm_num) (by linarith)
  obtain ⟨hS, hshort⟩ := F.c7_four μ c' X t p hF hμ hLP hp1 hp2
  have hbq : b ∈ uIcc c' q := by btw using hb1 hXq
  have hpq : p ∈ uIcc c' q := by btw using hp1 hbq
  have hc₁p : c₁ ∈ uIcc c' p := by
    have h1 : c₁ ∈ uIcc c' q := by btw using hc₁ hcq
    exact mem_of_len_le (M := M) (t := μ) (q := q) hpq h1 (by linarith)
  -- lengths at time `t`
  have hlong := hLP.1
  rw [← hb, len_add hp1] at hlong
  have hcp : M.len t c' c ≤ M.len t c' p + 1.73e-4 := by
    rw [len_add hc₁]
    have : M.len t c' c₁ ≤ M.len t c' p := len_mono left_mem_uIcc hc₁p
    linarith
  have hpb : 1.1e-3 ≤ M.len t p b := by
    by_contra h
    have := (hshort (by linarith)).1
    linarith
  -- `c` is before `b`
  have hcb : c ∈ uIcc c' b := by
    refine mem_of_len_le (M := M) (t := t) (q := q) hbq hcq ?_
    rw [len_add hp1]; linarith
  -- `p'` is the farther of `p` and `c`; the arc `Λ'` is `(p', b)`
  obtain ⟨p', hp'1, hp'2, hcp', hp'l, hp'c⟩ : ∃ p' ∈ uIcc p b, 3e-9 ≤ M.len μ c' p' ∧
      c ∈ uIcc c' p' ∧ M.len t p b - 1.73e-4 ≤ M.len t p' b ∧
      (p' = p ∨ (p' = c ∧ M.Regular t c ∧ M.healthy t c ∧ M.near t c ∧ |M.D t c| ≤ 5e-4)) := by
    by_cases h : c ∈ uIcc c' p
    · exact ⟨p, left_mem_uIcc, hp2.ge, h, by linarith, Or.inl rfl⟩
    · have h1 : p ∈ uIcc c' c := by btw using h hpq hcq
      have h2 : c ∈ uIcc p b := by btw using h1 hcb hp1
      refine ⟨c, h2, ?_, right_mem_uIcc, ?_, Or.inr ⟨rfl, hc.resolve_left ?_⟩⟩
      · rw [← hp2]; exact len_mono left_mem_uIcc h1
      · rw [len_add h2]; rw [len_add h1] at hcp; linarith
      · rintro rfl; exact h hc₁p
  have hS' : M.Safe μ t p' b := ⟨hS.1, fun u hu => hS.2 u (by btw using hu hp'1)⟩
  have hp'b : p' ∈ uIcc c' b := by btw using hp'1 hp1
  by_cases hlen : 4e-3 ≤ M.len t p' b
  · exact durable_of_safe F IH hC hq hF hμ hXq hnf hp'b hb1 hp'2 hS' hcp' hlen
  -- the remaining case: `Λ` is shorter than `4.4e-3`
  have hpD := (hshort (by linarith)).2
  have hregΛ : ∀ u ∈ uIcc p' b, u ∈ uIoo c q → M.Regular t u := fun u hu hu' =>
    (regular_of_safe F IH hC hq hF hXq hnf hp'b hb1 hp'2 hS' hu hu').resolve_right hD
  obtain ⟨v, hv, hvl⟩ := exists_len (M := M) (t := t) (c := p') (q := b) (h := 2.8e-4)
    (by norm_num) (by linarith)
  have hvb : v ≠ b := by rintro rfl; linarith
  have hvb' : ∀ u ∈ uIcc p' v, u ∈ uIcc p' b ∧ u ≠ b := fun u hu => by btw using hu hv hvb
  have hin : ∀ u ∈ uIcc p' v, u ≠ p' → u ∈ uIoo c q := fun u hu hup => by
    obtain ⟨h1, h2⟩ := hvb' u hu
    btw using h1 h2 hup hcp' hp'b hb1 hXq
  have hp'D : M.near t p' ∧ |M.D t p'| ≤ 5e-4 := by
    rcases hp'c with rfl | ⟨rfl, -, -, h1, h2⟩
    · exact hpD
    · exact ⟨h1, h2⟩
  have hhealthy : ∀ u ∈ uIcc p' v, u ≠ v → M.near t u → |M.D t u| < 1e-3 →
      M.Regular t u ∧ M.healthy t u := by
    intro u hu _ hun hud
    obtain ⟨h1, h2⟩ := hvb' u hu
    by_cases h : u = c
    · -- only if `p' = c`
      have h3 : p' = c := by btw using h1 h hcp' hp'b
      rcases hp'c with h4 | ⟨-, h3', h4, -⟩
      · have h5 : c = p := h3.symm.trans h4
        rcases hc with h6 | h6
        · exfalso
          rw [h6, h5, hp2] at hd
          exact lt_irrefl _ hd
        · rw [h]; exact ⟨h6.1, h6.2.1⟩
      · rw [h]; exact ⟨h3', h4⟩
    · have h3 := hregΛ u h1 (by btw using h1 h2 h hcp' hp'b hb1 hXq)
      exact ⟨h3, healthy_of_safe F hS' h1 h3 hun hud⟩
  have harc := arc_near F hp'D.1 hhealthy (by rw [hvl]; linarith [hp'D.2])
  refine (F.durable_healthy t p' v (fun u hu => ?_) (by rw [hvl]; norm_num)).mono le_rfl
    fun u hu => hin u (mem_uIcc_of_uIoo hu).1 (mem_uIcc_of_uIoo hu).2.1
  obtain ⟨hu1, hu2, -⟩ := mem_uIcc_of_uIoo hu
  obtain ⟨h1, h2⟩ := harc u hu1
  have h3 : M.len t p' u ≤ M.len t p' v := len_mono left_mem_uIcc hu1
  have h4 : |M.D t u| < 1e-3 := by rw [hvl] at h3; linarith [hp'D.2]
  have h6 := (hvb' u hu1).1
  have h5 := hregΛ u h6 (hin u hu1 hu2)
  exact ⟨healthy_of_safe F hS' h6 h5 h1 h4, h1, h4, ne_zero_of_safe F hμ hS' h6 h5 h1⟩

end ArcModel

end HenonNewhouse.Arcs
