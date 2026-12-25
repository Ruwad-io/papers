import ThreeColourProofs.RamseyUpperTrace

/-!
A Hardy evaluation with a finite shift on every exponent. The shift
pays for the primitive recursive control function. A comparison of
evaluations at different exponents always uses a bound on the norm
of the smaller exponent.
-/
namespace GPalette.Upper
open DescentPH GCut Finset
noncomputable section

variable {h k i x y : ℕ} {r a b : family (h+2) k} {e d : family (h+1) k}

def mass (a : family (h+2) k) := (coeff a).sum (fun _ n => n)

theorem mass_app (r : family (h+2) k) (e : family (h+1) k) :
    mass (appendTerm r e 1) = mass r + 1 := by
  unfold mass
  rw [coeff_app,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl]

theorem mass_le (a : family (h+2) k) : mass a ≤ norm a * norm a := by
  have hh := sum_le_card_nsmul (coeff a).support (coeff a) (norm a)
    (fun e _ => coeff_le_norm _ e)
  rw [smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (card_le_norm _))

def hardy (i : ℕ) (a : family (h+2) k) (x : ℕ) : ℕ :=
  if ha : a = nilCNF _ _ then x
  else hardy i (DescentPH.peel a ha).1 (fast (plus (DescentPH.peel a ha).2 i) x)
termination_by mass a
decreasing_by
  exact Nat.lt_of_succ_le ((mass_app _ _).symm.trans (congrArg mass (peel_spec a ha).2.symm)).le

@[simp] theorem hardy_nil (i x : ℕ) :
    hardy i (nilCNF (h+2) k) x = x := by rw [hardy,dite_eq_left rfl]

theorem hardy_app (hr : high r e) (i x : ℕ) :
    hardy i (appendTerm r e 1) x = hardy i r (fast (plus e i) x) := by
  have hn : appendTerm r e 1 ≠ nilCNF _ _ :=
    ((nil_le r).trans_lt (drop_last r e)).ne'
  obtain ⟨hi,ha⟩ := peel_spec _ hn
  obtain ⟨h₁,h₂⟩ := peel_unique hi hr ha.symm
  rw [hardy,dite_eq_right hn,h₁,h₂]

theorem hardy_bounds (i : ℕ) (a : family (h+2) k) :
    Monotone (hardy i a) ∧ ∀ x, x ≤ hardy i a x := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases hz : a = nilCNF _ _
    · subst a
      exact ⟨fun _ _ h => by simpa using h,fun _ => by simp⟩
    obtain ⟨u,f,hu,rfl⟩ := unappend a hz
    obtain ⟨hm,hg⟩ := ih _ (drop_last u f)
    constructor
    · intro x y hxy
      rw [hardy_app hu,hardy_app hu]
      exact hm ((fast_strict _).monotone hxy)
    · intro x
      rw [hardy_app hu]
      exact (fast_grow _ x).le.trans (hg _)

/-- Peeling a point strictly between r and r+ω^e cannot affect r. -/
theorem inside {u : family (h+2) k} {f : family (h+1) k}
    (hr : high r e) (hu : high u f) (hl : r < appendTerm u f 1)
    (hh : appendTerm u f 1 < appendTerm r e 1) : f < e ∧ r ≤ u := by
  have hf : f < e := by
    by_contra! h
    apply hl.ne
    apply coeff_inj
    ext j
    rcases le_or_gt e j with hj|hj
    · exact (between hr hl hh j hj).symm
    · rw [hr j hj,(hu.append 1) j (hj.trans_le h)]
  refine ⟨hf,le_of_not_gt (fun hl' => ?_)⟩
  apply hl'.ne
  apply coeff_inj
  ext j
  rcases le_or_gt f j with hj|hj
  · exact (between hu hl' hl j hj).symm
  · rw [hu j hj,hr j (hj.trans hf)]

theorem below_strip (hr : high r e) (hl : r ≤ b) (hu : b < appendTerm r e 1)
    (hd : ∀ j ∈ (coeff b).support, j < e → j ≤ d)
    (hn : norm b+i ≤ y) :
    hardy i b y ≤ hardy i r ((fast (plus d i))^[mass b] y) := by
  induction b using WellFoundedLT.induction generalizing y with
  | ind b ih =>
    rcases hl.eq_or_lt with rfl|hl
    · exact (hardy_bounds i r).1 (fast_count _ _ (Nat.zero_le _))
    have hb := ((nil_le r).trans_lt hl).ne'
    obtain ⟨u,f,hf,rfl⟩ := unappend b hb
    obtain ⟨he,hru⟩ := inside hr hf hl hu
    have hu' := drop_last u f
    have hfd := hd f (by simp) he
    have hsub : (coeff u).support ⊆ (coeff (appendTerm u f 1)).support :=
      Finsupp.support_mono (by intro j; simp)
    have hfu := app_norm_ge u f 1
    have hff := e_norm_ge u f
    have hmore := fast_grow (plus f i) y
    have hnext := @ih u hu' (fast (plus f i) y) hru (hu'.trans hu) (fun j hj => hd j (hsub hj))
      (by omega)
    rw [hardy_app hf,mass_app,Function.iterate_succ_apply]
    apply hnext.trans
    apply (hardy_bounds i r).1
    apply (fast_strict _).monotone.iterate
    exact (reach_small (plus_mono hfd i) ((norm_plus f i).trans (by omega))).bound

theorem shifted_ff (e : family (h+1) k) (hx : i ≤ x) :
    ff i x ≤ fast (plus e i) x := by
  have hn := norm_plus (nilCNF (h+1) k) i
  rw [norm_nil,zero_add] at hn
  have eq := (reach_small (plus_mono (nil_le e) i) (hn.trans hx)).bound
  unfold plus at eq
  rwa [finite_fast] at eq

theorem hardy_drop (hba : b < a) (hn : norm b+i+1 ≤ x) (hm : mass b ≤ x) :
    hardy i b (ff i x) ≤ hardy i a x := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨u,f,hf,rfl⟩ := unappend a ((nil_le _).trans_lt hba).ne'
    rw [hardy_app hf]
    rcases lt_trichotomy b u with hl|rfl|hl
    · exact (ih u (drop_last u f) hl).trans
        ((hardy_bounds i u).1 (fast_grow _ x).le)
    · exact (hardy_bounds i _).1 (shifted_ff _ (by omega))
    let J := (coeff b).support.filter (· < f)
    have hJ : J.Nonempty := by
      by_contra hn'
      apply hl.ne
      apply coeff_inj
      ext j
      rcases le_or_gt f j with hj|hj
      · exact (between hf hl hba _ hj).symm
      · rw [hf _ hj]
        exact Eq.symm (by
          by_contra h
          exact hn' ⟨j,mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,hj⟩⟩)
    let t := J.max' hJ
    have ht := mem_filter.mp (show t ∈ J from max'_mem _ _)
    have hnorm := subnorm _ ht.1
    have hxi := ff_grow i x
    have hseg := below_strip (i := i) (d := t) (y := ff i x) hf hl.le hba
      (fun j hj hj' => le_max' J j (mem_filter.mpr ⟨hj,hj'⟩)) (by omega)
    apply hseg.trans
    apply (hardy_bounds i u).1
    calc
      _ ≤ (fast (plus t i))^[mass b] (fast (plus t i) x) :=
        (fast_strict _).monotone.iterate _ (shifted_ff _ (by omega))
      _ = (fast (plus t i))^[mass b+1] x := (Function.iterate_succ_apply ..).symm
      _ ≤ (fast (plus t i))^[x+1] x := fast_count _ _ (Nat.succ_le_succ hm)
      _ = fast (plus t (i+1)) x := (plus_step _ _ _).symm
      _ ≤ fast (plus f i) x := (reach_small (plus_succ_le ht.2 i)
        ((norm_plus ..).trans (by omega))).bound

end
#print axioms below_strip
#print axioms hardy_drop
end GPalette.Upper
