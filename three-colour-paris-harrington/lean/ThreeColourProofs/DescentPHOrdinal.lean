import ThreeColourProofs.DescentPHColor
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
/-! Appending a last Cantor monomial to a prefix. -/
namespace DescentPH
noncomputable section
variable {h k : ℕ}

instance (h k : ℕ) : WellFoundedLT (family h k) := by
  induction h with
  | zero => exact inferInstanceAs (WellFoundedLT (Fin (max k 1)))
  | succ h ih =>
    let _ := ih
    exact inferInstanceAs (WellFoundedLT (Colex (family h k →₀ ℕ)))

def nilCNF : (h k : ℕ) → family h k
  | 0, k => (⟨0, by omega⟩ : Fin (max k 1))
  | h+1, k => toColex (0 : family h k →₀ ℕ)

def appendTerm (r : family (h+1) k) (e : family h k) (c : ℕ) : family (h+1) k :=
  toColex (coeff r + Finsupp.single e c)

def high (r : family (h+1) k) (e : family h k) : Prop :=
  ∀ d, d < e → coeff r d = 0

@[simp] theorem coeff_nil : coeff (nilCNF (h+1) k) = 0 := rfl
@[simp] theorem coeff_app (r : family (h+1) k) (e : family h k) (c : ℕ) :
    coeff (appendTerm r e c) = coeff r + Finsupp.single e c := rfl
theorem coeff_inj {a b : family (h+1) k} (H : coeff a = coeff b) : a = b :=
  ofColex.injective H

@[simp] theorem append_zero (r : family (h+1) k) (e : family h k) :
    appendTerm r e 0 = r := by
  apply coeff_inj
  simp

theorem append_succ (r : family (h+1) k) (e : family h k) (c : ℕ) :
    appendTerm r e (c+1) = appendTerm (appendTerm r e c) e 1 := by
  apply coeff_inj
  simp [Finsupp.single_add, add_assoc]

theorem high.append {r : family (h+1) k} {e : family h k} (H : high r e) (c : ℕ) :
    high (appendTerm r e c) e := by
  intro d hd
  simp [H d hd, hd.ne]

theorem high.lower {r : family (h+1) k} {e e' : family h k}
    (H : high r e) (he : e' < e) : high r e' :=
  fun d hd => H d (hd.trans he)

theorem high_nil (e : family h k) : high (nilCNF (h+1) k) e := by
  intro d _
  simp

theorem drop_last (r : family (h+1) k) (e : family h k) :
    r < appendTerm r e 1 := by
  apply greater_iff.mpr
  refine ⟨e, ?_, ?_⟩
  · intro d hd
    simp [hd.ne']
  · simp

theorem replace_last (r : family (h+1) k) {e e' : family h k} (he : e' < e)
    (c : ℕ) : appendTerm r e' c < appendTerm r e 1 := by
  apply greater_iff.mpr
  refine ⟨e, ?_, ?_⟩
  · intro d hd
    simp [hd.ne', (he.trans hd).ne']
  · simp [he.ne']

theorem unappend (a : family (h+1) k) (ha : a ≠ nilCNF (h+1) k) :
    ∃ (r : family (h+1) k) (e : family h k), high r e ∧ a = appendTerm r e 1 := by
  have hn : (coeff a).support.Nonempty := by
    by_contra hc
    exact ha (coeff_inj (by
      rw [coeff_nil, ← Finsupp.support_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hc))
  let e := (coeff a).support.min' hn
  have hm : e ∈ (coeff a).support := Finset.min'_mem _ _
  have hs : coeff a e ≠ 0 := Finsupp.mem_support_iff.mp hm
  let r : family (h+1) k :=
    toColex ((coeff a).erase e + Finsupp.single e (coeff a e - 1))
  have er : coeff r = (coeff a).erase e + Finsupp.single e (coeff a e - 1) := rfl
  refine ⟨r, e, ?_, ?_⟩
  · intro d hd
    have hz : coeff a d = 0 := by
      by_contra hne
      exact (not_le_of_gt hd) (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hne))
    simp [er, hd.ne, hz]
  · apply coeff_inj
    ext d
    by_cases hd : d = e
    · subst d
      simp only [coeff_app, er, add_apply, Finsupp.erase_same,
        Finsupp.single_eq_same]
      omega
    · simp [er, hd]

theorem norm_le {a : family (h+1) k} {n : ℕ} (card : (coeff a).support.card ≤ n)
    (coef : ∀ i, coeff a i ≤ n)
    (exps : ∀ i ∈ (coeff a).support, norm i ≤ n) : norm a ≤ n := by
  rw [norm]
  exact max_le card (Finset.sup_le fun i hi => max_le (coef i) (exps i hi))

@[simp] theorem norm_nil : norm (nilCNF (h+1) k) = 0 := by
  rw [norm]
  simp

theorem app_norm_ge (r : family (h+1) k) (e : family h k) (c : ℕ) :
    norm r ≤ norm (appendTerm r e c) := by
  have co (i : family h k) : coeff r i ≤ coeff (appendTerm r e c) i := by
    simp
  have su : (coeff r).support ⊆ (coeff (appendTerm r e c)).support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    have := co i
    omega
  apply norm_le
  · exact (Finset.card_le_card su).trans (card_le_norm _)
  · exact fun i => (co i).trans (coeff_le_norm _ _)
  · exact fun _ hi => subnorm _ (su hi)

theorem e_norm_ge (r : family (h+1) k) (e : family h k) :
    norm e ≤ norm (appendTerm r e 1) := by
  apply subnorm
  simp [Finsupp.mem_support_iff]

theorem app_norm_le {r : family (h+1) k} {e : family h k} {c n : ℕ}
    (hz : coeff r e = 0) (nr : norm r+1 ≤ n) (ne : norm e ≤ n) (nc : c ≤ n) :
    norm (appendTerm r e c) ≤ n := by
  have su : (coeff (appendTerm r e c)).support ⊆ insert e (coeff r).support := by
    intro i hi
    by_cases h' : i = e
    · simp [h']
    · rw [Finsupp.mem_support_iff] at hi
      have h₀ : coeff r i ≠ 0 := by simpa [h'] using hi
      exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr h₀)
  apply norm_le
  · have hs := Finset.card_le_card su
    have hb := Finset.card_insert_le e (coeff r).support
    have h₀ := card_le_norm r
    omega
  · intro i
    by_cases h' : i = e
    · simpa [h', hz] using nc
    · simpa [h'] using (coeff_le_norm r i).trans (by omega : norm r ≤ n)
  · intro i hi
    rcases Finset.mem_insert.mp (su hi) with rfl | hh
    · exact ne
    · have h₀ := subnorm _ hh
      omega

end
end DescentPH
