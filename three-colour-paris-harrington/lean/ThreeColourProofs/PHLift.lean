import ThreeColourProofs.PHSmall
import ThreeColourProofs.CutReduce

/-! A rank reduction on resource-labelled omega derivations. -/
namespace GCut
open DescentPH
noncomputable section

variable {h k d m l : ℕ} {a b c : family (h+1) k} {Γ : Seq}

theorem mono_norm {e : family h k} (hn : norm e ≤ m) (hm : 1 ≤ m) {j : ℕ}
    (hj : j ≤ m) : norm (appendTerm (nilCNF (h+1) k) e j) ≤ m :=
  app_norm_le (by simp) (by simpa) hn hj

theorem pow_norm {e : family h k} (hn : norm e ≤ m) (hm : 1 ≤ m) :
    norm (power e) ≤ m :=
  mono_norm hn hm hm

theorem pow_strict {e f : family h k} (lt : e < f) : power e < power f :=
  replace_last _ lt _

theorem cover_two (a b : family h k) :
    natural (power a) (power b) < appendTerm (nilCNF (h+1) k) (max a b) 3 := by
  let c := max a b
  have P {e : family h k} (he : e ≤ c) : power e ≤ power c :=
    he.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun hl => (pow_strict hl).le)
  have pl : ∀ {i j : family (h+1) k}, i ≤ j → ∀ u, natural i u ≤ natural j u := by
    intro i j ij u
    rcases ij.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (natural_left lt _).le
  have q := pl (P (le_max_left a b)) (power b)
  rw [natural_comm (power c) (power b)] at q
  refine lt_of_le_of_lt (q.trans (pl (P (le_max_right a b)) (power c))) ?_
  have h₂ : natural (power c) (power c) = appendTerm (nilCNF (h+1) k) c 2 := by
    rw [show 2 = 1+1 from rfl, append_succ]
    apply coeff_inj
    simp [power]
  rw [h₂,show (3:ℕ) = 2+1 from rfl, append_succ _ _ 2]
  exact drop_last _ _

theorem D.liftRank (p : D (d+1) m a Γ) : D d m (power a) Γ := by
  induction p with
  | ax hm ha hp hΓ => exact .ax hm (pow_norm ha (by omega)) hp hΓ
  | rep hm ha lt _ ih => exact .rep hm (pow_norm ha (by omega)) (pow_strict lt) ih
  | ex hm ha he hx lt _ ih =>
    exact .ex hm (pow_norm ha (by omega)) he hx (pow_strict lt) ih
  | all hm ha he b lt _ ih =>
    exact .all hm (pow_norm ha (by omega)) he (fun i => power (b i))
      (fun i => pow_strict (lt i)) ih
  | @cut m s a b c Γ A hm ha hs hp hl hr dl dr il ir =>
    rcases Nat.eq_or_lt_of_le hs with rfl|hsmall
    · have hred := D.reduce hp il ir
      rw [show 2*m+2*m = 2*(2*m) by omega] at hred
      have hb : norm (max b c) ≤ 2*m := by
        rcases max_choice b c with eq|eq
        · rw [eq]; exact dl.norm_le
        · rw [eq]; exact dr.norm_le
      exact .rep hm (pow_norm ha (by omega)) (replace_last _ (max_lt hl hr) 3)
        (.rep (by omega) (mono_norm hb (by omega) (by omega)) (cover_two b c) hred)
    · exact .cut hm (pow_norm ha (by omega)) (Nat.le_of_lt_succ hsmall) hp
        (pow_strict hl) (pow_strict hr) il ir

end
end GCut
#print axioms GCut.D.liftRank
