import ThreeColourProofs.PHStrategy

/-! A height reserve for a whole collection of auxiliary rules. -/
namespace GCut
open DescentPH
noncomputable section

variable {h k m t v l s : ℕ} {a b c g : family (h+1) k} {Γ Δ : Seq}

def reserve (m j : ℕ) := peak (ofNatK m (show m < m+2 by omega)) j

theorem norm_reserve (hm : 1 ≤ m) (j : ℕ) : norm (reserve m j) ≤ m := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact pow_norm ih hm

theorem reserve_same (m j : ℕ) : Same (reserve m j) (tower j m) := by
  induction j with
  | zero => exact .finite rfl
  | succ j ih => exact .last (high_nil _) (high_nil _) .empty ih

theorem reserve_fast (hm : 1 ≤ m) (j x : ℕ) :
    fast (reserve m j) x = endPoint (j+1) m x := by
  rw [← tower_endPoint j m x hm,(reserve_same m j).fast_eq]

theorem two_powers {e f d : family h k} (H : e < d) (K : f < d) :
    plus (natural (power e) (power f)) 2 < power d := by
  have hd := (nil_le e).trans_lt H
  refine greater_iff.mpr ⟨d,?_,?_⟩
  · intro i hi
    simp [plus,power,(H.trans hi).ne,(K.trans hi).ne,(hd.trans hi).ne,hi.ne']
  · simp [plus,power,H.ne,K.ne,hd.ne]

theorem top_credit_level (hm : 4 ≤ m) (hl : l ≤ m) (j x : ℕ) :
    credit (reserve m (j+1)) (peak (ofNatK l (show l < m+2 by omega)) (j+1)) (m+x)
      ≤ endPoint (j+2) (m+1) (8*(m+x)) := by
  let a := ofNatK l (show l < m+2 by omega)
  let A := peak a (j+1)
  let g := reserve m (j+1)
  have he : a < tower 0 (m+1) := show l < m+1 by omega
  have hf : ofNatK m (show m < m+2 by omega) < tower 0 (m+1) := show m < m+1 by omega
  have hg : norm g ≤ m := norm_reserve (by omega) _
  have hn : norm A ≤ m := by
    have H (i : ℕ) : norm (peak a i) ≤ m := by
      induction i with
      | zero => exact hl
      | succ _ ih => exact pow_norm ih (by omega)
    exact H _
  have hlt : plus (natural g A) 2 < tower (j+1) (m+1) := by
    rw [← peak_tower]
    exact two_powers (peak_strict hf j) (peak_strict he j)
  have hord : norm (plus (natural g A) 2) ≤ 8*(m+x) := by
    have h₁ := natural_norm g A
    have h₂ := norm_plus (natural g A) 2
    omega
  calc
    _ ≤ fast (tower (j+1) (m+1)) (8*(m+x)) := (reach_small hlt.le hord).bound
    _ = _ := tower_endPoint _ _ _ (by omega)

theorem top_credit (hm : 4 ≤ m) (hl : l ≤ m) (j : ℕ) :
    credit (reserve m (j+1)) (peak (ofNatK l (show l < m+2 by omega)) (j+1)) m
      ≤ diagonal (j+2) (8*m) := by
  exact (top_credit_level hm hl j 0).trans (tower_extract (by omega) (by omega) (by omega) le_rfl)

theorem FinD.strategic (p : FinD (h+2) m l Γ) (hl : l ≤ m) (hs : Simple Δ)
    (side : Sides (reserve m (h+1)) (diagonal (h+2) (8*m)) m Γ Δ) :
    Solved Δ (diagonal (h+2) (8*m)) := by
  have hm := p.lower
  let a := ofNatK l (show l < m+2 by omega)
  have h₀ : D (h+1) m (peak a (0+1)) Γ := p.first hl (show l < m+2 by omega)
  have h₁ := h₀.collapse
  rw [Nat.zero_add] at h₁
  have bound := top_credit hm hl h
  exact (h₁.strategic hs (norm_reserve (by omega) _) bound side).mono bound

end
end GCut
#print axioms GCut.FinD.strategic
