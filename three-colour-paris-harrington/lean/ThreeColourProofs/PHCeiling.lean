import ThreeColourProofs.PHWitness
import ThreeColourProofs.CutFinite
import ThreeColourProofs.DescentPHLower

/-! All ranks and the final fast-growing bound. -/
namespace GCut
open DescentPH
noncomputable section

variable {h k r m l : ℕ} {a b : family 0 k} {Γ : Seq}

def peak (a : family 0 k) : (j : ℕ) → family j k
  | 0 => a
  | j+1 => power (peak a j)

theorem peak_strict (hab : a < b) (j : ℕ) : peak a j < peak b j := by
  induction j with
  | zero => exact hab
  | succ j ih => exact pow_strict ih

theorem gap_at_power {e f : family h k} (H : e < f) (j : ℕ) :
    plus (power e) j < power f := by
  have hf := (nil_le e).trans_lt H
  refine greater_iff.mpr ⟨f,?_,?_⟩
  · intro i hi
    simp [plus,power,(H.trans hi).ne,(hf.trans hi).ne,hi.ne']
  · simp [plus,power,H.ne,hf.ne]

theorem D.collapse (p : D (r+1) m (peak a (h+1)) Γ) :
    D 1 m (peak a (h+r+1)) Γ := by
  induction r generalizing h with
  | zero => exact p
  | succ r ih =>
    rw [show h+(r+1) = (h+1)+r by omega]
    exact ih p.liftRank

theorem peak_tower (k j : ℕ) : peak (tower 0 k) j = tower j k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [peak,ih]; rfl

theorem D.ceiling (p : D 1 m (peak (ofNatK l (show l < l+2 by omega)) (r+1)) Γ)
    (s : Simple Γ) : Solved Γ (endPoint (r+2) (l+1) (4*m)) := by
  let a := ofNatK l (show l < l+2 by omega)
  have he : a < tower 0 (l+1) := show l < l+1 by omega
  have hl : plus (peak a (r+1)) 2 < tower (r+1) (l+1) := by
    rw [← peak_tower]
    exact gap_at_power (peak_strict he r) 2
  have hm := p.lower
  have hn : norm (plus (peak a (r+1)) 2) ≤ 4*m :=
    (norm_plus _ _).trans (by have := p.norm_le; unfold a; omega)
  refine (p.solve s).mono ?_
  rw [← tower_endPoint (r+1) (l+1) (4*m) (by omega)]
  exact (reach_small hl.le hn).bound

theorem FinD.ceiling (p : FinD r m l Γ) (hr : 2 ≤ r) (hl : l ≤ m) (s : Simple Γ) :
    Solved Γ (endPoint r (l+1) (4*m)) := by
  obtain ⟨j,rfl⟩ : ∃ j, r = j+2 := ⟨r-2,by omega⟩
  let a := ofNatK l (show l < l+2 by omega)
  have h₀ : D (j+1) m (peak a (0+1)) Γ := p.first hl (show l < l+2 by omega)
  have h₁ := h₀.collapse
  rw [Nat.zero_add] at h₁
  exact h₁.ceiling s

end
end GCut
#print axioms GCut.FinD.ceiling
