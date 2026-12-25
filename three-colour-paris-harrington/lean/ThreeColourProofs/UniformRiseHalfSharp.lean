import ThreeColourProofs.UniformRiseHalfStart
import ThreeColourProofs.RelBoundLaw

/-!
The first extraction index is ⌊l/2⌋+1, without a change of the input m+x. The last bound accepts
two copies of the main monomial and a tail of length two, also at exponent zero.
-/
namespace GCut
open DescentPH
noncomputable section

variable {d m t l k r h : ℕ} {Γ Δ : Seq} {g : Seed}

theorem FinD.first_pair (p : FinD (d+1) m l Γ) (hl : l ≤ m) (hk : l/2 < k) :
    D d m (copies (ofNatK (l/2) hk) 2) Γ := by
  have := p.lower
  exact Half.full_odd d (l/2) hk p (by omega) (by omega)

namespace Half

theorem gap {e f : family h k} (H : e < f) :
    plus (appendTerm (nilCNF (h+1) k) e 2) 2 < power f := by
  have hf := (nil_le e).trans_lt H
  refine greater_iff.mpr ⟨f,?_,?_⟩
  · intro i hi
    simp [plus,power,(H.trans hi).ne,(hf.trans hi).ne,hi.ne']
  · simp [plus,power,H.ne,hf.ne]

theorem finish {a : family (h+1) (k+1)} (p : D (r+1) m a Γ)
    (ht : a < tower (h+1) k) (hg : plus a 2 < tower (h+1) k)
    (hn : norm (plus a 2) ≤ m) (hs : Simple Δ) (side : Rel.Sides g m Γ Δ) :
    Solved Δ (g.endPoint (h+r+2) k m) := by
  induction r generalizing h with
  | zero =>
    exact (Rel.strategic p hs side).mono (g.bound (reach_small hg.le hn))
  | succ r ih =>
    rw [show h+(r+1)+2 = (h+1)+r+2 by omega]
    exact ih p.liftRank (pow_strict ht) (gap_at_power ht 2)
      (Rel.norm_power_two p.lower p.norm_le)

theorem ceiling {a : family 0 (k+1)} (p : D (r+1) m (copies a 2) Γ)
    (ha : a < tower 0 k) (hna : norm a + 2 ≤ m)
    (hs : Simple Δ) (side : Rel.Sides g m Γ Δ) :
    Solved Δ (g.endPoint (r+2) k m) := by
  have hm := p.lower
  have h₀ : copies a 2 < tower 1 k := replace_last _ ha _
  have hn : norm (copies a 2) ≤ m-2 := copies_norm (by omega) (by omega) (by omega)
  have hp := finish p h₀ (gap ha) ((norm_plus _ _).trans (by omega)) hs side
  rwa [Nat.zero_add] at hp

end Half

namespace Syntax
variable {P : Rule} {L : List Rule}

theorem Z.seed_bound_sharp (p : Z d t l (relative P L)) (hd : 2 ≤ d) (hL : Answers g L)
    (hm : 4 ≤ m) (hl : l ≤ m) (ht : t ≤ m) (x : ℕ) :
    ∃ y ≤ g.endPoint d (l/2+1) (m+x), P x y := by
  obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
  let a := ofNatK (l/2) (show l/2 < l/2+2 by omega)
  have h₀ : D (j+1) m (copies a 2) (insert (.all (fun i => ask (P i))) (debts L)) :=
    (p.eval_relative hm ht).first_pair hl (show l/2 < l/2+2 by omega)
  have hs : Simple ∅ := by intro A hA; cases hA
  have side : Rel.Sides g (m+x) (insert (ask (P x)) (debts L)) (insert (ask (P x)) ∅) := by
    intro A hA
    rcases Set.mem_insert_iff.mp hA with rfl|⟨R,hR,rfl⟩
    · exact .inl (Set.mem_insert _ _)
    · exact .inr (hL.refute hR _)
  have ha : a < tower 0 (l/2+1) := show l/2 < l/2+1 by omega
  have hn : norm a + 2 ≤ m+x := show l/2+2 ≤ m+x by omega
  have hh := Half.ceiling (h₀.inv x) ha hn (hs.add (.ask (P x))) side
  exact hh.question.resolve_right (by simp [Solved])

end Syntax
end
#print axioms FinD.first_pair
#print axioms Half.ceiling
#print axioms Syntax.Z.seed_bound_sharp
end GCut
