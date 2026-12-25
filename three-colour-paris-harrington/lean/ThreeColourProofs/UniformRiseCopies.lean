import ThreeColourProofs.UniformRiseJump

/-!
At each free index, the difference of two successive numbers of copies is zero or one. The
conditional form of the lemma avoids testing this difference at each level of the induction.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n h k s b N : ℕ} {P : Profile (h+1) (k+1) s} {Γ : Seqn n}
    {A B : Env n → family (h+1) (k+1)} {E : Env n → family h (k+1)}

theorem reverse_side {A : Formula (n+1)} {X : Formula n} (u : Term n) (hu : u.depth ≤ 1)
    (hs : s ≤ d) (hp : Positive s A.dual)
    (base : U d (b+2) [(A.inst .zero).dual,X])
    (step : U d (b+2) (A :: A.inc.dual :: Γ.map Formula.weaken)) :
    U d (b+3) ((A.inst u).dual :: X :: Γ) := by
  rw [show b+3 = max (b+2) (b+2)+1 by omega]
  apply U.ind u hu hs hp _ _ _ base step
  · rw [inst_dual]
    exact .head _
  · simp [List.cons_subset]
  · rw [Formula.dual_dual,inc_dual]
    apply List.cons_subset_cons
    apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem intro_reverse
    (p : U d b [(P.stmt (fun ρ => A (tail ρ))).dual,
      P.atIndex (fun ρ => B (tail ρ)) (fun ρ => ρ 0)]) :
    U d (b+1) [P.stmt B,(P.stmt A).dual] := by
  unfold Profile.stmt
  rw [game]
  apply U.all (.head _) _ p
  simp only [List.map_cons,List.map_nil,weaken_dual,game_weaken]
  simp [List.cons_subset,Profile.stmt,atIndex]

theorem limit_direct (hd : 2 ≤ d) (hs : s+1 ≤ d) (hb : 3*s+3 ≤ b)
    (q m w : Amount n)
    (hm : ∀ ρ, m ρ ≤ q ρ+1) (hw : U d b [need w])
    (u : Term n) (hu : u.depth ≤ 1) (hv : ∀ ρ, m ρ ≤ u.eval ρ)
    (limit : ∀ ρ, act (P.formula (B ρ)) (q ρ) =
      act (P.formula (appendTerm (A ρ) (E ρ) (m ρ))) (w ρ))
    (hc : ∀ i j : Amount (n+1), (∀ ρ, i ρ ≤ q (tail ρ)) → (∀ ρ, j ρ ≤ 1) →
      U d (b+2) (P.stmt (fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ+j ρ)) ::
        (P.stmt (fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ))).dual ::
        Γ.map Formula.weaken)) :
    U d (b+3) ((P.stmt A).dual :: P.atIndex B q :: Γ) := by
  let C := fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (m (tail ρ) - ρ 0)
  have he (v : Term n) : (P.stmt C).inst v =
      P.stmt (fun ρ => appendTerm (A ρ) (E ρ) (m ρ-v.eval ρ)) := by
    unfold Profile.stmt C
    rw [game_inst]
    simp
  have hu' : (P.stmt C).inst u = P.stmt A := by
    rw [he]
    simp only [Nat.sub_eq_zero_of_le (hv _),append_zero]
  have z : U d (b+2) [((P.stmt C).inst .zero).dual,P.atIndex B q] := by
    let D := fun ρ => appendTerm (A ρ) (E ρ) (m ρ)
    have ht : P.atIndex B q = P.atIndex D w := by
      unfold atIndex
      congr 2
      exact funext limit
    rw [he,ht]
    simp only [Term.eval,Nat.sub_zero]
    exact stmt_apply P hd D hb hw
  rw [← hu']
  apply reverse_side (A := P.stmt C) u hu hs (game_pos _ _) z
  let i : Amount (n+1) := fun ρ => m (tail ρ) - (ρ 0+1)
  let j : Amount (n+1) := fun ρ => m (tail ρ) - ρ 0 - i ρ
  have hi : ∀ ρ, i ρ ≤ q (tail ρ) := by
    intro ρ
    have := hm (tail ρ)
    unfold i
    omega
  have hj : ∀ ρ, j ρ ≤ 1 := by intro ρ; unfold j i; omega
  have add (ρ) : i ρ + j ρ = m (tail ρ) - ρ 0 := by unfold j i; omega
  have hp := hc i j hi hj
  simp only [add] at hp
  have eq : (P.stmt C).inc =
      P.stmt (fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ)) := by
    unfold Profile.stmt
    rw [game_inc]
    simp [C,i]
  rw [eq]
  exact hp

theorem limit_copies (hd : 2 ≤ d) (hs : s+1 ≤ d) (r : Ready P d b N)
    (q m w : Amount n) (hn : n ≤ N) (hq : Modest q) (hb : Fits B spare)
    (hm : ∀ ρ, m ρ ≤ q ρ+1) (hw : ∀ ρ, w ρ ≤ max (q ρ) (P.adjust (B ρ) (q ρ)))
    (u : Term n) (hu : u.depth ≤ 1) (hv : ∀ ρ, m ρ ≤ u.eval ρ)
    (limit : ∀ ρ, act (P.formula (B ρ)) (q ρ) =
      act (P.formula (appendTerm (A ρ) (E ρ) (m ρ))) (w ρ))
    (hc : ∀ i j : Amount (n+1), Modest i → (∀ ρ, j ρ ≤ 1) →
      U d (b+2) (P.stmt (fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ+j ρ)) ::
        (P.stmt (fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ))).dual ::
        Γ.map Formula.weaken)) :
    U d (b+3) ((P.stmt A).dual :: P.atIndex B q :: Γ) := by
  apply limit_direct hd hs (by have := r.size; omega) q m w hm (r.adjust B q w hn hb hq hw)
    u hu hv limit
  intro i j hi hj
  exact hc i j (fun ρ x hx => (hi ρ).trans (hq _ _ (fun t => hx t.succ))) hj

end
#print axioms limit_direct
#print axioms intro_reverse
#print axioms limit_copies
end GCut.Syntax.Rise.Uniform
