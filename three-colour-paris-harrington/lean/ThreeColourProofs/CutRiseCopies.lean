import ThreeColourProofs.CutRiseJump

/-!
Repeated use of a Π law under the same side assumptions. At the limit
the first move q requests index k≤q and hence k+1 copies of the smaller
monomial. We run the reversed induction to an available term ≥k+1.
At indices beyond the requested length, the step is identity.
-/
namespace GCut.Syntax.Rise.Profile
open DescentPH
noncomputable section
variable {d n h k s : ℕ} {P : Profile (h+1) k s} {Γ : Seqn n}
    {A B : Env n → family (h+1) k} {E : Env n → family h k} {q : Amount n}

theorem reverse_side {A : Formula (n+1)} {X : Formula n} (u : Term n)
    (hs : s ≤ d) (hp : Positive s A.dual)
    (base : Pr d [(A.inst .zero).dual,X])
    (step : Pr d (A :: A.inc.dual :: Γ.map Formula.weaken)) :
    Pr d ((A.inst u).dual :: X :: Γ) := by
  apply Pr.ind u hs hp _ _ _ base step
  · rw [inst_dual]
    exact .head _
  · simp [List.cons_subset]
  · rw [Formula.dual_dual,inc_dual]
    apply List.cons_subset_cons
    apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))

def nextCopy (P : Profile (h+1) k s) (A : Env n → family (h+1) k)
    (E : Env n → family h k) (q : Amount n) (ρ : Env (n+1)) :=
  appendTerm (A (tail ρ)) (E (tail ρ)) (P.index (q (tail ρ)) + 1 - ρ 0)

def Copies (P : Profile (h+1) k s) (d : ℕ) (A : Env n → family (h+1) k)
    (E : Env n → family h k) (Γ : Seqn n) : Prop :=
  ∀ i : Amount (n+1), Small i →
    Pr d (P.stmt (fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ+1)) ::
      (P.stmt (fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ))).dual ::
      Γ.map Formula.weaken)

theorem copy_step (hs : s+1 ≤ d) (hq : Small q) (hc : Copies P d A E Γ) :
    Pr d (P.stmt (nextCopy P A E q) :: (P.stmt (nextCopy P A E q)).inc.dual ::
      Γ.map Formula.weaken) := by
  let i : Amount (n+1) := fun ρ => P.index (q (tail ρ)) - ρ 0
  have hi : Small i := hq.shift.mono (fun ρ => (Nat.sub_le ..).trans (P.le _))
  let C := fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ)
  let D := fun ρ => appendTerm (A (tail ρ)) (E (tail ρ)) (i ρ+1)
  have he : (P.stmt (nextCopy P A E q)).inc = P.stmt C := by
    unfold stmt
    rw [game_inc]
    simp [C,nextCopy,i]
  rw [he]
  apply Pr.cases_on (P := fun ρ => P.formula (D ρ)) (Q := fun ρ => P.formula (C ρ))
    hs (fun ρ => P.index (q (tail ρ)) < ρ 0)
  · intro ρ hl
    have hh : P.index (q (tail ρ)) + 1 - ρ 0 = i ρ + 1 := by unfold i; omega
    simp only [nextCopy,D,hh]
  · intro ρ hr
    have hh : P.index (q (tail ρ)) + 1 - ρ 0 = i ρ := by unfold i; omega
    simp only [nextCopy,C,hh]
  · exact hc i hi
  · apply Pr.side _ (game_id (fun ρ => P.formula (C ρ)))
    simp [stmt,List.cons_subset]

theorem limit_copies (hd : 2 ≤ d) (hs : s+1 ≤ d) (hq : Small q) (hb : OrdBound B)
    (u : Term n) (hu : ∀ ρ, P.index (q ρ)+1 ≤ u.eval ρ)
    (limit : ∀ ρ, step (B ρ) (P.index (q ρ)) =
      some (appendTerm (A ρ) (E ρ) (P.index (q ρ)+1),false))
    (hc : Copies P d A E Γ) :
    Pr d ((P.stmt A).dual :: P.atIndex B q :: Γ) := by
  let C := nextCopy P A E q
  have he (v : Term n) : (P.stmt C).inst v =
      P.stmt (fun ρ => appendTerm (A ρ) (E ρ) (P.index (q ρ)+1-v.eval ρ)) := by
    unfold stmt C
    rw [game_inst]
    simp [nextCopy]
  have hu' : (P.stmt C).inst u = P.stmt A := by
    rw [he]
    simp only [Nat.sub_eq_zero_of_le (hu _),append_zero]
  have z : Pr d [((P.stmt C).inst .zero).dual,P.atIndex B q] := by
    let D := fun ρ => appendTerm (A ρ) (E ρ) (P.index (q ρ)+1)
    have ht : P.atIndex B q = P.atIndex D (fun ρ => P.adjust (B ρ) (q ρ)) := by
      unfold atIndex
      congr 2
      funext ρ
      exact P.limit _ (limit ρ)
    rw [he,ht]
    simp only [Term.eval,Nat.sub_zero]
    exact P.stmt_apply hd D (P.bound hb hq)
  rw [← hu']
  exact reverse_side u hs (game_pos _ _) z (copy_step hs hq hc)

end
#print axioms copy_step
#print axioms limit_copies
end GCut.Syntax.Rise.Profile
