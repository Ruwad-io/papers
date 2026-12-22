import ThreeColourProofs.CutRiseCopies

/-!
The jump turns the rule at a successor into another rule at a successor, with one more
quantifier in the active law.
-/
namespace GCut.Syntax.Rise.Profile
open DescentPH
noncomputable section
variable {d n h k s : ℕ}

def Successor (P : Profile (h+1) k s) (d : ℕ) : Prop :=
  ∀ n (A : Env n → family (h+1) k), OrdBound A →
    Pr d [P.stmt (fun ρ => appendTerm (A ρ) (nilCNF h k) 1),(P.stmt A).dual]

def Power (P : Profile (h+1) k s) (d : ℕ) (e : family h k) : Prop :=
  ∀ n (A : Env n → family (h+1) k), OrdBound A → (∀ ρ, high (A ρ) e) →
    Pr d [P.stmt (fun ρ => appendTerm (A ρ) e 1),(P.stmt A).dual]

theorem successor_step (a : family (h+1) k) (x : ℕ) :
    step (appendTerm a (nilCNF h k) 1) x = some (a,true) := by
  have hh : high a (nilCNF h k) :=
    fun i hi => False.elim ((nil_le i).not_gt hi)
  rw [step_app hh,nil_step,advance]

theorem jump_zero {P : Profile (h+1) k s} (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (hp : Successor P d) (n : ℕ) :
    Pr d [P.jump.stmt (fun _ : Env n => nilCNF h k)] := by
  apply jump_intro hd hs
  rw [List.map_nil]
  exact atIndex_of_stmt hd hs bound_query (hp _ _ (bound_origin _))

theorem jump_successor {P : Profile (h+2) k s} (hd : 2 ≤ d) (hs : s+1 ≤ d) :
    Successor P.jump d := by
  intro n E he
  let G := fun ρ => appendTerm (E ρ) (nilCNF h k) 1
  let A := origin G
  let B := fun ρ => appendTerm (A ρ) (G (tail ρ)) 1
  let T := fun ρ => E (tail ρ)
  have hg : OrdBound G := bound_append he (Small.const _) (Small.const _)
  have ha : OrdBound A := bound_origin G
  have hb : OrdBound B := bound_append ha hg.shift (Small.const _)
  have hi (ρ : Env (n+1)) : high (A ρ) (G (tail ρ)) := select_high _ _
  have lt (ρ : Env (n+1)) : T ρ < G (tail ρ) := drop_last _ _
  have lim (ρ : Env (n+1)) : step (B ρ) (P.index (query ρ)) =
      some (appendTerm (A ρ) (T ρ) (P.index (query ρ)+1),false) := by
    unfold B
    rw [step_app (hi ρ)]
    unfold G
    rw [successor_step,advance]
    rfl
  apply jump_intro hd hs
  rw [List.map_cons,List.map_nil,weaken_dual,stmt_weaken]
  apply limit_copies (A := A) (B := B) (E := T) hd hs bound_query hb
    (.succ (.var 0)) (fun ρ => Nat.succ_le_succ ((P.le _).trans (Nat.unpair_right_le _))) lim
  intro i hi'
  let C := fun ρ => appendTerm (A (tail ρ)) (T (tail ρ)) (i ρ)
  have hc : OrdBound C := bound_append ha.shift he.shift.shift hi'
  have hu : ∀ ρ, high (C ρ) (T (tail ρ)) :=
    fun ρ => ((hi (tail ρ)).lower (lt (tail ρ))).append (i ρ)
  have hh := P.jump_use hd hs hc hu
  rw [List.map_cons,List.map_nil,weaken_dual,stmt_weaken]
  simp only [append_succ _ _ (i _)]
  exact hh

theorem finite_succ {P : Profile (h+1) k s} {e f : family h k}
    (hd : 2 ≤ d) (hs : s+1 ≤ d) (he : ∀ x, step e x = some (f,true))
    (hf : Power P d f) : Power P d e := by
  intro n A ha hh
  let B := fun ρ => appendTerm (A (tail ρ)) e 1
  have hb : OrdBound B := bound_append ha.shift (Small.const _) (Small.const _)
  let D := fun ρ => A (tail ρ)
  let T := fun _ : Env (n+1) => f
  let q : Amount (n+1) := fun ρ => ρ 0
  have lim (ρ : Env (n+1)) : step (B ρ) (P.index (q ρ)) =
      some (appendTerm (D ρ) (T ρ) (P.index (q ρ)+1),false) := by
    unfold B
    rw [step_app (hh _),he,advance]
    rfl
  apply stmt_intro
  rw [List.map_cons,List.map_nil,weaken_dual,stmt_weaken]
  apply swap
  apply limit_copies (A := D) (B := B) (E := T) hd hs (Small.proj 0) hb
    (.succ (.var 0)) (fun ρ => Nat.succ_le_succ (P.le _)) lim
  intro i hi
  let C := fun ρ => appendTerm (D (tail ρ)) f (i ρ)
  have hc : OrdBound C := bound_append ha.shift.shift (Small.const _) hi
  have hu (ρ) : high (C ρ) f := ((hh (tail (tail ρ))).lower (step_lt (he 0))).append (i ρ)
  simp only [append_succ _ _ (i _),List.map_nil]
  exact hf _ C hc hu

theorem finite_power {P : Profile 1 k s}
    (hd : 2 ≤ d) (hs : s+1 ≤ d) (hp : Successor P d) (a : family 0 k) :
    Power P d a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : 0 < bottom a
    · let b : family 0 k := (⟨bottom a-1,by
        have : bottom a < max k 1 := (a : Fin (max k 1)).isLt
        omega⟩ : Fin (max k 1))
      have he (x : ℕ) : step a x = some (b,true) := by rw [step,ite_eq_left h]
      exact finite_succ hd hs he (ih b (step_lt (he 0)))
    · have eq : a = nilCNF 0 k := bottom_inj (show bottom a = 0 by omega)
      rw [eq]
      exact fun _ _ h _ => hp _ _ h

end
#print axioms jump_zero
#print axioms jump_successor
#print axioms finite_power
end GCut.Syntax.Rise.Profile
