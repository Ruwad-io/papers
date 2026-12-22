import ThreeColourProofs.UniformRiseCopies

/-!
The passage to the successor at the next profile costs at most 25 units of height, whatever the
base.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n h k s b N : ℕ}

theorem optional {P : Profile (h+1) (k+1) s} {A : Env n → family (h+1) (k+1)}
    {E : Env n → family h (k+1)} {Γ : Seqn n}
    (hs : s+1 ≤ d) (hb : 3*(s+1)+1 ≤ b) (j : Amount n) (hj : ∀ ρ, j ρ ≤ 1)
    (p : U d b (P.stmt (fun ρ => appendTerm (A ρ) (E ρ) 1) :: (P.stmt A).dual :: Γ)) :
    U d (b+2) (P.stmt (fun ρ => appendTerm (A ρ) (E ρ) (j ρ)) :: (P.stmt A).dual :: Γ) := by
  apply U.cases_on (P := fun ρ => P.formula (appendTerm (A ρ) (E ρ) 1))
    (Q := fun ρ => P.formula (A ρ)) hs (by omega) (fun ρ => j ρ = 0)
  · intro ρ hρ
    simp only [show j ρ = 1 by have := hj ρ; omega]
  · intro ρ hρ
    simp only [hρ,append_zero]
  · exact p
  · refine U.up (U.side ?_ (game_id (fun ρ => P.formula (A ρ)))) (by omega)
    simp [Profile.stmt,List.cons_subset]

theorem append_add (a : family (h+1) k) (e : family h k) (i j : ℕ) :
    appendTerm a e (i+j) = appendTerm (appendTerm a e i) e j := by
  apply coeff_inj
  simp [add_assoc]

def Succ (P : Profile (h+1) (k+1) s) (d b N : ℕ) :=
  ∀ {n}, n+3 ≤ N → ∀ A : Env n → family (h+1) (k+1), Fits A entry →
    U d b [P.stmt (fun ρ => appendTerm (A ρ) (nilCNF h (k+1)) 1),(P.stmt A).dual]

theorem le_entry (x : ℕ) : x ≤ entry x :=
  (Nat.le_succ x).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem origin_le (E : Env n → family h (k+1)) (ρ : Env (n+1)) (x : ℕ)
    (hρ : Room k ρ x) : norm (origin E ρ) ≤ x :=
  (select_norm _ _).trans ((Nat.unpair_left_le _).trans (hρ.2 0))

theorem jump_zero {P : Profile (h+1) (k+1) s} (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (r : Ready P d b N) (hp : Succ P d b N) (hn : n+4 ≤ N) :
    U d (b+12) [P.jump.stmt (fun _ : Env n => nilCNF h (k+1))] := by
  have hb := r.size
  apply jump_intro hd hs (r.raise (show b ≤ b+3 by omega)) (by omega)
  rw [List.map_nil]
  apply atIndex_of_stmt hd hs (by omega)
  · refine U.up (need_of_term (.var 0) (by simp [Term.depth]) ?_) (by omega)
    intro ρ
    exact Nat.unpair_right_le _
  · exact hp hn _ (fun ρ x hρ => (origin_le _ ρ x hρ).trans (le_entry x))

theorem jump_successor {P : Profile (h+2) (k+1) s} (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (r : Ready P d b N) : Succ P.jump d (b+25) N := by
  intro n hn E he
  let G := fun ρ => appendTerm (E ρ) (nilCNF h (k+1)) 1
  let A := origin G
  let B := fun ρ => appendTerm (A ρ) (G (tail ρ)) 1
  let T := fun ρ => E (tail ρ)
  have hz : norm (nilCNF h (k+1)) = 0 := by
    cases h with
    | zero => rfl
    | succ h => simp
  have hb : Fits B spare := by
    intro ρ x hρ
    have := he _ _ hρ.tail
    have ha := origin_le G _ _ hρ
    have hg : norm (G (tail ρ)) ≤ entry x + 2 :=
      (append_le _ _ _).trans (by omega)
    exact (append_le _ _ _).trans (by unfold spare A; omega)
  have hi (ρ : Env (n+1)) : high (A ρ) (G (tail ρ)) := select_high _ _
  have lt (ρ : Env (n+1)) : T ρ < G (tail ρ) := drop_last _ _
  have lim (ρ : Env (n+1)) : step (B ρ) (P.index (query ρ)) =
      some (appendTerm (A ρ) (T ρ) (P.index (query ρ)+1),false) := by
    unfold B
    rw [step_app (hi ρ)]
    unfold G
    rw [successor_step,advance]
    rfl
  apply jump_intro hd hs (r.raise (show b ≤ b+16 by omega)) (by omega)
  rw [List.map_cons,List.map_nil,weaken_dual,stmt_weaken]
  apply limit_copies (A := A) (B := B) (E := T) hd hs (r.raise (show b ≤ b+13 by omega))
    query (fun ρ => P.index (query ρ)+1) (fun ρ => P.adjust (B ρ) (query ρ)) (by omega)
    (fun _ _ hρ => (Nat.unpair_right_le _).trans (hρ 0)) hb
    (fun _ => Nat.succ_le_succ (P.le _)) (fun _ => le_max_right ..)
    (.succ (.var 0)) (by simp [Term.depth])
    (fun _ => Nat.succ_le_succ ((P.le _).trans (Nat.unpair_right_le _)))
    (fun ρ => P.limit _ (lim ρ))
  intro i j hi' hj
  let C := fun ρ => appendTerm (A (tail ρ)) (T (tail ρ)) (i ρ)
  have hc : Fits C spare := by
    intro ρ x hρ
    have := he _ _ hρ.tail.tail
    have ha := origin_le G _ _ hρ.tail
    have hu := hi' ρ x hρ.2
    exact (append_le _ _ _).trans (by unfold spare A T; omega)
  have hu : ∀ ρ, high (C ρ) (T (tail ρ)) :=
    fun ρ => ((hi (tail ρ)).lower (lt (tail ρ))).append (i ρ)
  have hh := jump_use P hd hs r hn hc hu
  rw [List.map_cons,List.map_nil,weaken_dual,stmt_weaken]
  simp only [append_add _ _ (i _) (j _)]
  exact optional hs (by have := r.size; omega) j hj hh

end
#print axioms optional
#print axioms jump_zero
#print axioms jump_successor
end GCut.Syntax.Rise.Uniform
