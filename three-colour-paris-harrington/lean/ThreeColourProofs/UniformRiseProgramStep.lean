import ThreeColourProofs.UniformRiseProgramJump

/-!
The useful variables at this point are the positions 0 and 2. The bound on i is the previous
challenge, even if the ordinal prefix depends on all older challenges.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n k s b N : ℕ} {P : Profile 2 (k+1) s}

theorem program_successor (hP : Contractive P) (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (hl : LocalCost d b) (hb : 3*s+6 ≤ b) : Succ (program P hP) d (b+25) N := by
  intro n _ E _
  let G := fun ρ => plus (E ρ) 1
  let A := root G
  let B := fun ρ => appendTerm (A ρ) (G (tail ρ)) 1
  let T := fun ρ => E (tail ρ)
  have hi (ρ : Env (n+1)) : high (A ρ) (G (tail ρ)) := decode_high _ _
  have lim (ρ : Env (n+1)) : step (B ρ) (P.index (query ρ)) =
      some (appendTerm (A ρ) (T ρ) (P.index (query ρ)+1),false) := by
    unfold B
    rw [step_app (hi ρ)]
    unfold G plus
    rw [successor_step,advance]
    rfl
  have hw : U d b [need (fun ρ => P.adjust (B ρ) (query ρ))] :=
    hl.one (fun _ => (hP _ _).trans ((Nat.unpair_right_le _).trans (localMax_ge _)))
  apply program_intro hP hd hs (hl.raise (show b ≤ b+16 by omega)) (by omega)
  rw [List.map_cons,List.map_nil,weaken_dual,stmt_weaken]
  apply limit_direct (A := A) (B := B) (E := T) hd hs (b := b+13) (by omega)
    query (fun ρ => P.index (query ρ)+1) (fun ρ => P.adjust (B ρ) (query ρ))
    (fun _ => Nat.succ_le_succ (P.le _)) (U.up hw (by omega))
    (.succ (.var 0)) (by simp [Term.depth])
    (fun _ => Nat.succ_le_succ ((P.le _).trans (Nat.unpair_right_le _)))
    (fun ρ => P.limit _ (lim ρ))
  intro i j hi' hj
  let C := fun ρ => appendTerm (A (tail ρ)) (T (tail ρ)) (i ρ)
  let z : Amount (n+2) := fun ρ => addCode (Nat.unpair (tail ρ 0)).1 (i ρ)
  have hc : ∀ ρ, decode (T (tail ρ)) (z ρ) = C ρ := fun _ => decode_add _ _ _
  have hz : U d b [need (fun ρ => Nat.pair (z (tail ρ)) (ρ 0))] := by
    apply hl 0 (Fin.succ (Fin.succ (0 : Fin (n+1))))
    intro ρ
    apply pair_le _ (le_max_left ..)
    apply addCode_mono
    · exact (Nat.unpair_left_le (tail (tail ρ) 0)).trans (le_max_right ..)
    · exact (hi' (tail ρ)).trans ((Nat.unpair_right_le _).trans (le_max_right ..))
  have hh := program_use (E := fun ρ => T (tail ρ)) hP hd hs hb z hz hc
  rw [List.map_cons,List.map_nil,weaken_dual,stmt_weaken]
  simp only [append_add _ _ (i _) (j _)]
  exact optional hs (by omega) j hj hh

end
#print axioms program_successor
end GCut.Syntax.Rise.Uniform
