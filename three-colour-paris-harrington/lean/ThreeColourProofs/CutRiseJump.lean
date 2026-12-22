import ThreeColourProofs.CutRiseProfile

/-! Introduction and elimination of the Gentzen operation. -/
namespace GCut.Syntax.Rise.Profile
open DescentPH
noncomputable section
variable {d n h k s : ℕ}

def stmt (P : Profile h k s) (A : Env n → family h k) :=
  game (s+1) (fun ρ => P.formula (A ρ))

def atIndex (P : Profile h k s) (A : Env n → family h k) (v : Amount n) :=
  (game s (fun ρ => act (P.formula (A ρ)) (v ρ))).dual

@[simp] theorem stmt_weaken (P : Profile h k s) (A : Env n → family h k) :
    (P.stmt A).weaken = P.stmt (fun ρ => A (tail ρ)) := game_weaken _ _

theorem stmt_intro {P : Profile h k s} {A : Env n → family h k} {Γ : Seqn n}
    (p : Pr d (P.atIndex (fun ρ => A (tail ρ)) (fun ρ => ρ 0) :: Γ.map Formula.weaken)) :
    Pr d (P.stmt A :: Γ) :=
  Pr.game_intro (G := fun ρ => P.formula (A ρ)) p

theorem stmt_apply (P : Profile h k s) (hd : 2 ≤ d) (A : Env n → family h k)
    {v : Amount n} (hv : Small v) : Pr d [(P.stmt A).dual,P.atIndex A v] :=
  game_apply hd _ hv

theorem atIndex_of_stmt {P : Profile h k s} {A B : Env n → family h k} {v : Amount n}
    (hd : 2 ≤ d) (hs : s+1 ≤ d) (hv : Small v)
    (p : Pr d [P.stmt B,(P.stmt A).dual]) :
    Pr d [(P.stmt A).dual,P.atIndex B v] := by
  apply game_cut hs (fun ρ => P.formula (B ρ)) _ _ p (P.stmt_apply hd B hv) <;>
    simp [stmt,List.cons_subset]

variable {P : Profile (h+1) k s} {A : Env n → family (h+1) k}
    {E : Env n → family h k} {Γ : Seqn n}

def origin (E : Env n → family h k) (ρ : Env (n+1)) :=
  selectPrefix (E (tail ρ)) (Nat.unpair (ρ 0)).1

def query (ρ : Env (n+1)) := (Nat.unpair (ρ 0)).2

theorem bound_origin (E : Env n → family h k) : OrdBound (origin E) :=
  (Small.proj 0).left.mono (fun _ => select_norm _ _)

theorem bound_query : Small (query (n := n)) := (Small.proj 0).right

theorem jump_intro (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (p : Pr d ((P.stmt (origin E)).dual ::
      P.atIndex (fun ρ => appendTerm (origin E ρ) (E (tail ρ)) 1) query ::
      Γ.map Formula.weaken)) : Pr d (P.jump.stmt E :: Γ) := by
  let X := fun ρ => P.formula (origin E ρ)
  let Y := fun ρ => act (P.formula (appendTerm (origin E ρ) (E (tail ρ)) 1)) (query ρ)
  apply stmt_intro
  apply Pr.meet_no X (fun ρ => pad (Y ρ)) hd hs
  have hh := (pad_same (d := d) Y).2
  apply game_cut (show s ≤ d by omega) Y _ _ hh p
  · simp [List.cons_subset]
  · change (game (s+1) X).dual :: (game s Y).dual :: Γ.map Formula.weaken ⊆ _
    simp [List.cons_subset]
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _
      (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem jump_use (P : Profile (h+1) k s) (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (ha : OrdBound A) (hh : ∀ ρ, high (A ρ) (E ρ)) :
    Pr d [P.stmt (fun ρ => appendTerm (A ρ) (E ρ) 1),(P.stmt A).dual,(P.jump.stmt E).dual] := by
  apply stmt_intro
  rw [List.map_cons,List.map_cons,List.map_nil,weaken_dual,weaken_dual,stmt_weaken,stmt_weaken]
  let X := fun ρ => P.formula (A (tail ρ))
  let Y := fun ρ => act (P.formula (appendTerm (A (tail ρ)) (E (tail ρ)) 1)) (ρ 0)
  let F := fun ρ => P.jump.formula (E (tail ρ))
  let z : Amount (n+1) := fun ρ => Nat.pair (put (A (tail ρ))) (ρ 0)
  have hz : Small z := ha.put.shift.pair (Small.proj 0)
  have eq : (fun ρ => act (F ρ) (z ρ)) = (fun ρ => meet (X ρ) (pad (Y ρ))) := by
    funext ρ
    simp only [F,z,jump,jumpForm,act,Nat.unpair_pair,select_put (hh _)]
    rfl
  have hm : Pr d [game (s+1) (fun ρ => act (F ρ) (z ρ)),(game (s+1) X).dual,
      (game s Y).dual] := by
    rw [eq]
    apply Pr.meet_intro X (fun ρ => pad (Y ρ)) hd hs
    · apply Pr.side _ (game_id X)
      simp [List.cons_subset]
    · apply Pr.side _ (pad_same Y).1
      simp [List.cons_subset]
  have hp := Pr.choose_small (G := F) hd hs hz hm
  change Pr d [(game s Y).dual,(game (s+1) X).dual,(game (s+2) F).dual]
  apply Pr.side _ hp
  simp [List.cons_subset]

end
#print axioms jump_intro
#print axioms jump_use
end GCut.Syntax.Rise.Profile
