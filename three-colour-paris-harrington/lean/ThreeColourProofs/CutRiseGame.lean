import ThreeColourProofs.CutRiseExact

/-!
Strictly alternating Π formulas, represented by their curried matrices. The sign is reversed
after each parameter. Operations on matrices can be defined by recursion on the rank.
-/
namespace GCut.Syntax.Rise
open scoped Classical
variable {d n k s : ℕ}

def Play : ℕ → Type
  | 0 => Prop
  | s+1 => ℕ → Play s

def act {s : ℕ} (a : Play (s+1)) : ℕ → Play s := a

def game : (s : ℕ) → {n : ℕ} → (Env n → Play s) → Formula n
  | 0, _, P => .atom P
  | s+1, _, P => .all (game s (fun ρ => act (P (tail ρ)) (ρ 0))).dual

variable {P Q : Env n → Play s} {R : Env n → Prop}

theorem game_pos (s : ℕ) (P : Env n → Play s) : Positive s (game s P).dual := by
  induction s generalizing n with
  | zero => exact .atom _
  | succ s ih =>
    rw [game,Formula.dual,Formula.dual_dual]
    exact .ex (ih _)

@[simp] theorem game_no (P : Env n → Play (s+1)) :
    (game (s+1) P).dual = .ex (game s (fun ρ => act (P (tail ρ)) (ρ 0))) := by
  rw [game,Formula.dual,Formula.dual_dual]

@[simp] theorem game_reindex (s : ℕ) (P : Env n → Play s) (σ : Env k → Env n) :
    (game s P).reindex σ = game s (fun ρ => P (σ ρ)) := by
  induction s generalizing n k with
  | zero => rfl
  | succ s ih =>
    rw [game,Formula.reindex,dual_reindex,ih,game]
    simp only [tail_lift,zero_lift]

@[simp] theorem game_weaken (s : ℕ) (P : Env n → Play s) :
    (game s P).weaken = game s (fun ρ => P (tail ρ)) := game_reindex s P tail

@[simp] theorem game_inst (s : ℕ) (P : Env (n+1) → Play s) (v : Term n) :
    (game s P).inst v = game s (fun ρ => P (push (v.eval ρ) ρ)) := by
  rw [inst_reindex,game_reindex]

@[simp] theorem game_inc (s : ℕ) (P : Env (n+1) → Play s) :
    (game s P).inc = game s (fun ρ => P (push (ρ 0+1) (tail ρ))) := by
  rw [inc_reindex,game_reindex]

theorem Pr.game_intro {G : Env n → Play (s+1)} {Γ : Seqn n}
    (p : Pr d ((game s (fun ρ => act (G (tail ρ)) (ρ 0))).dual :: Γ.map Formula.weaken)) :
    Pr d (game (s+1) G :: Γ) := by
  rw [game]
  apply Pr.all (.head _) _ p
  apply List.cons_subset_cons
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem Pr.game_choose {G : Env n → Play (s+1)} {Γ : Seqn n} (u : Term n)
    (p : Pr d (game s (fun ρ => act (G ρ) (u.eval ρ)) :: Γ)) :
    Pr d ((game (s+1) G).dual :: Γ) := by
  rw [game_no]
  apply Pr.ex u (.head _) _ p
  rw [game_inst]
  simp only [push_zero,tail_push]
  apply List.cons_subset_cons
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem game_guard (h : ∀ ρ, ¬ R ρ → P ρ = Q ρ) :
    Pr d [game s P,(game s Q).dual,.atom R] := by
  induction s generalizing n with
  | zero =>
    change Pr d [.atom P,.atom (fun ρ => ¬ (Q ρ : Prop)),.atom R]
    apply Pr.ax
    intro ρ
    by_cases hr : R ρ
    · exact ⟨_,.tail _ (.tail _ (.head _)),hr⟩
    rcases Classical.em (P ρ) with hp|hp
    · exact ⟨_,.head _,hp⟩
    · exact ⟨_,.tail _ (.head _),by rwa [← h ρ hr]⟩
  | succ s ih =>
    apply Pr.game_intro
    rw [List.map_cons,weaken_dual,game_weaken,List.map_cons,List.map_nil,weaken_reindex,
      Formula.reindex]
    have hi : Pr d [game s (fun ρ => act (Q (tail ρ)) (ρ 0)),
        (game s (fun ρ => act (P (tail ρ)) (ρ 0))).dual,.atom (R ∘ tail)] := by
      apply ih
      intro ρ hr
      rw [h _ hr]
    have hh := Pr.game_choose (G := fun ρ => Q (tail ρ)) (.var 0) hi
    apply Pr.side _ hh
    simp [List.cons_subset]

theorem game_id (P : Env n → Play s) : Pr d [game s P,(game s P).dual] := by
  induction s generalizing n with
  | zero =>
    change Pr d [.atom P,.atom (fun ρ => ¬ (P ρ : Prop))]
    apply Pr.ax
    intro ρ
    rcases Classical.em (P ρ) with h|h
    · exact ⟨_,.head _,h⟩
    · exact ⟨_,.tail _ (.head _),h⟩
  | succ s ih =>
    apply Pr.game_intro
    rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
    exact swap (Pr.game_choose (.var 0) (ih _))

theorem game_cut (hs : s ≤ d) {Γ Δ Λ : Seqn n} (P : Env n → Play s)
    (il : Δ ⊆ game s P :: Γ) (ir : Λ ⊆ (game s P).dual :: Γ)
    (pl : Pr d Δ) (pr : Pr d Λ) : Pr d Γ := by
  apply Pr.cut hs (game_pos s P) ir _ pr pl
  rwa [Formula.dual_dual]

#print axioms game_guard
#print axioms game_id
#print axioms game_cut
end GCut.Syntax.Rise
