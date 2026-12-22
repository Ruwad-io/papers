import ThreeColourProofs.CutSyntax

/-!
The available universal rules are kept on the right in negated form. Deriving one particular
case from such a rule takes three introductions, whatever the rank and the length of the list.
-/
namespace GCut.Syntax

variable {n d l t m : ℕ} {P : ℕ → Prop} {Q : ℕ → ℕ → Prop} {L : List (ℕ → ℕ → Prop)}

def law (Q : ℕ → ℕ → Prop) : Formula 0 :=
  .all (.ex (.atom (fun ρ => Q (ρ 1) (ρ 0))))

def grant (P : ℕ → Prop) (L : List (ℕ → ℕ → Prop)) : Seqn 0 :=
  sentence P :: L.map (fun Q => (law Q).dual)

def debts (L : List (ℕ → ℕ → Prop)) : Seq :=
  {A | ∃ Q ∈ L, A = .ex (fun x => .all (fun y => .atom (¬ Q x y)))}

@[simp] theorem eval_law (Q : ℕ → ℕ → Prop) (ρ : Env 0) :
    (law Q).eval ρ = .all (fun x => .ex (fun y => .atom (Q x y))) := rfl

theorem view_grant (P : ℕ → Prop) (L : List (ℕ → ℕ → Prop)) (ρ : Env 0) :
    view (grant P L) ρ = insert (stmt P) (debts L) := by
  rw [grant,view_cons,eval_sentence]
  congr 1
  ext A
  simp [view,debts,Form.dual,eq_comm]

theorem Z.grant_eval (p : Z d t l (grant P L)) (hm : 4 ≤ m) (ht : t ≤ m) :
    FinD d m l (insert (stmt P) (debts L)) := by
  have hh := p.eval (fun _ => 0) hm ht (fun i => Fin.elim0 i)
  rwa [view_grant] at hh

def Term.numeral (n : ℕ) : ℕ → Term n
  | 0 => .zero
  | x+1 => .succ (numeral n x)

@[simp] theorem Term.depth_numeral (x : ℕ) : (numeral n x).depth = x := by
  induction x with
  | zero => rfl
  | succ x h => simp [numeral,depth,h]

@[simp] theorem Term.eval_numeral (x : ℕ) (ρ : Env n) : (numeral n x).eval ρ = x := by
  induction x with
  | zero => rfl
  | succ x h => simp [numeral,eval,h]

private def opposed (Q : ℕ → ℕ → Prop) : Formula 1 :=
  .all (.atom (fun ρ => ¬ Q (ρ 1) (ρ 0)))

private theorem opposed_inst (Q : ℕ → ℕ → Prop) (x : ℕ) :
    (opposed Q).inst (.numeral 0 x) = .all (.atom (fun ρ => ¬ Q x (ρ 0))) := by
  change Formula.all (.atom (fun ρ => ¬ Q ((Term.numeral 0 x).eval (tail ρ)) (ρ 0))) = _
  simp

private theorem matching (d x : ℕ) (Q : ℕ → ℕ → Prop) :
    Z d x 1 [.atom (fun ρ : Env 1 => ¬ Q x (ρ 0)), (sentence (Q x)).weaken] := by
  let R : Env 2 → Prop := fun ρ => Q x (ρ 0)
  let A : Formula 1 := (.atom R : Formula 2).inst (.var 0)
  apply Z.ex (A := .atom R) (u := .var 0) (b := 0)
    (Δ := [A,.atom (fun ρ => ¬ Q x (ρ 0))])
  · exact .tail _ (.head _)
  · exact Nat.zero_le _
  · decide
  · intro B hB
    rcases List.mem_cons.mp hB with rfl|hB
    · exact .head _
    · exact .tail _ ((List.mem_singleton.mp hB).symm ▸ List.mem_cons_self ..)
  apply Z.ax
  intro ρ
  by_cases h : Q x (ρ 0)
  · exact ⟨fun σ => Q x (σ 0),.head _,h⟩
  · exact ⟨fun σ => ¬ Q x (σ 0),.tail _ (.head _),h⟩

theorem Z.use_law (d x : ℕ) (h : Q ∈ L) : Z d x 3 (grant (Q x) L) := by
  have hh : Formula.ex (opposed Q) ∈ grant (Q x) L :=
    .tail _ (List.mem_map.mpr ⟨Q,h,rfl⟩)
  apply Z.ex (u := .numeral 0 x) (b := 2)
    (Δ := [.all (.atom (fun ρ => ¬ Q x (ρ 0))),sentence (Q x)]) hh
    (by simp) (by decide)
  · rw [opposed_inst]
    simp [grant,List.cons_subset]
  apply Z.all (A := .atom (fun ρ => ¬ Q x (ρ 0))) (b := 1)
    (.head _) (by decide) _ (matching d x Q)
  simp [List.cons_subset]

#print axioms view_grant
#print axioms Z.grant_eval
#print axioms Z.use_law

end GCut.Syntax
