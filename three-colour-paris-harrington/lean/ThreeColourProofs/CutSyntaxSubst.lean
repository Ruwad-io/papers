import ThreeColourProofs.CutSyntaxBase

/-!
Simultaneous substitution. Under a quantifier the variable 0 is unchanged and the parameters are
reindexed on the tail of the valuation. The computation is done on the outer syntax of formulas.
-/
namespace GCut.Syntax
open DescentPH
variable {n m k j d t l s : ℕ}

def liftEnv (σ : Env k → Env n) (ρ : Env (k+1)) : Env (n+1) :=
  push (ρ 0) (σ (tail ρ))

@[simp] theorem lift_push (σ : Env k → Env n) (ρ : Env k) (i : ℕ) :
    liftEnv σ (push i ρ) = push i (σ ρ) := by simp [liftEnv]

def Formula.reindex : {n k : ℕ} → Formula n → (Env k → Env n) → Formula k
  | _, _, .atom R, σ => .atom (R ∘ σ)
  | _, _, .ex A, σ => .ex (A.reindex (liftEnv σ))
  | _, _, .all A, σ => .all (A.reindex (liftEnv σ))

@[simp] theorem Formula.eval_reindex (A : Formula n) (σ : Env k → Env n) (ρ : Env k) :
    (A.reindex σ).eval ρ = A.eval (σ ρ) := by
  induction A generalizing k with
  | atom R => rfl
  | ex A ih => simp [reindex,eval,ih]
  | all A ih => simp [reindex,eval,ih]

def Formula.subst (A : Formula n) (θ : Fin n → Term k) : Formula k :=
  A.reindex (fun ρ i => (θ i).eval ρ)

@[simp] theorem Formula.eval_subst (A : Formula n) (θ : Fin n → Term k) (ρ : Env k) :
    (A.subst θ).eval ρ = A.eval (fun i => (θ i).eval ρ) := A.eval_reindex _ _

def Formula.weaken (A : Formula n) : Formula (n+1) :=
  A.subst (fun i => .var i.succ)

def Formula.inst (A : Formula (n+1)) (u : Term n) : Formula n :=
  A.subst (Fin.cases u (fun i => .var i))

def Formula.inc (A : Formula (n+1)) : Formula (n+1) :=
  A.subst (Fin.cases (.succ (.var 0)) (fun i => .var i.succ))

@[simp] theorem Formula.eval_weaken (A : Formula n) (ρ : Env n) (i : ℕ) :
    A.weaken.eval (push i ρ) = A.eval ρ := by
  simp [weaken,Term.eval]

@[simp] theorem Formula.eval_inst (A : Formula (n+1)) (u : Term n) (ρ : Env n) :
    (A.inst u).eval ρ = A.eval (push (u.eval ρ) ρ) := by
  rw [inst,eval_subst]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [Term.eval]

@[simp] theorem Formula.eval_inc (A : Formula (n+1)) (ρ : Env n) (i : ℕ) :
    A.inc.eval (push i ρ) = A.eval (push (i+1) ρ) := by
  rw [inc,eval_subst]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [Term.eval]

@[simp] theorem view_weaken (Γ : Seqn n) (ρ : Env n) (i : ℕ) :
    view (Γ.map Formula.weaken) (push i ρ) = view Γ ρ := by
  ext A
  simp [view]

theorem env_step {ρ : Env n} (i : ℕ) (ht : t ≤ m) (hρ : ∀ j, ρ j + t ≤ m) :
    ∀ j, push i ρ j + t ≤ 2*m+i := by
  intro j
  cases j using Fin.cases with
  | zero => rw [push_zero]; omega
  | succ j =>
    rw [push_succ]
    have := hρ j
    omega

#print axioms Formula.eval_subst
#print axioms Formula.eval_inst
#print axioms Formula.eval_inc
#print axioms view_weaken

end GCut.Syntax
