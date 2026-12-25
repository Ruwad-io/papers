import ThreeColourProofs.CutFiniteBase

/-!
The parameter n is the number of available free variables. Variable 0 is the newest. The only
function symbols are zero and successor. Matrices are predicates on the parameters.
-/
namespace GCut.Syntax
open DescentPH
variable {n m k j d t l s : ℕ}

abbrev Env (n : ℕ) := Fin n → ℕ

def push (i : ℕ) (ρ : Env n) : Env (n+1) := Fin.cases i ρ

def tail (ρ : Env (n+1)) : Env n := fun i => ρ i.succ

@[simp] theorem push_zero (i : ℕ) (ρ : Env n) : push i ρ 0 = i := rfl
@[simp] theorem push_succ (i : ℕ) (ρ : Env n) (j : Fin n) : push i ρ j.succ = ρ j := by
  simp [push]
@[simp] theorem tail_push (i : ℕ) (ρ : Env n) : tail (push i ρ) = ρ := by
  funext j
  exact push_succ _ _ _

inductive Term (n : ℕ)
  | zero
  | var (i : Fin n)
  | succ (u : Term n)

def Term.depth : Term n → ℕ
  | .zero | .var _ => 0
  | .succ u => u.depth+1

def Term.eval (ρ : Env n) : Term n → ℕ
  | .zero => 0
  | .var i => ρ i
  | .succ u => u.eval ρ + 1

theorem Term.eval_bound {u : Term n} {ρ : Env n} (hu : u.depth ≤ t)
    (ht : t ≤ m) (hρ : ∀ i, ρ i + t ≤ m) : u.eval ρ ≤ m := by
  have hh : u.eval ρ + t ≤ m + u.depth := by
    induction u with
    | zero => simp [eval,depth,ht]
    | var i => simpa [eval,depth] using hρ i
    | succ u ih =>
      rw [eval,depth]
      rw [depth] at hu
      have := ih (by omega)
      omega
  omega

inductive Formula : ℕ → Type
  | atom {n : ℕ} (R : Env n → Prop) : Formula n
  | ex {n : ℕ} (A : Formula (n+1)) : Formula n
  | all {n : ℕ} (A : Formula (n+1)) : Formula n

abbrev Seqn (n : ℕ) := List (Formula n)

def Formula.dual : {n : ℕ} → Formula n → Formula n
  | _, .atom R => .atom (fun ρ => ¬R ρ)
  | _, .ex A => .all A.dual
  | _, .all A => .ex A.dual

@[simp] theorem Formula.dual_dual (A : Formula n) : A.dual.dual = A := by
  induction A with
  | atom R => simp [dual]
  | ex A ih => simp [dual,ih]
  | all A ih => simp [dual,ih]

def Formula.eval : {n : ℕ} → Formula n → Env n → Form
  | _, .atom R, ρ => .atom (R ρ)
  | _, .ex A, ρ => .ex (fun i => A.eval (push i ρ))
  | _, .all A, ρ => .all (fun i => A.eval (push i ρ))

@[simp] theorem Formula.eval_dual (A : Formula n) (ρ : Env n) :
    A.dual.eval ρ = (A.eval ρ).dual := by
  induction A with
  | atom R => rfl
  | ex A ih => simp [dual,eval,Form.dual,ih]
  | all A ih => simp [dual,eval,Form.dual,ih]

inductive Positive : {n : ℕ} → ℕ → Formula n → Prop
  | atom {n : ℕ} (R : Env n → Prop) : Positive 0 (.atom R)
  | ex {n s : ℕ} {A : Formula (n+1)} (h : Positive s A.dual) : Positive (s+1) (.ex A)

theorem Positive.eval {A : Formula n} (h : Positive s A) (ρ : Env n) :
    Pos s (A.eval ρ) := by
  induction h with
  | atom R => exact .atom _
  | ex h ih =>
    rw [Formula.eval]
    exact .ex (fun i => by simpa using ih (push i ρ))

def view (Γ : Seqn n) (ρ : Env n) : Seq :=
  {A | ∃ B ∈ Γ, B.eval ρ = A}

theorem view_mono {Γ Δ : Seqn n} (h : Γ ⊆ Δ) (ρ : Env n) : view Γ ρ ⊆ view Δ ρ := by
  rintro A ⟨B,hB,e⟩
  exact ⟨B,h hB,e⟩

theorem mem_view {Γ : Seqn n} {B : Formula n} (h : B ∈ Γ) (ρ : Env n) :
    B.eval ρ ∈ view Γ ρ := ⟨B,h,rfl⟩

@[simp] theorem view_cons (A : Formula n) (Γ : Seqn n) (ρ : Env n) :
    view (A :: Γ) ρ = insert (A.eval ρ) (view Γ ρ) := by
  ext B
  simp [view,eq_comm,or_and_right,exists_or]

#print axioms Term.eval_bound
#print axioms Formula.eval_dual
#print axioms Positive.eval

end GCut.Syntax
