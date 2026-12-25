import ThreeColourProofs.CutSyntaxSubst

/-!
The rules reproduce the premises by inclusion of Freund's Definition 1.1 on normalized sequents.
The induction step and the universal premise are each a single proof with one more parameter.
The budget t concerns only the terms of the rules ∃ and Ind.
-/
namespace GCut.Syntax
open DescentPH
variable {n m k j d t l s : ℕ}

inductive Z (d t : ℕ) : {n : ℕ} → ℕ → Seqn n → Prop
  | ax {n l : ℕ} {Γ : Seqn n}
      (ha : ∀ ρ : Env n, ∃ R : Env n → Prop, Formula.atom R ∈ Γ ∧ R ρ) :
      Z d t l Γ
  | rep {n l b : ℕ} {Γ Δ : Seqn n}
      (hb : b < l) (hs : Δ ⊆ Γ) (p : Z d t b Δ) : Z d t l Γ
  | ex {n l b : ℕ} {Γ Δ : Seqn n} {A : Formula (n+1)} {u : Term n}
      (he : Formula.ex A ∈ Γ) (hu : u.depth ≤ t)
      (hb : b < l) (hs : Δ ⊆ A.inst u :: Γ) (p : Z d t b Δ) : Z d t l Γ
  | all {n l b : ℕ} {Γ : Seqn n} {Δ : Seqn (n+1)} {A : Formula (n+1)}
      (he : Formula.all A ∈ Γ) (hb : b < l)
      (hs : Δ ⊆ A :: Γ.map Formula.weaken) (p : Z d t b Δ) : Z d t l Γ
  | cut {n l b c s : ℕ} {Γ Δ Λ : Seqn n} {A : Formula n}
      (hs : s ≤ d) (hp : Positive s A)
      (hb : b < l) (hc : c < l) (hΔ : Δ ⊆ A :: Γ) (hΛ : Λ ⊆ A.dual :: Γ)
      (pl : Z d t b Δ) (pr : Z d t c Λ) : Z d t l Γ
  | ind {n l b c s : ℕ} {Γ Δ : Seqn n} {Λ : Seqn (n+1)}
      {A : Formula (n+1)} {u : Term n}
      (hs : s ≤ d) (hp : Positive s A) (hu : u.depth ≤ t) (he : A.inst u ∈ Γ)
      (hb : b < l) (hc : c < l)
      (hΔ : Δ ⊆ A.inst .zero :: Γ) (hΛ : Λ ⊆ A.dual :: A.inc :: Γ.map Formula.weaken)
      (base : Z d t b Δ) (step : Z d t c Λ) : Z d t l Γ

def sentence (P : ℕ → Prop) : Formula 0 := .ex (.atom (fun ρ => P (ρ 0)))

def stmt (P : ℕ → Prop) : Form := .ex (fun i => .atom (P i))

def goals (P : ℕ → Prop) (L : List (ℕ → Prop)) : Seqn 0 :=
  sentence P :: L.map sentence

def sides (L : List (ℕ → Prop)) : Seq := {A | ∃ Q ∈ L, stmt Q = A}

@[simp] theorem eval_sentence (P : ℕ → Prop) (ρ : Env 0) :
    (sentence P).eval ρ = stmt P := rfl

theorem view_goals (P : ℕ → Prop) (L : List (ℕ → Prop)) (ρ : Env 0) :
    view (goals P L) ρ = insert (stmt P) (sides L) := by
  rw [goals,view_cons,eval_sentence]
  congr 1
  ext A
  simp [view,sides]

end GCut.Syntax
