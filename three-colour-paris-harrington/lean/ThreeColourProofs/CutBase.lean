import ThreeColourProofs.DescentPHBase
import Mathlib.Data.Set.Insert

/-!
A calculus on interpreted formulas. Bounded matrices are propositions. A quantified formula is
given by its instances on ℕ. Sequents are sets and the principal formula stays available in the
premises. Cuts are oriented by the positive formula.
-/
namespace GCut
open DescentPH

inductive Form : Type
  | atom (P : Prop)
  | ex (f : ℕ → Form)
  | all (f : ℕ → Form)

abbrev Seq := Set Form

def Form.dual : Form → Form
  | atom P => atom (¬P)
  | ex f => all (fun i => (f i).dual)
  | all f => ex (fun i => (f i).dual)

@[simp] theorem Form.dual_dual (A : Form) : A.dual.dual = A := by
  induction A with
  | atom P => simp [dual]
  | ex f ih => simp [dual,ih]
  | all f ih => simp [dual,ih]

inductive Pos : ℕ → Form → Prop
  | atom (P : Prop) : Pos 0 (.atom P)
  | ex {s : ℕ} {f : ℕ → Form} (h : ∀ i, Pos s (f i).dual) : Pos (s+1) (.ex f)

variable {h k d m n s : ℕ} {a b c : family (h+1) k}
variable {Γ Δ : Seq} {A : Form} {f : ℕ → Form} {P : Prop}

inductive D (d : ℕ) : ℕ → family (h+1) k → Seq → Prop
  | ax {m : ℕ} {a : family (h+1) k} {Γ : Seq} {P : Prop}
      (hm : 4 ≤ m) (ha : norm a ≤ m) (hp : P) (hΓ : Form.atom P ∈ Γ) :
      D d m a Γ
  | rep {m : ℕ} {a b : family (h+1) k} {Γ : Seq}
      (hm : 4 ≤ m) (ha : norm a ≤ m) (hlt : b < a) (dp : D d (2*m) b Γ) :
      D d m a Γ
  | ex {m x : ℕ} {a b : family (h+1) k} {Γ : Seq} {f : ℕ → Form}
      (hm : 4 ≤ m) (ha : norm a ≤ m) (he : Form.ex f ∈ Γ) (hx : x ≤ m)
      (hlt : b < a) (dp : D d (2*m) b (insert (f x) Γ)) : D d m a Γ
  | all {m : ℕ} {a : family (h+1) k} {Γ : Seq} {f : ℕ → Form}
      (hm : 4 ≤ m) (ha : norm a ≤ m) (he : Form.all f ∈ Γ)
      (b : ℕ → family (h+1) k) (hlt : ∀ i, b i < a)
      (dp : ∀ i, D d (2*m+i) (b i) (insert (f i) Γ)) : D d m a Γ
  | cut {m s : ℕ} {a b c : family (h+1) k} {Γ : Seq} {A : Form}
      (hm : 4 ≤ m) (ha : norm a ≤ m) (hs : s ≤ d) (hp : Pos s A)
      (hl : b < a) (hr : c < a) (dl : D d (2*m) b (insert A Γ))
      (dr : D d (2*m) c (insert A.dual Γ)) : D d m a Γ

theorem D.lower (dp : D d m a Γ) : 4 ≤ m := by cases dp <;> assumption

theorem D.norm_le (dp : D d m a Γ) : norm a ≤ m := by cases dp <;> assumption

#print axioms Form.dual_dual
#print axioms D.lower
#print axioms D.norm_le

end GCut
