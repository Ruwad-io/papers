import ThreeColourProofs.CutBase
import ThreeColourProofs.DescentPHReach

/-!
The finitary rules are interpreted on ℕ with a local budget m and a natural height. The
universal rule is indexed by the values of its eigenvariable. Induction has an initial premise
and the instances of the steps up to the target term. No ordinal norm occurs in this definition.
-/
namespace GCut
open DescentPH

def ofNatK (l : ℕ) {k : ℕ} (hk : l < k) : family 0 k :=
  (⟨l,hk.trans_le (le_max_left k 1)⟩ : Fin (max k 1))

inductive FinD (d : ℕ) : ℕ → ℕ → Seq → Prop
  | ax {m a : ℕ} {Γ : Seq} {P : Prop}
      (hm : 4 ≤ m) (hp : P) (hΓ : Form.atom P ∈ Γ) :
      FinD d m a Γ
  | rep {m a b : ℕ} {Γ : Seq}
      (hm : 4 ≤ m) (hlt : b < a) (dp : FinD d (2*m) b Γ) :
      FinD d m a Γ
  | ex {m x a b : ℕ} {Γ : Seq} {f : ℕ → Form}
      (hm : 4 ≤ m) (he : Form.ex f ∈ Γ) (hx : x ≤ m)
      (hlt : b < a) (dp : FinD d (2*m) b (insert (f x) Γ)) : FinD d m a Γ
  | all {m a : ℕ} {Γ : Seq} {f : ℕ → Form}
      (hm : 4 ≤ m) (he : Form.all f ∈ Γ)
      (b : ℕ → ℕ) (hlt : ∀ i, b i < a)
      (dp : ∀ i, FinD d (2*m+i) (b i) (insert (f i) Γ)) : FinD d m a Γ
  | cut {m s a b c : ℕ} {Γ : Seq} {A : Form}
      (hm : 4 ≤ m) (hs : s ≤ d) (hp : Pos s A)
      (hl : b < a) (hr : c < a) (dl : FinD d (2*m) b (insert A Γ))
      (dr : FinD d (2*m) c (insert A.dual Γ)) : FinD d m a Γ
  | ind {m s x l b : ℕ} {Γ : Seq} {f : ℕ → Form}
      (hm : 4 ≤ m) (hs : s ≤ d) (hp : ∀ i, Pos s (f i)) (hx : x ≤ m)
      (he : f x ∈ Γ) (hl : b < l) (c : ℕ → ℕ) (hr : ∀ i < x, c i < l)
      (base : FinD d (2*m) b (insert (f 0) Γ))
      (step : ∀ i < x, FinD d (2*m+i) (c i)
        (insert (f i).dual (insert (f (i+1)) Γ))) : FinD d m l Γ

theorem FinD.lower {d m l : ℕ} {Γ : Seq} (dp : FinD d m l Γ) : 4 ≤ m := by
  cases dp <;> assumption

#print axioms FinD.lower

end GCut
