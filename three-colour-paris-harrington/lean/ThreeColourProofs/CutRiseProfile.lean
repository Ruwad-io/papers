import ThreeColourProofs.CutRiseCodec
import ThreeColourProofs.CutRiseMeet

/-!
The Π formulas attached to ordinals respect fundamental sequences. After the first parameter,
the matrix that remains at a limit agrees with that of a term of its fundamental sequence. The
index is at most the parameter. The new parameter has a primitive recursive bound.
-/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section
open scoped Classical
variable {d n h k s : ℕ}

abbrev OrdBound (A : Env n → family h k) := Small (fun ρ => norm (A ρ))

theorem bound_append {A : Env n → family (h+1) k} {E : Env n → family h k}
    {i : Amount n} (ha : OrdBound A) (he : OrdBound E) (hi : Small i) :
    OrdBound (fun ρ => appendTerm (A ρ) (E ρ) (i ρ)) := by
  apply (ha.add ((he.add hi).add (Small.const 1))).mono
  intro ρ
  let B := appendTerm (nilCNF (h+1) k) (E ρ) (i ρ)
  have heq : appendTerm (A ρ) (E ρ) (i ρ) = natural (A ρ) B := by
    apply coeff_inj
    simp [B]
  dsimp only
  rw [heq]
  apply (natural_norm _ _).trans
  apply Nat.add_le_add_left
  apply app_norm_le
  · simp
  · simp
  · omega
  · omega

def selectPrefix (e : family h k) (i : ℕ) : family (h+1) k :=
  if high (readOrd (h+1) k i) e then readOrd (h+1) k i else nilCNF _ _

theorem select_high (e : family h k) (i : ℕ) : high (selectPrefix e i) e := by
  rw [selectPrefix]
  split
  · assumption
  · exact high_nil _

theorem select_norm (e : family h k) (i : ℕ) : norm (selectPrefix e i) ≤ i := by
  rw [selectPrefix]
  split
  · exact read_norm _ _ _
  · simp

theorem select_put {a : family (h+1) k} {e : family h k} (ha : high a e) :
    selectPrefix e (put a) = a := by
  rw [selectPrefix,read_put,ite_eq_left ha]

structure Profile (h k s : ℕ) where
  formula : family h k → Play (s+1)
  index : ℕ → ℕ
  adjust : family h k → ℕ → ℕ
  le : ∀ i, index i ≤ i
  bound : ∀ {n : ℕ} {A : Env n → family h k} {v : Amount n}, OrdBound A → Small v →
    Small (fun ρ => adjust (A ρ) (v ρ))
  limit : ∀ {a b : family h k} (i : ℕ), step a (index i) = some (b,false) →
    act (formula a) i = act (formula b) (adjust a i)

namespace Profile
variable (P : Profile (h+1) k s)

def jumpForm (e : family h k) : Play (s+2) :=
  fun i : ℕ =>
    let a := selectPrefix e (Nat.unpair i).1
    meet (P.formula a) (pad (act (P.formula (appendTerm a e 1)) (Nat.unpair i).2))

def jumpAdjust (e : family h k) (i : ℕ) :=
  let a := selectPrefix e (Nat.unpair i).1
  Nat.pair (put a) (P.adjust (appendTerm a e 1) (Nat.unpair i).2)

def jump : Profile h k (s+1) where
  formula := P.jumpForm
  index := fun i => P.index (Nat.unpair i).2
  adjust := P.jumpAdjust
  le := fun i => (P.le _).trans (Nat.unpair_right_le i)
  bound := by
    intro n E v he hv
    let A : Env n → family (h+1) k := fun ρ => selectPrefix (E ρ) (Nat.unpair (v ρ)).1
    have ha : OrdBound A := hv.left.mono (fun _ => select_norm _ _)
    exact ha.put.pair (P.bound (bound_append ha he (Small.const 1)) hv.right)
  limit := by
    intro e f i he
    let a := selectPrefix e (Nat.unpair i).1
    have ha : high a e := select_high _ _
    have hf := ha.lower (step_lt he)
    have ht := step_app ha (P.index (Nat.unpair i).2)
    rw [he,advance] at ht
    have hm := P.limit (Nat.unpair i).2 ht
    change meet (P.formula a) (pad (act (P.formula (appendTerm a e 1)) (Nat.unpair i).2)) =
      act (P.jumpForm f) (P.jumpAdjust e i)
    simp only [jumpAdjust,act,jumpForm,Nat.unpair_pair]
    rw [select_put hf]
    exact congrArg (fun z => meet (P.formula a) (pad z)) hm

end Profile

def growth (h k : ℕ) : Profile h k 1 where
  formula a := fun x y : ℕ => fast a x ≤ y
  index := id
  adjust _ := id
  le _ := le_rfl
  bound _ hv := hv
  limit := by
    intro a b x he
    change (fun y : ℕ => fast a x ≤ y) = (fun y : ℕ => fast b x ≤ y)
    change step a x = some (b,false) at he
    rw [fast_limit he]

theorem growth_eq (A : Env n → family h k) :
    game 2 (fun ρ => (growth h k).formula (A ρ)) = major (fun ρ => fast (A ρ)) := by
  rw [game,game_no]
  rfl

end
#print axioms Profile.jump
#print axioms growth_eq
end GCut.Syntax.Rise
