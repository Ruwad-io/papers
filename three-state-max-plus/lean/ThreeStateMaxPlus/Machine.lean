import Mathlib.Logic.Relation
import Mathlib.Data.Int.Basic

/-!
Programs are regular expressions over relations. A simulation preserves the exact set of outputs
for each input.
-/

namespace GMachine

abbrev Rel (α : Type) := α → α → Prop
variable {α β : Type}

inductive Gen (B : Rel α → Prop) : Rel α → Prop
  | atom {r} (h : B r) : Gen B r
  | skip : Gen B Eq
  | zero : Gen B (fun _ _ => False)
  | plus {r s} (hr : Gen B r) (hs : Gen B s) : Gen B (fun x y => r x y ∨ s x y)
  | seq {r s} (hr : Gen B r) (hs : Gen B s) : Gen B (fun x z => ∃ y, r x y ∧ s y z)
  | star {r} (hr : Gen B r) : Gen B (Relation.ReflTransGen r)

def Sim (E : α → β) (r : Rel α) (t : Rel β) := ∀ x z, t (E x) z ↔ ∃ y, r x y ∧ z = E y

open Relation

theorem Sim.star {E : α → β} {r : Rel α} {t : Rel β} (h : Sim E r t) :
    Sim E (ReflTransGen r) (ReflTransGen t) := by
  intro x z
  constructor
  · intro ht
    induction ht with
    | refl => exact ⟨x,.refl,rfl⟩
    | tail _ hy ih =>
      obtain ⟨y,hxy,rfl⟩ := ih
      obtain ⟨w,hyw,rfl⟩ := (h y _).mp hy
      exact ⟨w,hxy.tail hyw,rfl⟩
  · rintro ⟨y,hr,rfl⟩
    induction hr with
    | refl => exact .refl
    | tail _ hy ih => exact ih.tail ((h _ _).mpr ⟨_,hy,rfl⟩)

theorem liftGen {B : Rel α → Prop} {C : Rel β → Prop} (E : α → β)
    (step : ∀ r, B r → ∃ t, Gen C t ∧ Sim E r t) {r} (h : Gen B r) :
    ∃ t, Gen C t ∧ Sim E r t := by
  induction h with
  | atom h => exact step _ h
  | skip => exact ⟨_,.skip,fun x z => by simp [eq_comm]⟩
  | zero => exact ⟨_,.zero,fun x z => by simp⟩
  | plus _ _ hr hs =>
    obtain ⟨_,ha,ha'⟩ := hr
    obtain ⟨_,hb,hb'⟩ := hs
    refine ⟨_,.plus ha hb,fun x z => ?_⟩
    rw [ha',hb']
    constructor
    · rintro (⟨y,h,e⟩|⟨y,h,e⟩)
      · exact ⟨y,Or.inl h,e⟩
      · exact ⟨y,Or.inr h,e⟩
    · rintro ⟨y,h|h,e⟩
      · exact Or.inl ⟨y,h,e⟩
      · exact Or.inr ⟨y,h,e⟩
  | seq _ _ hr hs =>
    obtain ⟨_,ha,ha'⟩ := hr
    obtain ⟨_,hb,hb'⟩ := hs
    refine ⟨_,.seq ha hb,fun x z => ?_⟩
    constructor
    · rintro ⟨u,hxu,huz⟩
      obtain ⟨v,hxv,rfl⟩ := (ha' _ _).mp hxu
      obtain ⟨w,hvw,rfl⟩ := (hb' _ _).mp huz
      exact ⟨w,⟨v,hxv,hvw⟩,rfl⟩
    · rintro ⟨w,⟨v,hxv,hvw⟩,rfl⟩
      exact ⟨E v, (ha' _ _).mpr ⟨v,hxv,rfl⟩, (hb' _ _).mpr ⟨w,hvw,rfl⟩⟩
  | star _ hr =>
    obtain ⟨_,ha,ha'⟩ := hr
    exact ⟨_,.star ha,ha'.star⟩

inductive Two : Rel (ℕ × ℕ) → Prop
  | inc₁ : Two (fun x y => y = (x.1+1,x.2))
  | dec₁ : Two (fun x y => x = (y.1+1,y.2))
  | zero₁ : Two (fun x y => y = x ∧ x.1 = 0)
  | inc₂ : Two (fun x y => y = (x.1,x.2+1))
  | dec₂ : Two (fun x y => x = (y.1,y.2+1))
  | zero₂ : Two (fun x y => y = x ∧ x.2 = 0)

inductive Shape where
  | aa | bb | ab | ba | ac | ca
  deriving DecidableEq, Repr

def Shape.p : Shape → ℤ
  | .aa => 1
  | .bb => -2
  | .ab => 2
  | .ba => 3
  | .ac => -1
  | .ca => -3

def Shape.q : Shape → ℤ
  | .aa => 2
  | .bb => -1
  | .ab => -3
  | .ba => -2
  | .ac => 3
  | .ca => 1

def line (d : Shape) (a b : ℤ) : Rel ℤ :=
  fun x y => ∃ n : ℕ, x = a + d.p*n ∧ y = b + d.q*n

inductive One : Rel ℤ → Prop
  | basic (d : Shape) (a b : ℤ) : One (line d a b)

#print axioms GMachine.liftGen

end GMachine
