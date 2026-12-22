import ThreeColourProofs.RelBoundHeight

/-!
The rank is a fixed d ≥ 2. A proof of height l and term depth t has a bound at the top l+1 and
at the input max(4,l,t)+x. For the converse, the version with a simple shift of the input and
the version with any primitive recursive change are equivalent.
-/
namespace GCut.Syntax
open DescentPH Rise
noncomputable section

variable {d m t l : ℕ} {P Q : Rule} {L : List Rule} {g : Seed}

def Answers (g : Seed) (L : List Rule) : Prop :=
  ∀ R ∈ L, ∀ i, ∃ y ≤ g.run i, R i y

theorem Answers.refute (hL : Answers g L) (hQ : Q ∈ L) (m : ℕ) :
    Rel.Reject g (.ex (fun x => .all (fun y => .atom (¬ Q x y)))) m := by
  intro u _ i hi w hw
  obtain ⟨y,hy,hr⟩ := hL _ hQ i
  exact ⟨y,hy.trans (g.strict.monotone (by omega)),not_not.mpr hr⟩

theorem Z.seed_bound (p : Z d t l (relative P L)) (hd : 2 ≤ d) (hL : Answers g L)
    (hm : 4 ≤ m) (hl : l ≤ m) (ht : t ≤ m) (x : ℕ) :
    ∃ y ≤ g.endPoint d (l+1) (m+x), P x y := by
  obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
  let a := ofNatK l (show l < l+2 by omega)
  have h₀ : D (j+1) m (peak a (0+1)) (insert (.all (fun i => ask (P i))) (debts L)) :=
    (p.eval_relative hm ht).first hl (show l < l+2 by omega)
  have h₁ := (h₀.inv x).collapse
  rw [Nat.zero_add] at h₁
  have hs : Simple ∅ := by intro A hA; cases hA
  have side : Rel.Sides g (m+x) (insert (ask (P x)) (debts L)) (insert (ask (P x)) ∅) := by
    intro A hA
    rcases Set.mem_insert_iff.mp hA with rfl|⟨R,hR,rfl⟩
    · exact .inl (Set.mem_insert _ _)
    · exact .inr (hL.refute hR _)
  have h := Rel.ceiling h₁ (by omega) (hs.add (.ask (P x))) side
  exact h.question.resolve_right (by simp [Solved])

def shift (l t : ℕ) := max 4 (max l t)

def ShiftBound (g : Seed) (d : ℕ) (P : Rule) : Prop :=
  ∃ k ≥ 1, ∃ b, ∀ x, ∃ y ≤ g.endPoint d k (b+x), P x y

def PrimBound (g : Seed) (d : ℕ) (P : Rule) : Prop :=
  ∃ k ≥ 1, ∃ p, Nat.Primrec p ∧ ∀ x, ∃ y ≤ g.endPoint d k (p x), P x y

theorem ShiftBound.primitive (h : ShiftBound g d P) : PrimBound g d P := by
  obtain ⟨k,hk,b,hb⟩ := h
  exact ⟨k,hk,fun x => b+x,Primrec.nat_iff.mp
    (Primrec.nat_add.comp (Primrec.const b) Primrec.id),hb⟩

theorem Z.seed_shift (p : Z d t l (relative P L)) (hd : 2 ≤ d)
    (hL : Answers g L) : ShiftBound g d P :=
  ⟨l+1,by omega,shift l t,p.seed_bound hd hL (by unfold shift; omega)
    (by unfold shift; omega) (by unfold shift; omega)⟩

theorem reply_answers (hQ : ∀ i, ∃ y, Q i y) : Answers (replySeed hQ) [Q] := by
  intro R hR i
  rw [List.mem_singleton.mp hR]
  exact reply_answer hQ le_rfl

theorem Z.reply_bound (p : Z d t l (relative P [Q])) (hd : 2 ≤ d)
    (hQ : ∀ i, ∃ y, Q i y) (x : ℕ) :
    ∃ y ≤ (replySeed hQ).endPoint d (l+1) (shift l t+x), P x y :=
  p.seed_bound hd (reply_answers hQ) (by unfold shift; omega)
    (by unfold shift; omega) (by unfold shift; omega) x

theorem reply_necessary (hd : 2 ≤ d) (hQ : ∀ i, ∃ y, Q i y)
    (h : ∃ l t, Z d t l (relative P [Q])) : PrimBound (replySeed hQ) d P := by
  obtain ⟨_,_,p⟩ := h
  exact (p.seed_shift hd (reply_answers hQ)).primitive

theorem reply_iff (hd : 2 ≤ d) (hQ : ∀ i, ∃ y, Q i y) :
    (∃ l t, Z d t l (relative P [Q])) ↔ PrimBound (replySeed hQ) d P :=
  ⟨reply_necessary hd hQ,reply_suffices hd hQ⟩

theorem reply_shift_iff (hd : 2 ≤ d) (hQ : ∀ i, ∃ y, Q i y) :
    (∃ l t, Z d t l (relative P [Q])) ↔ ShiftBound (replySeed hQ) d P := by
  constructor
  · rintro ⟨_,_,p⟩
    exact p.seed_shift hd (reply_answers hQ)
  exact fun h => reply_suffices hd hQ h.primitive

end
#print axioms Z.seed_bound
#print axioms Z.reply_bound
#print axioms reply_necessary
#print axioms reply_iff
#print axioms reply_shift_iff
end GCut.Syntax
