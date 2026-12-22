import ThreeColourProofs.DescentPHLower
import Mathlib.SetTheory.Ordinal.Notation
/-! Comparison of Mathlib's fast growing hierarchy on `ONote` with the
canonical steps of the bounded height system. Both use the same fundamental
sequences; at successors Mathlib iterates x times and `fast` iterates x+1 times. -/
namespace DescentPH
noncomputable section

open ONote

variable {h k : ℕ}

/-- All exponents of `s` lie below `a`. -/
def under (s : family (h+1) k) (a : family h k) : Prop :=
  ∀ d, coeff s d ≠ 0 → d < a

/-- The sum of a leading monomial and a lower rest. -/
def lead (a : family h k) (n : ℕ) (s : family (h+1) k) : family (h+1) k :=
  toColex (Finsupp.single a n + coeff s)

@[simp] theorem coeff_lead (a : family h k) (n : ℕ) (s : family (h+1) k) :
    coeff (lead a n s) = Finsupp.single a n + coeff s := rfl

inductive Notes : {h : ℕ} → ONote → family h k → Prop
  | finite {n : ℕ} {a : family 0 k} (eq : bottom a = n) : Notes (ONote.ofNat n) a
  | empty {h : ℕ} : Notes ONote.zero (nilCNF (h+1) k)
  | cons {h : ℕ} {e r : ONote} {n : ℕ+} {a : family h k} {s : family (h+1) k}
      (ea : Notes e a) (rs : Notes r s) (lo : under s a) :
      Notes (ONote.oadd e n r) (lead a n s)

theorem under_nil (a : family h k) : under (nilCNF (h+1) k) a := by
  intro d hd
  simp at hd

theorem under.descend {s t : family (h+1) k} {a : family h k} (hs : under s a)
    (ht : t < s) : under t a := by
  obtain ⟨e, eq, le⟩ := greater_iff.mp ht
  have he : e < a := hs e (by omega)
  intro d hd
  rcases lt_or_ge e d with h' | h'
  · exact hs d (by rw [← eq d h']; exact hd)
  · exact h'.trans_lt he

theorem lead_app (a : family h k) (n : ℕ) (r : family (h+1) k) (e : family h k) (c : ℕ) :
    lead a n (appendTerm r e c) = appendTerm (lead a n r) e c := by
  apply coeff_inj
  simp [add_assoc]

theorem lead_nil (a : family h k) (n : ℕ) :
    lead a n (nilCNF (h+1) k) = appendTerm (nilCNF (h+1) k) a n := by
  apply coeff_inj
  simp

/-- A lower rest steps independently of the leading monomial. -/
theorem step_lead {a : family h k} {n : ℕ} {s : family (h+1) k} (hs : under s a)
    {x : ℕ} {b : family (h+1) k} {f : Bool} (st : step s x = some (b,f)) :
    step (lead a n s) x = some (lead a n b, f) := by
  have hn : s ≠ nilCNF _ _ := by
    rintro rfl
    rw [nil_step] at st
    contradiction
  obtain ⟨r,e,hr,rfl⟩ := unappend s hn
  have hea : e < a := hs e (by simp)
  have hr' : high (lead a n r) e := by
    intro d hd
    simp [hr d hd, (hd.trans hea).ne]
  rw [step_app hr] at st
  rw [lead_app, step_app hr']
  cases he : step e x with
  | none =>
    rw [he, advance] at st
    cases st
    rfl
  | some p =>
    obtain ⟨e',g⟩ := p
    rw [he, advance] at st
    cases st
    rw [advance, lead_app]

def NotesStep (x : ℕ) : (Option ONote) ⊕ (ℕ → ONote) → Option (family h k × Bool) → Prop
  | Sum.inl none, none => True
  | Sum.inl (some o), some (b,true) => Notes o b
  | Sum.inr f, some (b,false) => Notes (f x) b
  | _, _ => False

theorem Notes.single {e : ONote} {a : family h k} (ea : Notes e a) (n : ℕ+) :
    Notes (ONote.oadd e n ONote.zero) (appendTerm (nilCNF (h+1) k) a n) := by
  rw [← lead_nil]
  exact .cons ea .empty (under_nil a)

theorem Notes.step_match {o : ONote} {a : family h k} (oa : Notes o a) (x : ℕ) :
    NotesStep x o.fundamentalSequence (step a x) := by
  induction oa with
  | @finite n a eq =>
    rw [step]
    cases n with
    | zero =>
      rw [ite_eq_right (by omega)]
      exact trivial
    | succ n =>
      rw [ite_eq_left (by omega)]
      cases n with
      | zero => exact Notes.finite (n := 0) (by change bottom a - 1 = 0; omega)
      | succ n => exact Notes.finite (n := n+1) (by change bottom a - 1 = n+1; omega)
  | empty =>
    rw [nil_step]
    exact trivial
  | @cons h e r n a s ea rs lo ihe ihr =>
    rw [fundamentalSequence]
    rcases er : r.fundamentalSequence with (⟨_ | r'⟩ | f) <;> rw [er] at ihr
    · have hs : step s x = none := by
        cases hs : step s x with
        | none => rfl
        | some p => rw [hs] at ihr; exact False.elim ihr
      have hz := step_valid s x
      rw [hs] at hz
      obtain rfl : s = nilCNF _ _ := hz
      rw [lead_nil]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m.succPNat := ⟨n.natPred, by simp⟩
      have st := step_app ((high_nil (k := k) a).append m) x
      rw [← append_succ] at st
      change NotesStep x _ (step (appendTerm (nilCNF _ _) a (m+1)) x)
      rw [st]
      rcases ee : e.fundamentalSequence with (⟨_ | e'⟩ | f) <;> rw [ee] at ihe <;>
        cases sa : step a x with
        | none =>
          rw [sa] at ihe
          first
          | exact False.elim ihe
          | (have ze : e = 0 := by
               have := fundamentalSequence_has_prop e
               rwa [ee] at this
             subst ze
             cases m with
             | zero =>
               rw [advance, append_zero]
               exact .empty
             | succ m => exact Notes.single ea m.succPNat)
        | some p =>
          obtain ⟨b,g⟩ := p
          rw [sa] at ihe
          have hb : under (appendTerm (nilCNF (h+1) k) b (times g x)) a := by
            intro d hd
            by_cases hdb : d = b
            · exact hdb ▸ step_lt sa
            · simp [hdb] at hd
          cases g <;> first
          | exact False.elim ihe
          | (rw [advance]
             cases m with
             | zero =>
               rw [append_zero]
               first
               | exact Notes.single (n := x.succPNat) ihe
               | exact Notes.single (n := 1) ihe
             | succ m =>
               rw [← lead_nil a, ← lead_app]
               first
               | exact Notes.cons (n := m.succPNat) ea (Notes.single (n := x.succPNat) ihe) hb
               | exact Notes.cons (n := m.succPNat) ea (Notes.single (n := 1) ihe) hb)
    all_goals
      cases hs : step s x with
      | none => rw [hs] at ihr; exact False.elim ihr
      | some p =>
        obtain ⟨b,g⟩ := p
        rw [hs] at ihr
        rw [step_lead lo hs]
        cases g <;> first
        | exact False.elim ihr
        | exact Notes.cons ea ihr (lo.descend (step_lt hs))

/-- Mathlib's hierarchy lies below the canonical one. -/
theorem Notes.fastGrowing_le {o : ONote} {a : family h k} (oa : Notes o a) (x : ℕ) :
    ONote.fastGrowing o x ≤ fast a x := by
  induction a using WellFoundedLT.induction generalizing o x with
  | ind a ih =>
    have H := oa.step_match x
    rcases eo : o.fundamentalSequence with (⟨_ | o'⟩ | f) <;> rw [eo] at H <;>
      cases sa : step a x with
      | none =>
        rw [sa] at H
        first
        | exact False.elim H
        | rw [fastGrowing_zero' _ eo, fast_zero sa]
      | some p =>
        obtain ⟨b,g⟩ := p
        rw [sa] at H
        cases g <;> first
        | exact False.elim H
        | (rw [fastGrowing_limit _ eo, fast_limit sa]
           exact ih b (step_lt sa) H x)
        | (rw [fastGrowing_succ _ eo, fast_succ sa]
           have hb := ih b (step_lt sa) H
           have mono : ∀ n, (ONote.fastGrowing o')^[n] x ≤ (fast b)^[n] x := by
             intro n
             induction n with
             | zero => exact le_rfl
             | succ n ihn =>
               rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
               exact (hb _).trans ((fast_strict b).monotone ihn)
           exact (mono x).trans (fast_count b x (Nat.le_succ x)))

/-- The tower of height h over the finite exponent k, as an `ONote`. -/
def noteTower : ℕ → ℕ → ONote
  | 0, k => ONote.ofNat k
  | h+1, k => ONote.oadd (noteTower h k) 1 ONote.zero

theorem noteTower_notes (h k : ℕ) : Notes (noteTower h k) (tower h k) := by
  induction h with
  | zero => exact .finite rfl
  | succ h ih => exact Notes.single (n := 1) ih

theorem noteTower_iterate (h k : ℕ) :
    noteTower h k = (fun o => ONote.oadd o 1 0)^[h] (ONote.ofNat k) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem noteTower_le (h k x : ℕ) (hk : 1 ≤ k) :
    ONote.fastGrowing (noteTower h k) x ≤ endPoint (h+1) k x :=
  ((noteTower_notes h k).fastGrowing_le x).trans (tower_endPoint h k x hk).le

/-- Finite exponents at most U+1 and inputs at most U cost one diagonal value. -/
theorem noteTower_diagonal {h k x U : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hkU : k ≤ U+1)
    (hx : x ≤ U) : ONote.fastGrowing (noteTower h k) x ≤ diagonal (h+1) U :=
  (noteTower_le h k x hk).trans (tower_extract (by omega) hk hkU hx)

end
end DescentPH
