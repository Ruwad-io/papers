import ThreeColourProofs.UniformRise

/-! No adjustment of a seeded profile or of any of its jumps
increases a query. The code at norm zero is unique at positive height.
A single primitive-recursive diagonal bounds the other ordinal codes. -/
namespace GCut.Syntax.Rise.Uniform
open DescentPH Profile
noncomputable section

variable {d n h k s b : ℕ}

theorem put_nil_pos (h k : ℕ) : put (nilCNF (h+1) k) = 0 := by
  let a := nilCNF (h+1) k
  have ha : norm a = 0 := by simp [a]
  have hl : putAt (norm a) a le_rfl < cap (h+1) k (norm a) := Fin.isLt _
  rw [show cap (h+1) k (norm a) = 1 by rw [ha,cap]; simp] at hl
  have hv : putAt (norm a) a le_rfl = 0 := by simpa using hl
  change Nat.pair (norm a) (putAt (norm a) a le_rfl) = 0
  rw [hv,ha]
  rfl

theorem put_select_le (a : family h k) (i : ℕ) : put (selectPrefix a i) ≤ i := by
  rw [selectPrefix]
  split
  · rw [readOrd]
    split
    next hi => exact hi.choose_spec.le
    · simp [put_nil_pos]
  · simp [put_nil_pos]

def Contractive (P : Profile h k s) := ∀ a i, P.adjust a i ≤ i

theorem Contractive.jump {P : Profile (h+1) k s} (H : Contractive P) :
    Contractive P.jump := by
  intro a i
  exact (pair_le (put_select_le a (Nat.unpair i).1)
    (H (appendTerm (selectPrefix a (Nat.unpair i).1) a 1) (Nat.unpair i).2)).trans_eq
      (Nat.pair_unpair i)

theorem cap_iterate (h x : ℕ) :
    cap h (x+1) (spare x) = (fun y => (spare x+1)^y)^[h] (x+1) := by
  induction h with
  | zero => simp [cap]
  | succ h ih =>
    rw [cap,ih,Function.iterate_succ_apply']

theorem cap_height {h x : ℕ} (hh : h ≤ x) :
    cap h (x+1) (spare x) ≤ cap x (x+1) (spare x) := by
  rw [cap_iterate,cap_iterate]
  apply iterates_mono _ _ hh
  intro i
  exact (Nat.lt_two_pow_self (n := i)).le.trans
    (Nat.pow_le_pow_left (by unfold spare; omega : 2 ≤ spare x+1) i)

def envelope (x : ℕ) := Nat.pair (putMax x spare x) x

theorem envelope_prim : Primrec envelope := by
  have cap' : Primrec (fun x => cap x (x+1) (spare x)) := by
    simp only [cap_iterate]
    apply Primrec.nat_iterate Primrec.id (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
    exact (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      ((Primrec.nat_add.comp spare_prim (Primrec.const 1)).comp Primrec.fst) Primrec.snd
  exact Primrec₂.natPair.comp (Primrec₂.natPair.comp spare_prim cap') Primrec.id

theorem put_diagonal {x : ℕ} {a : family h (k+1)} (hh : h ≤ x) (hk : k ≤ x)
    (ha : norm a ≤ spare x) : put a ≤ putMax x spare x :=
  (put_le hk ha).trans (pair_le le_rfl (cap_height hh))

end
#print axioms Contractive.jump
#print axioms envelope_prim
#print axioms put_diagonal
end GCut.Syntax.Rise.Uniform
