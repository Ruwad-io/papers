import ThreeColourProofs.CutRiseSmall
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
The ordinals of norm at most j have an injection into an interval whose length is primitive
recursive in j, for each fixed height and base bound. The chosen injections need not be computed
effectively.
-/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section
open scoped Classical
variable {n h k : ℕ}

def cap : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => max k 1
  | h+1, k, j => (j+1)^(cap h k j)

theorem cap_primitive (h k : ℕ) : Primrec (cap h k) := by
  induction h with
  | zero => exact Primrec.const _
  | succ h ih =>
    exact (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) ih

theorem cap_mono (h k : ℕ) : Monotone (cap h k) := by
  induction h with
  | zero => exact fun _ _ _ => le_rfl
  | succ h ih =>
    intro i j hij
    rw [cap,cap]
    exact (Nat.pow_le_pow_left (by omega : i+1 ≤ j+1) _).trans
      (Nat.pow_le_pow_right (by omega) (ih hij))

abbrev Below (h k j : ℕ) := {a : family h k // norm a ≤ j}

theorem finite_injection (h k j : ℕ) : Nonempty (Below h k j ↪ Fin (cap h k j)) := by
  induction h with
  | zero =>
    exact ⟨⟨fun a => a.val,fun _ _ h => Subtype.ext h⟩⟩
  | succ h ih =>
    obtain ⟨code⟩ := ih
    let table (a : Below (h+1) k j) (i : Below h k j) : Fin (j+1) :=
      ⟨coeff a.val i.val,Nat.lt_succ_of_le ((coeff_le_norm _ _).trans a.property)⟩
    let pack (a : Below (h+1) k j) : Fin (cap h k j) → Fin (j+1) :=
      Function.extend code (table a) (fun _ => 0)
    have inj : Function.Injective pack := by
      intro a b hh
      apply Subtype.ext
      apply coeff_inj
      ext i
      by_cases hi : norm i ≤ j
      · let e : Below h k j := ⟨i,hi⟩
        have hlt := congrFun hh (code e)
        unfold pack at hlt
        rw [code.injective.extend_apply,code.injective.extend_apply] at hlt
        exact congrArg Fin.val hlt
      · have zero (u : Below (h+1) k j) : coeff u.val i = 0 := by
          by_contra hn
          exact hi ((subnorm _ (Finsupp.mem_support_iff.mpr hn)).trans u.property)
        rw [zero a,zero b]
    have hc : Fintype.card (Fin (cap h k j) → Fin (j+1)) = cap (h+1) k j := by
      simp [cap]
    exact ⟨(⟨pack,inj⟩ : _ ↪ _).trans (Fintype.equivFinOfCardEq hc).toEmbedding⟩

def book (h k j : ℕ) := Classical.choice (finite_injection h k j)

def putAt (j : ℕ) (a : family h k) (ha : norm a ≤ j) :=
  (book h k j ⟨a,ha⟩).val

def put (a : family h k) : ℕ := Nat.pair (norm a) (putAt (norm a) a le_rfl)

theorem put_inj : Function.Injective (put (h := h) (k := k)) := by
  intro a b hh
  obtain ⟨he,hv⟩ := Nat.pair_eq_pair.mp hh
  have move {i j : ℕ} (a b : family h k) (ha : norm a ≤ i) (hb : norm b ≤ j)
      (e : i = j) (h : putAt i a ha = putAt j b hb) : a = b := by
    subst j
    exact congrArg Subtype.val ((book _ _ _).injective (Fin.ext h))
  exact move a b le_rfl le_rfl he hv

def readOrd (h k i : ℕ) : family h k :=
  if hh : ∃ a : family h k, put a = i then hh.choose else nilCNF h k

@[simp] theorem read_put (a : family h k) : readOrd h k (put a) = a := by
  have hh : ∃ b : family h k, put b = put a := ⟨a,rfl⟩
  rw [readOrd,dite_eq_left hh]
  exact put_inj hh.choose_spec

theorem read_norm (h k i : ℕ) : norm (readOrd h k i) ≤ i := by
  rw [readOrd]
  split
  next hh =>
    exact (Nat.left_le_pair _ _).trans hh.choose_spec.le
  · cases h with
    | zero => exact Nat.zero_le _
    | succ h => simp

theorem Small.put {A : Env n → family h k} (H : Small (fun ρ => norm (A ρ))) :
    Small (fun ρ => Rise.put (A ρ)) := by
  have hg : Small (fun ρ => putAt (norm (A ρ)) (A ρ) le_rfl) := by
    obtain ⟨p,hp,hh⟩ := H
    refine ⟨_,(cap_primitive h k).comp hp,fun ρ x hx => ?_⟩
    have hu := (book h k (norm (A ρ)) ⟨A ρ,le_rfl⟩).isLt
    exact hu.le.trans (cap_mono _ _ (hh ρ x hx))
  exact H.pair hg

end
#print axioms finite_injection
#print axioms read_put
#print axioms Small.put
end GCut.Syntax.Rise
