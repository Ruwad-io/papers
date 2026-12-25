import ThreeColourProofs.DescentPHMono

/-! Fast growth relative to a strictly increasing base. Ordinal notations,
fundamental sequences and fixed-index accessibility are unchanged. -/
namespace DescentPH
noncomputable section

structure Seed where
  run : ℕ → ℕ
  strict : StrictMono run
  big : ∀ x, 2*x+2 ≤ run x

namespace Seed
variable (g : Seed) {h k x : ℕ} {a b : family h k}

local instance : WellFoundedRelation (family h k) where
  rel := (· < ·)
  wf := wellFounded_lt

def fast (a : family h k) (x : ℕ) : ℕ :=
  match _hs : step a x with
  | none => g.run x
  | some (b,flag) => (fast b)^[times flag x] x
termination_by a
decreasing_by exact step_lt _hs

theorem zero (H : step a x = none) : g.fast a x = g.run x := by
  rw [fast]
  split <;> simp_all

@[simp] theorem nil (h k x : ℕ) : g.fast (nilCNF h k) x = g.run x :=
  g.zero (nil_step h k x)

theorem step_eq {flag : Bool} (H : step a x = some (b,flag)) :
    g.fast a x = (g.fast b)^[times flag x] x := by
  rw [fast]
  split <;> simp_all

theorem succ (H : step a x = some (b,true)) :
    g.fast a x = (g.fast b)^[x+1] x := g.step_eq H

theorem limit (H : step a x = some (b,false)) :
    g.fast a x = g.fast b x := g.step_eq H

theorem lower (a : family h k) (x : ℕ) : g.run x ≤ g.fast a x := by
  induction a using WellFoundedLT.induction generalizing x with
  | ind a ih =>
    cases hs : step a x with
    | none => exact (g.zero hs).ge
    | some p =>
      obtain ⟨b, f⟩ := p
      rw [g.step_eq hs]
      have h' := ih _ (step_lt hs)
      have grow (u : ℕ) : u ≤ g.fast b u := (by have := g.big u; omega : u ≤ g.run u) |>.trans (h' u)
      exact (h' x).trans (iterates_mono grow x (times_pos _ _))

theorem grow (a : family h k) (x : ℕ) : x < g.fast a x :=
  (show x < g.run x by have := g.big x; omega).trans_le (g.lower a x)

theorem count (a : family h k) (x : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (g.fast a)^[m] x ≤ (g.fast a)^[n] x :=
  iterates_mono (fun u => (g.grow a u).le) x hmn

theorem bound (H : Reach x a b) : g.fast b x ≤ g.fast a x := by
  induction H with
  | stay => exact le_rfl
  | @before a b c flag st _ ih =>
    rw [g.step_eq st]
    exact ih.trans (g.count b x (times_pos _ _))

theorem strictMono (a : family h k) : StrictMono (g.fast a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x y hxy
    cases hs : step a x with
    | none =>
      have hz := step_valid a x
      rw [hs] at hz
      rw [show a = nilCNF _ _ from hz, g.nil, g.nil]
      exact g.strict hxy
    | some p =>
      obtain ⟨b,flag⟩ := p
      obtain ⟨c,hc,hr⟩ := step_change hxy.le hs
      have hbs := ih b (step_lt hs)
      cases flag with
      | false =>
        have HH : Reach y c b := hr
        rw [g.limit hs,g.limit hc]
        exact (hbs hxy).trans_le (g.bound HH)
      | true =>
        have heq : c = b := hr
        subst c
        rw [g.succ hs,g.succ hc]
        exact (hbs.iterate _ hxy).trans_le (g.count b y (Nat.succ_le_succ hxy.le))

theorem mono (a : family h k) : Monotone (g.fast a) := (g.strictMono a).monotone

def endPoint : ℕ → ℕ → ℕ → ℕ
  | 0, _ => g.run
  | h+1, k => g.fast (tower h k)

theorem endPoint_strict (r k : ℕ) : StrictMono (g.endPoint r k) := by
  cases r with
  | zero => exact g.strict
  | succ h => exact g.strictMono _

theorem endPoint_grow (r k x : ℕ) : x < g.endPoint r k x := by
  cases r with
  | zero => exact show x < g.run x by have := g.big x; omega
  | succ h => exact g.grow _ _

end Seed
end
#print axioms Seed.fast
#print axioms Seed.lower
#print axioms Seed.bound
#print axioms Seed.strictMono
end DescentPH
