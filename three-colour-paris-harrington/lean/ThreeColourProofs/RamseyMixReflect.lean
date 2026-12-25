import ThreeColourProofs.RamseyMixLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Functions defined from an oracle by one scheme of primitive recursion. If the
oracle is F at the index of the r-th tower, the value is bounded by F at that
index plus a constant, and the constant depends only on the scheme.

Hence a bound on witnesses of the form given by reflection implies the lower
bound on proof codes. The relation P and the scheme are hypotheses. Nothing
here is a coding of Peano arithmetic.
-/
namespace GPalette.Mix
open DescentPH
noncomputable section
variable {n m c p x k t : ℕ}

inductive Scheme
  | zero | succ | left | right | oracle
  | pair (f g : Scheme) | comp (f g : Scheme) | prec (f g : Scheme)

/-- The clauses of Nat.Primrec, with one more initial function. -/
def Scheme.eval (h : ℕ → ℕ) : Scheme → ℕ → ℕ
  | .zero, _ => 0
  | .succ, x => x+1
  | .left, x => x.unpair.1
  | .right, x => x.unpair.2
  | .oracle, x => h x
  | .pair f g, x => Nat.pair (f.eval h x) (g.eval h x)
  | .comp f g, x => f.eval h (g.eval h x)
  | .prec f g, x => Nat.rec (f.eval h x.unpair.1)
      (fun y v => g.eval h (Nat.pair x.unpair.1 (Nat.pair y v))) x.unpair.2

/-- Every primitive recursive function is given by a scheme. -/
theorem scheme_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ e : Scheme, ∀ h x, e.eval h x = f x := by
  induction hf with
  | zero => exact ⟨.zero,fun _ _ => rfl⟩
  | succ => exact ⟨.succ,fun _ _ => rfl⟩
  | left => exact ⟨.left,fun _ _ => rfl⟩
  | right => exact ⟨.right,fun _ _ => rfl⟩
  | pair _ _ a b =>
    obtain ⟨a,ha⟩ := a
    obtain ⟨b,hb⟩ := b
    exact ⟨.pair a b,fun h x => by simp only [Scheme.eval,ha,hb]⟩
  | comp _ _ a b =>
    obtain ⟨a,ha⟩ := a
    obtain ⟨b,hb⟩ := b
    exact ⟨.comp a b,fun h x => by simp only [Scheme.eval,ha,hb]⟩
  | prec _ _ a b =>
    obtain ⟨a,ha⟩ := a
    obtain ⟨b,hb⟩ := b
    exact ⟨.prec a b,fun h x => by simp only [Scheme.eval,ha,hb,Nat.unpaired]⟩

theorem square_le (hn : 4 ≤ n) (hx : 2 ≤ x) : (x+1)^2 ≤ H (n-2) x := by
  have h1 : x+1 ≤ 2^x := Nat.lt_two_pow_self
  calc
    (x+1)^2 = (x+1)*(x+1) := sq _
    _ ≤ (x+1)*2^x := Nat.mul_le_mul_left _ h1
    _ ≤ ff 2 x := ff_two x
    _ ≤ ff (x+1) x := ff_level (by omega) _
    _ ≤ H (n-2) x := H_omega (by omega) _

theorem level_mono (hn : 4 ≤ n) (t : ℕ) : Monotone (level n t) := by
  induction t with
  | zero => exact (H_strict (by omega : 2 ≤ n-2)).monotone
  | succ t ih =>
    intro x y h
    change (level n t)^[x+1] x ≤ (level n t)^[y+1] y
    exact (ih.iterate _ h).trans (iterates_mono (level_ge n t) y (by omega))

theorem level_iter {i : ℕ} (hi : i ≤ x+1) :
    (level n t)^[i] x ≤ level n (t+1) x :=
  iterates_mono (level_ge n t) x hi

theorem level_index (x : ℕ) : Monotone (fun t => level n t x) :=
  monotone_nat_of_le_succ fun t => level_iter (i := 1) (by omega)

theorem level_square (hn : 4 ≤ n) (t : ℕ) (hx : 2 ≤ x) : (x+1)^2 ≤ level n t x :=
  (square_le hn hx).trans (level_index x (Nat.zero_le t))

theorem level_two (hn : 4 ≤ n) (t : ℕ) (hx : 2 ≤ x) {i : ℕ} (hi : i ≤ 4*x) :
    (level n t)^[i] x ≤ level n (t+2) x := by
  have h1 : x ≤ level n (t+1) x := level_ge ..
  have h2 := square_le hn hx
  have h3 : level n (t+1) (level n (t+1) x) ≤ level n (t+2) x :=
    level_iter (x := x) (t := t+1) (i := 2) (by omega)
  have h4 : 4*x ≤ level n (t+1) x + 1 := by
    have h5 := level_square hn (t+1) hx
    nlinarith
  exact (((level_mono hn t).iterate i h1).trans
    (iterates_mono (level_ge n t) _ (by omega : i ≤ level n (t+1) x + 1))).trans h3

theorem pair_level (hn : 4 ≤ n) (t : ℕ) {a b w : ℕ} (hw : 2 ≤ w) (ha : a ≤ w) (hb : b ≤ w) :
    Nat.pair a b < level n t w :=
  (Nat.pair_lt_max_add_one_sq a b).trans_le
    ((Nat.pow_le_pow_left (by have := max_le ha hb; omega) 2).trans (level_square hn t hw))

/-- The index grows by a constant that does not depend on the oracle. -/
theorem scheme_bound (e : Scheme) :
    ∃ k, ∀ n ≥ 4, ∀ x, e.eval (H (n-2)) x ≤ level n k (x+2) := by
  induction e with
  | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
  | succ => exact ⟨0,fun n _ x => (show x+1 ≤ x+2 by omega).trans (level_ge ..)⟩
  | left => exact ⟨0,fun n _ x => ((Nat.unpair_left_le x).trans (by omega)).trans (level_ge ..)⟩
  | right => exact ⟨0,fun n _ x => ((Nat.unpair_right_le x).trans (by omega)).trans (level_ge ..)⟩
  | oracle => exact ⟨0,fun n hn x => level_mono hn 0 (by omega : x ≤ x+2)⟩
  | pair f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b+2,fun n hn x => ?_⟩
    have h1 := (ha n hn x).trans (level_index (n := n) (x+2) (by omega : a ≤ a+b))
    have h2 := (hb n hn x).trans (level_index (n := n) (x+2) (by omega : b ≤ a+b))
    have h3 := level_ge n (a+b) (x+2)
    exact (pair_level hn (a+b) (w := level n (a+b) (x+2)) (by omega) h1 h2).le.trans
      (level_two hn (a+b) (by omega) (i := 2) (by omega))
  | comp f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b+2,fun n hn x => ?_⟩
    have h2 := (hb n hn x).trans (level_index (n := n) (x+2) (by omega : b ≤ a+b))
    have h3 := level_ge n (a+b) (x+2)
    have h4 := level_square hn (a+b) (x := level n (a+b) (x+2)) ((by omega : 2 ≤ x+2).trans h3)
    have h5 := (ha n hn (g.eval (H (n-2)) x)).trans
      (level_index (n := n) (g.eval (H (n-2)) x+2) (by omega : a ≤ a+b))
    refine h5.trans ((level_mono hn (a+b) ?_).trans
      (level_two hn (a+b) (by omega) (i := 3) (by omega)))
    change _ ≤ level n (a+b) (level n (a+b) (x+2))
    have h2' : g.eval (H (n-2)) x ≤ level n (a+b) (x+2) := h2
    nlinarith
  | prec f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b+2,fun n hn x => ?_⟩
    have hl := Nat.unpair_left_le x
    have hr := Nat.unpair_right_le x
    let K := level n (a+b)
    have hK : Monotone K := level_mono hn _
    have key : ∀ i, Nat.rec (f.eval (H (n-2)) x.unpair.1)
        (fun y v => g.eval (H (n-2)) (Nat.pair x.unpair.1 (Nat.pair y v))) i ≤
          K^[4*i+1] (x+2) ∨ x < i := by
      intro i
      induction i with
      | zero =>
        left
        exact ((ha n hn _).trans (level_index (n := n) _ (by omega : a ≤ a+b))).trans
          (hK (by omega))
      | succ i ih =>
        rcases ih with ih|ih
        · by_cases hi : x < i+1
          · exact .inr hi
          left
          have hw : x+2 ≤ K^[4*i+1] (x+2) := iter_ge (level_ge n _) ..
          have h1 := pair_level hn (a+b) (by omega) (by omega : i ≤ _) ih
          have h2 := pair_level hn (a+b) (w := K (K^[4*i+1] (x+2)))
            ((by omega : 2 ≤ x+2).trans (hw.trans (level_ge ..)))
            (((by omega : x.unpair.1 ≤ x+2).trans hw).trans (level_ge ..)) h1.le
          have h3 : K (K (K^[4*i+1] (x+2))) + 1 ≤ K (K (K (K^[4*i+1] (x+2)))) := by
            have h4 := level_square hn (a+b) (x := K (K (K^[4*i+1] (x+2))))
              ((by omega : 2 ≤ x+2).trans ((hw.trans (level_ge ..)).trans (level_ge ..)))
            change _ ≤ level n (a+b) _
            nlinarith
          have h5 := (hb n hn (Nat.pair x.unpair.1 (Nat.pair i
            (Nat.rec (f.eval (H (n-2)) x.unpair.1)
              (fun y v => g.eval (H (n-2)) (Nat.pair x.unpair.1 (Nat.pair y v))) i)))).trans
            (level_index (n := n) _ (by omega : b ≤ a+b))
          refine h5.trans ?_
          rw [show 4*(i+1)+1 = 4*i+1+1+1+1+1 by omega,Function.iterate_succ_apply',
            Function.iterate_succ_apply',Function.iterate_succ_apply',
            Function.iterate_succ_apply']
          refine hK (le_trans ?_ h3)
          change _ < K (K _) at h2
          omega
        · exact .inr (by omega)
    rcases key x.unpair.2 with h|h
    · exact h.trans (level_two hn (a+b) (by omega) (by omega))
    · omega

/-- P n m p stands for "p codes a proof, in the fragment of index n-2 with true
universal axioms, of the existential instance with c colours". The single scheme
expresses the uniformity of the reflection theorem in the fragment. -/
def Reflects (c : ℕ) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ e : Scheme, ∀ n m p, 4 ≤ n → n+1 ≤ m → P n m p →
    ∃ N, PH c m n N ∧ N ≤ e.eval (H (n-2)) (Nat.pair (n-2) p)

/-- One iterate fewer than cyclesFloor. -/
def reflectFloor (n m : ℕ) := (limitLevel n)^[n-6] (nextLevel n m)

theorem reflect_price {P : ℕ → ℕ → ℕ → Prop} {J : ℕ → ℕ}
    (hc : 3 ≤ c) (hP : Reflects c P) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, P n m p →
      ∀ u ≤ reflectFloor n m, J u < p := by
  obtain ⟨e,he⟩ := hP
  obtain ⟨k,hk⟩ := scheme_bound e
  have hq : Nat.Primrec (fun w => Nat.pair w w + 2) :=
    (Nat.Primrec.succ.comp Nat.Primrec.succ).comp (Nat.Primrec.id.pair Nat.Primrec.id)
  obtain ⟨b,hb⟩ := absorb hJ hq
  refine ⟨b+k+10,?_⟩
  intro n hn m hm p hp u hu
  have hv : m ≤ reflectFloor n m := (H_iterate_ge (n-2) (m+1) m).trans
    (iter_ge (F := limitLevel n) (fun _ => level_ge ..) ..)
  obtain ⟨w,hy,hJw,hqw⟩ := hb (n-2) (by omega) (reflectFloor n m) (by omega) u hu
  by_contra! hsmall
  obtain ⟨N,hN,hcost⟩ := he n m p (by omega) hm hp
  have h1 := hk n (by omega) (Nat.pair (n-2) p)
  have h2 : Nat.pair (n-2) p + 2 ≤ H (n-2) (reflectFloor n m) := by
    have hr : n-2 ≤ w := by omega
    have hp' : p ≤ w := hsmall.trans hJw
    have : Nat.pair (n-2) p ≤ Nat.pair w w := by
      rcases hr.lt_or_eq with h|h
      · exact (Nat.pair_lt_pair_left p h).le.trans (by
          rcases hp'.lt_or_eq with h'|h'
          · exact (Nat.pair_lt_pair_right w h').le
          · rw [h'])
      · rw [h]
        rcases hp'.lt_or_eq with h'|h'
        · exact (Nat.pair_lt_pair_right w h').le
        · rw [h']
    omega
  have h3 : N ≤ limitLevel n (reflectFloor n m) := by
    refine (hcost.trans h1).trans ((level_mono (by omega) k h2).trans ?_)
    refine (level_mono (by omega) k (level_covers (by omega) k _)).trans ?_
    exact (level_iter (x := reflectFloor n m) (t := k) (i := 2) (by omega)).trans
      (level_index (n := n) _ (by omega : k+1 ≤ reflectFloor n m+1))
  have h4 : limitLevel n (reflectFloor n m) = cyclesFloor n m := by
    unfold reflectFloor cyclesFloor
    rw [show n-5 = n-6+1 by omega,Function.iterate_succ_apply']
  have h5 := cycles_iterates (by omega : 10 ≤ n) hm hc hN
  have h6 := (H_ge (n-2) (cyclesFloor n m)).trans (H_ge (n-2) _)
  omega

/-- The question of Freund. With any fixed number of colours from three on, for
instance eight, proofs of the instances of minimum size n+1 are eventually
longer than J at F of index epsilon zero and argument n-3. -/
theorem reflect_freund {P : ℕ → ℕ → ℕ → Prop} {J : ℕ → ℕ}
    (hc : 3 ≤ c) (hP : Reflects c P) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ p, P n (n+1) p → J (H (n-2) (n-3)) < p := by
  obtain ⟨k,hk⟩ := reflect_price hc hP hJ
  refine ⟨k+10,fun n hn p hp => hk n (by omega) (n+1) le_rfl p hp _ ?_⟩
  have hs := (H_strict (by omega : 2 ≤ n-2)).monotone
  have h1 : H (n-2) (n-3) ≤ nextLevel n (n+1) :=
    (hs (by omega : n-3 ≤ n+1)).trans
      (iterates_mono (H_ge (n-2)) (n+1) (by omega : 1 ≤ n+1+1))
  exact h1.trans (iter_ge (F := limitLevel n) (fun _ => level_ge ..) ..)

end
end GPalette.Mix
#print axioms GPalette.Mix.scheme_primrec
#print axioms GPalette.Mix.scheme_bound
#print axioms GPalette.Mix.reflect_price
#print axioms GPalette.Mix.reflect_freund
