import ThreeColourProofs.CutFiniteBase
import ThreeColourProofs.CutReduce

/-!
Copies of ω^e are counted by the coefficient of the monomial e. For x≤m and m≥4, m repetitions
absorb the budget of x+1 subderivations of budget at most 3m. The last coefficient is at most
2m. The whole construction stays below ω^E as soon as e<E.
-/
namespace GCut
open DescentPH
variable {k d m n s x l j u v : ℕ} {e E : family 0 k}
variable {Γ Δ : Seq} {A : Form} {f : ℕ → Form}

noncomputable section

def copies (e : family 0 k) (u : ℕ) : family 1 k :=
  appendTerm (nilCNF 1 k) e u

theorem copies_norm (he : norm e ≤ m) (hm : 1 ≤ m) (hu : u ≤ m) :
    norm (copies e u) ≤ m := by
  apply app_norm_le _ _ he hu
  · simp
  · simpa

theorem copies_lt (e : family 0 k) (u : ℕ) :
    copies e u < copies e (u+1) := by
  unfold copies
  rw [append_succ]
  exact drop_last _ _

theorem copies_pos (e : family 0 k) (u : ℕ) : nilCNF 1 k < copies e (u+1) := by
  induction u with
  | zero => exact drop_last _ e
  | succ u ih => exact ih.trans (copies_lt _ _)

theorem copies_add (e : family 0 k) (u v : ℕ) :
    natural (copies e u) (copies e v) = copies e (u+v) := by
  apply coeff_inj
  simp [copies,Finsupp.single_add]

theorem power_small (he : norm e ≤ m) (hm : 1 ≤ m) : norm (power e) ≤ m :=
  copies_norm he hm hm

theorem ofNatK_lt {hj : j < k} {hl : l < k} (h : j < l) :
    ofNatK j hj < ofNatK l hl := h

theorem power_lt {hj : j < k} {hl : l < k} (h : j < l) :
    power (ofNatK j hj) < power (ofNatK l hl) :=
  replace_last _ (ofNatK_lt h) 1

theorem power_bound (hl : l < k) (hx : l ≤ m) (hm : 1 ≤ m) :
    norm (power (ofNatK l hl)) ≤ m := power_small hx hm

theorem D.match_height (hj : j < k) (hl : l < k)
    (dp : D d m (power (ofNatK j hj)) Γ)
    (hb : m ≤ n) (hjl : j ≤ l) (hln : l ≤ n) :
    D d n (power (ofNatK l hl)) Γ := by
  have hm := dp.lower
  rcases hjl.eq_or_lt with rfl | h
  · exact dp.weak hb (Set.Subset.refl _)
  · exact .rep (by omega) (power_bound hl hln (by omega)) (power_lt h)
      (dp.weak (by omega) (Set.Subset.refl _))

theorem D.merge {h : ℕ} {a b : family (h+1) k}
    (hs : s ≤ d+1) (hp : Pos s A)
    (ha : nilCNF (h+1) k < a) (hb : nilCNF (h+1) k < b)
    (dl : D d m a (insert A Γ)) (dr : D d n b (insert A.dual Γ)) :
    D d (m+n) (natural a b) Γ := by
  rcases hs.eq_or_lt with he | he
  · subst s; exact D.reduce hp dl dr
  have hl := (natural_ge_left a _).trans_lt (natural_right hb a)
  have hr := (natural_ge_right _ b).trans_lt (natural_left ha b)
  have hm := dl.lower
  exact .cut (by omega) ((natural_norm a b).trans (Nat.add_le_add dl.norm_le dr.norm_le))
    (by omega) hp hl hr (dl.weak (by omega) (Set.Subset.refl _))
    (dr.weak (by omega) (Set.Subset.refl _))

theorem D.repeat_copies (hm : 4 ≤ m) (he : norm e ≤ m) (hc : u+v ≤ m)
    (dp : D d (2^v*m) (copies e u) Γ) : D d m (copies e (u+v)) Γ := by
  induction v generalizing m with
  | zero => simpa using dp
  | succ v ih =>
    rw [← Nat.add_assoc]
    refine .rep hm (copies_norm he (by omega) (by omega)) (copies_lt _ _) ?_
    apply ih (by omega) (by omega) (by omega)
    rw [← Nat.mul_assoc,← pow_succ]
    exact dp

theorem repeated_budget (hm : 4 ≤ m) (hx : x ≤ m) :
    (x+1)*(3*m) ≤ 2^(m-1)*(2*m) := by
  have h : (m+1)*3 ≤ 2^m := by
    clear hx
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  rw [← Nat.mul_assoc,← Nat.mul_assoc (2^(m-1)),← pow_succ,Nat.sub_add_cancel (by omega)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem D.pack (hm : 4 ≤ m) (hx : x ≤ m) (he : norm e ≤ m)
    (hE : norm E ≤ m) (heE : e < E)
    (dp : D d ((x+1)*(3*m)) (copies e (x+1)) Γ) : D d m (power E) Γ := by
  have hh := D.repeat_copies (m := 2*m) (v := m-1) (u := x+1) (e := e) (by omega)
    (by omega) (by omega) (dp.weak (repeated_budget hm hx) (Set.Subset.refl _))
  exact .rep hm (power_small hE (by omega)) (replace_last _ heE _) hh

end
#print axioms D.merge
#print axioms D.repeat_copies
#print axioms D.pack

end GCut
