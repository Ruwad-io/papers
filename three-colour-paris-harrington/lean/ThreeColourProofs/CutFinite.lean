import ThreeColourProofs.CutFiniteCost

/-!
First simultaneous reduction. A derivation of natural height l, with cuts and inductions of rank
at most d+1, becomes a derivation without the induction rule, of height ω^l and rank at most d.
-/
namespace GCut
open DescentPH
variable {k d m n s x l j u v : ℕ} {e E : family 0 k}
variable {Γ Δ : Seq} {A : Form} {f : ℕ → Form}

theorem D.unroll (hs : s ≤ d+1) (hp : ∀ i, Pos s (f i))
    (base : D d (3*m) (power e) (insert (f 0) Γ))
    (step : ∀ i < x, D d (3*m) (power e)
        (insert (f i).dual (insert (f (i+1)) Γ))) :
    D d ((x+1)*(3*m)) (copies e (x+1)) (insert (f x) Γ) := by
  induction x with
  | zero =>
    rw [Nat.one_mul]
    exact base
  | succ x ih =>
    have prev := ih (fun i hi => step i (by omega))
    have hh := D.merge hs (hp x) (copies_pos e x) (copies_pos e 0)
      (prev.add_side (f (x+1))) (step x (by omega))
    rw [copies_add] at hh
    rw [Nat.succ_mul (x+1)]
    exact hh

theorem FinD.first (p : FinD (d+1) m l Γ) (hl : l ≤ m) (hk : l < k) :
    D d m (power (ofNatK l hk)) Γ := by
  induction p with
  | ax hm hp hΓ =>
    exact .ax hm (power_bound hk hl (by omega)) hp hΓ
  | rep hm ht _ ih =>
    exact .rep hm (power_bound hk hl (by omega)) (power_lt ht)
      (ih (by omega) (by omega))
  | ex hm he hx ht _ ih =>
    exact .ex hm (power_bound hk hl (by omega)) he hx (power_lt ht)
      (ih (by omega) (by omega))
  | all hm he b ht _ ih =>
    exact .all hm (power_bound hk hl (by omega)) he
      (fun i => power (ofNatK (b i) ((ht i).trans hk))) (fun i => power_lt (ht i))
      (fun i => ih i (by have := ht i; omega) (by have := ht i; omega))
  | @cut m s l b c Γ A hm hs hp hb hc _ _ ihl ihr =>
    have hk' : l-1 < k := by omega
    let e := ofNatK (l-1) hk'
    have hL : D d (3*m) (power e) (insert A Γ) :=
      D.match_height (hb.trans hk) hk' (ihl (by omega) (by omega))
        (by omega) (by omega) (by omega)
    have hR : D d (3*m) (power e) (insert A.dual Γ) :=
      D.match_height (hc.trans hk) hk' (ihr (by omega) (by omega))
        (by omega) (by omega) (by omega)
    have hh := D.merge hs hp (copies_pos e 0) (copies_pos e 0) hL hR
    rw [copies_add] at hh
    apply D.pack hm (x := 1) (e := e) (E := ofNatK l hk) (by omega) (show l-1 ≤ m by omega)
      hl (ofNatK_lt (by omega))
    rw [show (1+1)*(3*m) = 3*m+3*m by omega]
    exact hh
  | @ind m s x l b Γ f hm hs hp hx he hb c hc _ _ ihl ihr =>
    have hk' : l-1 < k := by omega
    let e := ofNatK (l-1) hk'
    have hL : D d (3*m) (power e) (insert (f 0) Γ) :=
      D.match_height (hb.trans hk) hk' (ihl (by omega) (by omega))
        (by omega) (by omega) (by omega)
    have hR : ∀ i < x, D d (3*m) (power e)
        (insert (f i).dual (insert (f (i+1)) Γ)) := by
      intro i hi
      have hh := hc i hi
      exact D.match_height (hh.trans hk) hk' (ihr i hi (by omega) (by omega))
        (by omega) (by omega) (by omega)
    have hh := D.unroll hs hp hL hR
    rw [Set.insert_eq_of_mem he] at hh
    exact D.pack (e := e) (E := ofNatK l hk) hm hx (show l-1 ≤ m by omega) hl (ofNatK_lt (by omega)) hh

#print axioms D.unroll
#print axioms FinD.first

end GCut
