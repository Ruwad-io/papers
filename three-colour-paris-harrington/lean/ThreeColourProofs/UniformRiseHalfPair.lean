import ThreeColourProofs.UniformRiseHalfPack

/-!
The cost of the universal quantifier is separated from that of the induction. Two successive
finite heights share the same main exponent, even when the universal premises have arbitrary
budgets.
-/
namespace GCut.Half
open DescentPH
noncomputable section

variable {d m n l k j offset : ℕ} {Γ : Seq}

def Odd (d offset j : ℕ) {k : ℕ} (hj : j < k) : Prop :=
  ∀ {m l Γ}, FinD (d+1) m l Γ → l < 2*j+offset → j+1 ≤ m →
    D d m (copies (ofNatK j hj) 2) Γ

def Even (d offset j : ℕ) {k : ℕ} (hj : j+1 < k) : Prop :=
  ∀ {m l Γ}, FinD (d+1) m l Γ → l ≤ 2*j+offset → j+2 ≤ m →
    D d (bill m) (copies (ofNatK j (show j < k by omega)) (width m)) Γ ∧
    D d m (plus (power (ofNatK (j+1) hj)) 1) Γ

theorem even {hj : j+1 < k} (prev : Odd d offset j (show j < k by omega)) : Even d offset j hj := by
  intro m l Γ p hl hjm
  have hm := p.lower
  let e := ofNatK j (show j < k by omega)
  let E := ofNatK (j+1) hj
  have he : norm e ≤ m := show j ≤ m by omega
  have hE : norm E+1 ≤ m := hjm
  have h : nilCNF 0 k < E := show 0 < j+1 by omega
  have hg : e < E := ofNatK_lt (by omega)
  have hc : D d (bill m) (copies e (width m)) Γ := by
    refine assemble p he (show 0 < 2 by decide) (le_refl (3*m)) (by omega)
      ?_ (fun h => h) ?_
    · intro n t Δ hmn hn ht q
      -- The budget of the premises of FinD is always at least 2m.
      exact (prev q (by omega) (by omega)).weak hn (Set.Subset.refl _)
    · intro f hf t ht qs
      have hw : 2 < width m := by unfold width; omega
      have hb := bill_ge m
      refine .all (by omega) (copies_norm (by omega) (by omega) (width_bill hm)) hf
        (fun _ => copies e 2) (fun _ => more _ hw) ?_
      intro i
      exact (prev (qs i) (by have := ht i; omega) (by omega)).weak
        (by omega) (Set.Subset.refl _)
  exact ⟨hc,pack_even hm he hE h hg hc⟩

theorem odd {hj : j+1 < k} (prev : Even d offset j hj) : Odd d offset (j+1) hj := by
  intro m l Γ p hl hjm
  have hm := p.lower
  let e := ofNatK j (show j < k by omega)
  let E := ofNatK (j+1) hj
  have he : norm e ≤ m := show j ≤ m by omega
  have hE : norm E+1 ≤ m := hjm
  have h : nilCNF 0 k < E := show 0 < j+1 by omega
  have hg : e < E := ofNatK_lt (by omega)
  have hv := bill_ge (3*m)
  have huv := width_bill (show 4 ≤ 3*m by omega)
  refine assemble p he (show 0 < width (3*m) by unfold width; omega)
    (show 3*m ≤ bill (3*m) by omega) huv ?_ (pack_odd hm hE h hg) ?_
  · intro n t Δ hmn hn ht q
    exact relax (prev q (by omega) (by omega)).1 (bill_mono hn) (width_mono hn)
      (by omega) huv
  · intro f hf t ht qs
    refine .all hm (copies_norm (e := E) (by omega) (by omega) (by omega)) hf
      (fun _ => plus (power E) 1) (fun _ => tail_lt h 1) ?_
    intro i
    exact (prev (qs i) (by have := ht i; omega) (by omega)).2

theorem odd_all (d j : ℕ) (hj : j < k) : Odd d 0 j hj := by
  induction j with
  | zero => intro m l Γ p hl; omega
  | succ j ih =>
    intro m l Γ p hl hm
    exact odd (even (ih (by omega))) p hl hm


end
#print axioms even
#print axioms odd
#print axioms odd_all
end GCut.Half
