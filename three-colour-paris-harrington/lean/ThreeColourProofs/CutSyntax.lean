import ThreeColourProofs.CutSyntaxRules

/-!
The finite rules are read against one valuation of the side variables. The change of valuation
in the two eigenvariable rules is justified by the substitution equations. Inclusions of
sequents increase neither the height nor the budget.
-/
namespace GCut

theorem FinD.side {d l m : ℕ} {Γ Δ : Seq} (p : FinD d m l Γ) (h : Γ ⊆ Δ) :
    FinD d m l Δ := by
  induction p generalizing Δ with
  | ax hm hp hΓ => exact .ax hm hp (h hΓ)
  | rep hm ht _ ih => exact .rep hm ht (ih h)
  | ex hm he hx ht _ ih => exact .ex hm (h he) hx ht (ih (Set.insert_subset_insert h))
  | all hm he b ht _ ih =>
    exact .all hm (h he) b ht (fun i => ih i (Set.insert_subset_insert h))
  | cut hm hs hp hl hr _ _ ihl ihr =>
    exact .cut hm hs hp hl hr (ihl (Set.insert_subset_insert h)) (ihr (Set.insert_subset_insert h))
  | ind hm hs hp hx he hl c hr _ _ ihl ihr =>
    exact .ind hm hs hp hx (h he) hl c hr (ihl (Set.insert_subset_insert h))
      (fun i hi => ihr i hi (Set.insert_subset_insert (Set.insert_subset_insert h)))

namespace Syntax
variable {n m k j d t l s : ℕ} {Γ : Seqn n} {P : ℕ → Prop} {L : List (ℕ → Prop)}

theorem Z.eval (p : Z d t l Γ) (ρ : Env n) (hm : 4 ≤ m) (ht : t ≤ m)
    (hρ : ∀ i, ρ i+t ≤ m) : FinD d m l (view Γ ρ) := by
  induction p generalizing m with
  | ax ha =>
    obtain ⟨R,hR,hr⟩ := ha ρ
    exact .ax hm hr (mem_view hR ρ)
  | rep hb hs _ ih =>
    exact .rep hm hb ((ih ρ (by omega) (by omega) (fun i => (hρ i).trans (by omega))).side
      (view_mono hs ρ))
  | @ex n l b Γ Δ A u he hu hb hs _ ih =>
    have he' := mem_view he ρ
    rw [Formula.eval] at he'
    apply FinD.ex hm he' (Term.eval_bound hu ht hρ) hb
    have hh := view_mono hs ρ
    rw [view_cons,Formula.eval_inst] at hh
    exact (ih ρ (by omega) (by omega) (fun i => (hρ i).trans (by omega))).side hh
  | @all n l b Γ Δ A he hb hs _ ih =>
    have he' := mem_view he ρ
    rw [Formula.eval] at he'
    apply FinD.all hm he' (fun _ => b) (fun _ => hb)
    intro i
    have hh := view_mono hs (push i ρ)
    rw [view_cons,view_weaken] at hh
    exact (ih (push i ρ) (by omega) (by omega) (env_step i ht hρ)).side hh
  | cut hs hp hb hc hΔ hΛ _ _ ihl ihr =>
    apply FinD.cut hm hs (hp.eval ρ) hb hc
    · have hh := view_mono hΔ ρ
      rw [view_cons] at hh
      exact (ihl ρ (by omega) (by omega) (fun i => (hρ i).trans (by omega))).side hh
    · have hh := view_mono hΛ ρ
      rw [view_cons,Formula.eval_dual] at hh
      exact (ihr ρ (by omega) (by omega) (fun i => (hρ i).trans (by omega))).side hh
  | @ind n l b c s Γ Δ Λ A u hs hp hu he hb hc hΔ hΛ _ _ ihl ihr =>
    have he' := mem_view he ρ
    rw [Formula.eval_inst] at he'
    apply FinD.ind hm hs (fun i => hp.eval (push i ρ)) (Term.eval_bound hu ht hρ)
      he' hb (fun _ => c) (fun _ _ => hc)
    · have hh := view_mono hΔ ρ
      rw [view_cons,Formula.eval_inst] at hh
      exact (ihl ρ (by omega) (by omega) (fun i => (hρ i).trans (by omega))).side hh
    · intro i _
      have hh := view_mono hΛ (push i ρ)
      rw [view_cons,view_cons,Formula.eval_dual,Formula.eval_inc,view_weaken] at hh
      exact (ihr (push i ρ) (by omega) (by omega) (env_step i ht hρ)).side hh

theorem Z.closed (p : Z d t l (goals P L)) (hm : 4 ≤ m) (ht : t ≤ m) :
    FinD d m l (insert (stmt P) (sides L)) := by
  have hh := p.eval (fun _ => 0) hm ht (fun i => Fin.elim0 i)
  rwa [view_goals] at hh

theorem Z.single (p : Z d t l [sentence P]) (hm : 4 ≤ m) (ht : t ≤ m) :
    FinD d m l {stmt P} := by
  have hh := Z.closed (P := P) (L := []) p hm ht
  simpa [sides] using hh

#print axioms FinD.side
#print axioms Z.eval
#print axioms Z.closed
#print axioms Z.single

end Syntax
end GCut
