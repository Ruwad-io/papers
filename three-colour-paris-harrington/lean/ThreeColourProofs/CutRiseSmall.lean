import ThreeColourProofs.CutRiseRename
import ThreeColourProofs.CutRiseTwo

/-! Any function of the free variables bounded by a primitive recursive
function of their maximum may be used as a bounded choice. -/
namespace GCut.Syntax.Rise
variable {d n m : ℕ} {F G H : Amount n}

/-- Bounds need not be recursive in the free variables. Only their
uniform majorant, applied to any common upper bound, is required to be. -/
def Small (F : Amount n) : Prop :=
  ∃ p, Primrec p ∧ ∀ ρ x, (∀ i, ρ i ≤ x) → F ρ ≤ p x

theorem Small.mono (h : Small F) (le : ∀ ρ, G ρ ≤ F ρ) : Small G := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨p,hp,fun ρ x hx => (le ρ).trans (hh ρ x hx)⟩

theorem Small.add (h : Small F) (g : Small G) : Small (fun ρ => F ρ+G ρ) := by
  obtain ⟨p,hp,hh⟩ := h
  obtain ⟨q,hq,gg⟩ := g
  exact ⟨_,Primrec.nat_add.comp hp hq,fun ρ x hx => Nat.add_le_add (hh ρ x hx) (gg ρ x hx)⟩

theorem Small.const (k : ℕ) : Small (fun _ : Env n => k) :=
  ⟨_,Primrec.const k,fun _ _ _ => le_rfl⟩

theorem Small.proj (i : Fin n) : Small (fun ρ : Env n => ρ i) :=
  ⟨_,Primrec.id,fun _ _ h => h i⟩

theorem Small.shift (h : Small F) : Small (fun ρ => F (tail ρ)) := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨p,hp,fun ρ x hx => hh _ _ (fun i => hx i.succ)⟩

theorem Small.pair (h : Small F) (g : Small G) :
    Small (fun ρ => Nat.pair (F ρ) (G ρ)) := by
  obtain ⟨p,hp,hh⟩ := h
  obtain ⟨q,hq,gg⟩ := g
  refine ⟨_,Primrec₂.natPair.comp hp hq,fun ρ x hx => ?_⟩
  have hm : Monotone (fun i => Nat.pair i (G ρ)) :=
    (show StrictMono (fun i => Nat.pair i (G ρ)) from fun _ _ h => Nat.pair_lt_pair_left _ h).monotone
  have hn : Monotone (Nat.pair (p x)) :=
    (show StrictMono (Nat.pair (p x)) from fun _ _ h => Nat.pair_lt_pair_right _ h).monotone
  exact (hm (hh _ _ hx)).trans (hn (gg _ _ hx))

theorem Small.left (h : Small F) : Small (fun ρ => (Nat.unpair (F ρ)).1) :=
  h.mono (fun _ => Nat.unpair_left_le _)

theorem Small.right (h : Small F) : Small (fun ρ => (Nat.unpair (F ρ)).2) :=
  h.mono (fun _ => Nat.unpair_right_le _)

theorem Small.term (u : Term n) : Small u.eval := by
  induction u with
  | zero => exact Small.const 0
  | var i => exact Small.proj i
  | succ u hu => exact hu.add (Small.const 1)

def peak : {n : ℕ} → Amount n
  | 0, _ => 0
  | _+1, ρ => max (ρ 0) (peak (tail ρ))

theorem le_peak (ρ : Env n) (i : Fin n) : ρ i ≤ peak ρ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [peak]
    cases i using Fin.cases with
    | zero => exact le_max_left ..
    | succ i => exact (ih (tail ρ) i).trans (le_max_right ..)

theorem lower (hd : 1 ≤ d) (p : Pr d [need F]) (h : ∀ ρ, G ρ ≤ F ρ) :
    Pr d [need G] := by
  apply Pr.cut hd (need_pos F) _ (List.Subset.refl _) p (need_smaller h)
  simp [List.cons_subset]

theorem lower_guard (hd : 1 ≤ d) (p : Pr d [need F]) {R : Env n → Prop}
    (h : ∀ ρ, ¬ R ρ → G ρ ≤ F ρ) :
    Pr d [need G,.atom R] := by
  apply Pr.cut hd (need_pos F) _ (List.Subset.refl _) p (need_guard h)
  simp [List.cons_subset]

theorem select (hd : 1 ≤ d) (p : Pr d [need F]) (q : Pr d [need G])
    (h : ∀ ρ, H ρ ≤ F ρ ∨ H ρ ≤ G ρ) :
    Pr d [need H] := by
  let R : Env n → Prop := fun ρ => H ρ ≤ G ρ
  have sl : Pr d [need H,.atom R] := lower_guard hd p (fun ρ hx => (h ρ).resolve_right hx)
  have sr : Pr d [need H,(Formula.atom R).dual] :=
    lower_guard hd q (fun _ hx => not_not.mp hx)
  apply Pr.cut (Nat.zero_le d) (.atom R) _ _ sl sr <;> simp [List.cons_subset]

theorem primitive_at (hd : 2 ≤ d) {f : ℕ → ℕ} (hf : Primrec f) (u : Term n) :
    Pr d [need (fun ρ => f (u.eval ρ))] := by
  have lift (i : ℕ) : Pr d [major (fun _ : Env i => f)] := by
    induction i with
    | zero => exact primitive_major hd (Primrec.nat_iff.mp hf)
    | succ i ih => simpa using ih.weaken
  let F : Rate n := fun _ => f
  apply Pr.cut hd (major_neg F) (List.Subset.refl _) _
    (apply_major u (fun _ => le_rfl)) (lift n)
  simp [List.cons_subset,F]

theorem primitive_peak (hd : 2 ≤ d) {f : ℕ → ℕ} (hf : Primrec f) (n : ℕ) :
    Pr d [need (fun ρ : Env n => f (peak ρ))] := by
  induction n with
  | zero => exact primitive_at hd hf .zero
  | succ n ih =>
    have h : Pr d [need (fun ρ : Env (n+1) => f (peak (tail ρ)))] := by simpa using ih.weaken
    apply select (by omega) (primitive_at hd hf (.var 0)) h
    intro ρ
    rw [peak]
    rcases max_choice (ρ 0) (peak (tail ρ)) with e|e
    · exact .inl (le_of_eq (congrArg f e))
    · exact .inr (le_of_eq (congrArg f e))

theorem Small.suffices (h : Small F) (hd : 2 ≤ d) : Pr d [need F] := by
  obtain ⟨p,hp,hh⟩ := h
  exact lower (by omega) (primitive_peak hd hp n) (fun ρ => hh ρ _ (le_peak ρ))

#print axioms Small.suffices
end GCut.Syntax.Rise
