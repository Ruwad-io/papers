import ThreeColourProofs.UniformRiseMajor

/-!
A single primitive recursive bound can serve all bounded choices of a family at once. The
parameter k is never a term of depth k. Its cost in height is at most k+2.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

variable {d n k l b c : ℕ} {F G H : Amount n}

theorem need_succ (F : Amount n) :
    U d 2 [(need F).dual,need (fun ρ => F ρ+1)] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0
  apply U.all (B := .atom R) (.head _) (Ξ := [.atom R,(need (fun ρ => F ρ+1)).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [need_weaken]
  let S : Env (n+2) → Prop := fun ρ => F (tail (tail ρ))+1 ≤ ρ 0
  let A := (.atom S : Formula (n+2)).inst (.succ (.var 0))
  apply U.ex (B := .atom S) (.succ (.var 0)) (by simp [Term.depth]) (.tail _ (.head _)) (Δ := [A,.atom R])
  · simp [List.cons_subset,A]
  unfold A
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  by_cases hh : F (tail ρ) ≤ ρ 0
  · exact ⟨_,.head _,by simpa [S,Term.eval] using Nat.succ_le_succ hh⟩
  · exact ⟨_,.tail _ (.head _),hh⟩

theorem lower_guard (hd : 1 ≤ d) (p : U d l [need F]) {R : Env n → Prop}
    (h : ∀ ρ, ¬ R ρ → G ρ ≤ F ρ) :
    U d (max l 2+1) [need G,.atom R] := by
  apply U.cut hd (need_pos F) _ (List.Subset.refl _) p (need_guard h)
  simp [List.cons_subset]

theorem select (hd : 1 ≤ d) (p : U d b [need F]) (q : U d c [need G])
    (h : ∀ ρ, H ρ ≤ F ρ ∨ H ρ ≤ G ρ) :
    U d (max (max b c) 2+2) [need H] := by
  let R : Env n → Prop := fun ρ => H ρ ≤ G ρ
  have sl : U d (max b 2+1) [need H,.atom R] := lower_guard hd p (fun ρ hx => (h ρ).resolve_right hx)
  have sr : U d (max c 2+1) [need H,(Formula.atom R).dual] :=
    lower_guard hd q (fun _ hx => not_not.mp hx)
  rw [show max (max b c) 2+2 = max (max b 2+1) (max c 2+1)+1 by omega]
  apply U.cut (Nat.zero_le d) (.atom R) _ _ sl sr <;> simp [List.cons_subset]

theorem numeral (hd : 1 ≤ d) (k : ℕ) : U d (k+2) [need (fun _ : Env n => k)] := by
  induction k with
  | zero =>
    exact U.up (need_of_term .zero (by simp [Term.depth]) (fun _ => le_rfl)) (by decide)
  | succ k ih =>
    refine U.up (U.cut hd (need_pos (fun _ => k)) ?_ (List.Subset.refl _)
      ih (need_succ _)) (by omega)
    simp [List.cons_subset]

theorem threshold (hd : 1 ≤ d) (k n : ℕ) :
    U d (2*n+k+2) [need (fun ρ : Env n => max k (peak ρ))] := by
  induction n with
  | zero => simpa [peak] using (numeral (n := 0) hd k)
  | succ n ih =>
    have hh : U d (2*n+k+2) [need (fun ρ : Env (n+1) => max k (peak (tail ρ)))] := by
      simpa using U.weaken ih
    have hv : U d 1 [need (fun ρ : Env (n+1) => ρ 0)] :=
      need_of_term (.var 0) (by simp [Term.depth]) (fun _ => le_rfl)
    apply U.up (select hd hv hh _) (by omega)
    intro ρ
    rw [peak]
    omega

def Room (k : ℕ) (ρ : Env n) (x : ℕ) := k ≤ x ∧ ∀ i, ρ i ≤ x

theorem Room.tail {ρ : Env (n+1)} {x : ℕ} (h : Room k ρ x) :
    Room k (Syntax.tail ρ) x := ⟨h.1,fun i => h.2 i.succ⟩

/-- The constant l does not depend on k, on the number of variables or on F. -/
theorem affordable (hd : 2 ≤ d) {p : ℕ → ℕ} (hp : Primrec p) :
    ∃ l, ∀ {k n} (F : Amount n), (∀ ρ x, Room k ρ x → F ρ ≤ p x) →
      U d (l+2*n+k) [need F] := by
  obtain ⟨b,hb⟩ := Z.primitive_bound (Q := fun x y => p x ≤ y) hd (Primrec.nat_iff.mp hp)
    (fun x => ⟨p x,le_rfl,le_rfl⟩)
  have lift (n : ℕ) : U d b [major (fun _ : Env n => p)] := by
    induction n with
    | zero => exact hb
    | succ n ih => simpa using U.weaken ih
  refine ⟨b+6,?_⟩
  intro k n F hf
  let X : Amount n := fun ρ => max k (peak ρ)
  let R : Rate n := fun _ => p
  have hr : U d 4 [(need X).dual,need F,(major R).dual] := by
    apply use_result
    intro ρ i hi
    exact hf _ _ ⟨le_of_max_le_left hi,fun j => (le_peak _ j).trans (le_of_max_le_right hi)⟩
  have hu : U d (max (2*n+k+2) 4+1) [need F,(major R).dual] := by
    apply U.cut (by omega : 1 ≤ d) (need_pos X) _ (List.Subset.refl _)
      (threshold (by omega) k n) hr
    simp [List.cons_subset,X]
  refine U.up (U.cut hd (major_neg R) ?_ ?_ hu (lift n)) (by omega)
  · simp [List.cons_subset]
  · simp [List.cons_subset,R]

end
#print axioms threshold
#print axioms affordable
end GCut.Syntax.Rise.Uniform
