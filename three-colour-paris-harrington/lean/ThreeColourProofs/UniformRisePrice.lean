import ThreeColourProofs.UniformRisePeak

/-!
A cut by doubling suffices to obtain 2^h in height h+O(1). This proof and the one for the
maximum of the parameters run in parallel.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

variable {d n b h : ℕ}

theorem transfer (hd : 2 ≤ d) {p : ℕ → ℕ} (hp : Primrec p) :
    ∃ b, ∀ {n} (F G : Amount n), (∀ ρ i, F ρ ≤ i → G ρ ≤ p i) →
      U d b [(need F).dual,need G] := by
  obtain ⟨b,hb⟩ := Z.primitive_bound (Q := fun x y => p x ≤ y) hd (Primrec.nat_iff.mp hp)
    (fun x => ⟨p x,le_rfl,le_rfl⟩)
  have lift (n : ℕ) : U d b [major (fun _ : Env n => p)] := by
    induction n with
    | zero => exact hb
    | succ n ih => simpa using U.weaken ih
  refine ⟨max 4 b+1,?_⟩
  intro n F G h
  let R : Rate n := fun _ => p
  have hh : U d 4 [(need F).dual,need G,(major R).dual] := use_result h
  apply U.cut hd (major_neg R) _ _ hh (lift n)
  · simp [List.cons_subset]
  · simp [List.cons_subset,R]

theorem powers (hd : 2 ≤ d) :
    ∃ b, ∀ n h, U d (b+h) [need (fun _ : Env n => 2^h)] := by
  obtain ⟨b,hb⟩ := transfer hd (Primrec.nat_mul.comp Primrec.id (Primrec.const 2))
  refine ⟨b+1,?_⟩
  intro n h
  induction h with
  | zero =>
    exact U.up (need_of_term (.succ .zero) (by simp [Term.depth]) (fun _ => le_rfl)) (by omega)
  | succ h ih =>
    let F : Amount n := fun _ => 2^h
    let G : Amount n := fun _ => 2^(h+1)
    have hh := hb F G (fun _ i hi => by
      change 2^h ≤ i at hi
      change 2^(h+1) ≤ i*2
      rw [pow_succ]
      omega)
    refine U.up (U.cut (by omega : 1 ≤ d) (need_pos F) ?_ (List.Subset.refl _)
      ih hh) (by omega)
    simp [F,List.cons_subset]

theorem short_threshold (hd : 2 ≤ d) :
    ∃ b, ∀ {k n h : ℕ}, k ≤ 2^h → n ≤ 2^h →
      U d (b+h) [need (fun ρ : Env n => max k (peak ρ))] := by
  obtain ⟨b,hb⟩ := powers hd
  refine ⟨b+4,?_⟩
  intro k n h hk hn
  apply U.up (select (by omega : 1 ≤ d) (hb n h) (peak_short hn) _) (by omega)
  intro ρ
  omega

theorem cheap (hd : 2 ≤ d) {p : ℕ → ℕ} (hp : Primrec p) :
    ∃ l, ∀ {k n} (F : Amount n), (∀ ρ x, Room k ρ x → F ρ ≤ p x) → n ≤ 2*k+4 →
      U d (l+Nat.clog 2 (k+1)) [need F] := by
  obtain ⟨a,ha⟩ := short_threshold hd
  obtain ⟨b,hb⟩ := transfer hd hp
  refine ⟨a+b+3,?_⟩
  intro k n F hf hn
  let X : Amount n := fun ρ => max k (peak ρ)
  have hh : 2*k+4 ≤ 2^(Nat.clog 2 (k+1)+2) := by
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
    omega
  have hh' := ha (k := k) (by omega : k ≤ 2^(Nat.clog 2 (k+1)+2)) (hn.trans hh)
  have hx := hb X F (fun ρ i hi =>
    hf _ _ ⟨le_of_max_le_left hi,fun j => (le_peak _ j).trans (le_of_max_le_right hi)⟩)
  refine U.up (U.cut (by omega : 1 ≤ d) (need_pos X) ?_ (List.Subset.refl _) hh' hx) (by omega)
  simp [List.cons_subset,X]

end
#print axioms transfer
#print axioms powers
#print axioms cheap
end GCut.Syntax.Rise.Uniform
