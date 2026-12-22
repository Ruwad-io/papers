import ThreeColourProofs.RelGrowOracle

/-!
For any finite library, a derivable majorant makes its entire fixed-rank
hierarchy available. For a single total relation the base can be chosen
canonically, without decidability, functionality or a growth bound on Q.
-/
namespace GCut.Syntax
open DescentPH Rise
noncomputable section

variable {d r : ℕ} {P Q : Rule} {L : List Rule} {p : ℕ → ℕ}

theorem seeded_suffices (hr : 2 ≤ r) (hd : r ≤ d) (g : Seed)
    (hg : Pr d (major (fun _ : Env 0 => g.run) :: L.map (fun R => (law R).dual)))
    (k : ℕ) (hp : Nat.Primrec p)
    (hP : ∀ x, ∃ y ≤ g.endPoint r k (p x), P x y) :
    ∃ l t, Z d t l (relative P L) := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  have hd' := hr.trans hd
  have ht := Pr.apply_rate hd' hg (seeded_tower g hd k)
  have hc := Pr.chain hd' (fun _ => (g.endPoint_strict (h+2) k).monotone)
    (Pr.side (List.cons_subset_cons _ (List.nil_subset _)) (primitive_major hd' hp)) ht
  obtain ⟨l,t,H⟩ := hc
  have hh : Z d t l (relative (fun x y => g.endPoint (h+2) k (p x) ≤ y) L) := H
  refine ⟨_,_,Z.dominate (L := L) (P := fun x y => g.endPoint (h+2) k (p x) ≤ y)
    (Q := P) hd' hh ?_⟩
  intro x b hxb
  obtain ⟨y,hy,hQ⟩ := hP x
  exact ⟨y,hy.trans hxb,hQ⟩

theorem reply_suffices (hd : 2 ≤ d) (hQ : ∀ i, ∃ y, Q i y)
    (H : ∃ k ≥ 1, ∃ p, Nat.Primrec p ∧
      ∀ x, ∃ y ≤ (replySeed hQ).endPoint d k (p x), P x y) :
    ∃ l t, Z d t l (relative P [Q]) := by
  obtain ⟨k,_,p,hp,hP⟩ := H
  exact seeded_suffices hd le_rfl (replySeed hQ) (L := [Q]) (oracle_major hd hQ) k hp hP

theorem reply_library (hd : 2 ≤ d) (hQ : ∀ i, ∃ y, Q i y)
    (q : Pr d (relative Q L))
    (H : ∃ k ≥ 1, ∃ p, Nat.Primrec p ∧
      ∀ x, ∃ y ≤ (replySeed hQ).endPoint d k (p x), P x y) :
    ∃ l t, Z d t l (relative P L) := by
  apply Pr.cut hd (dual_law_rank Q) _ _ (reply_suffices hd hQ H) q
  · simp [relative,List.cons_subset]
  · rw [Formula.dual_dual]
    exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))

end
#print axioms seeded_suffices
#print axioms reply_suffices
#print axioms reply_library
end GCut.Syntax
