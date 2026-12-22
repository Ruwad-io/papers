import ThreeColourProofs.RelGrowTower

/-!
Explicit cost of the rules of Z. The allowed terms always have depth at most one. The length of
a derivation with two premises is here the maximum of the lengths plus one.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

variable {d n s l b c : ℕ} {Γ Δ Λ : Seqn n} {A : Formula n}
    {B : Formula (n+1)} {Ξ : Seqn (n+1)}

abbrev U (d l : ℕ) {n : ℕ} (Γ : Seqn n) := Z d 1 l Γ

theorem U.up (p : U d b Γ) (h : b ≤ l) : U d l Γ := by
  rcases h.eq_or_lt with rfl|hle
  · exact p
  · exact .rep hle (List.Subset.refl _) p

theorem U.side (inc : Δ ⊆ Γ) (p : U d b Δ) : U d (b+1) Γ :=
  .rep (by omega) inc p

theorem U.ex (u : Term n) (hu : u.depth ≤ 1) (he : Formula.ex B ∈ Γ)
    (inc : Δ ⊆ B.inst u :: Γ) (p : U d b Δ) : U d (b+1) Γ :=
  Z.ex he hu (by omega) inc p

theorem U.all (he : Formula.all B ∈ Γ) (inc : Ξ ⊆ B :: Γ.map Formula.weaken)
    (p : U d b Ξ) : U d (b+1) Γ :=
  Z.all he (by omega) inc p

theorem U.cut (hs : s ≤ d) (hp : Positive s A)
    (il : Δ ⊆ A :: Γ) (ir : Λ ⊆ A.dual :: Γ)
    (sl : U d b Δ) (sr : U d c Λ) : U d (max b c+1) Γ :=
  Z.cut hs hp (by omega) (by omega) il ir sl sr

theorem U.ind (v : Term n) (hu : v.depth ≤ 1) (hs : s ≤ d) (hp : Positive s B)
    (he : B.inst v ∈ Γ) (il : Δ ⊆ B.inst .zero :: Γ)
    (ir : Ξ ⊆ B.dual :: B.inc :: Γ.map Formula.weaken)
    (sl : U d b Δ) (sr : U d c Ξ) : U d (max b c+1) Γ :=
  Z.ind hs hp hu he (by omega) (by omega) il ir sl sr

theorem swap {B' : Formula n} (p : U d l [A, B']) : U d (l+1) [B', A] := by
  apply U.side _ p
  simp [List.cons_subset]

theorem U.weaken (p : U d l Γ) : U d l (Γ.map Formula.weaken) := ren_proof p Fin.succ

end
#print axioms U.cut
#print axioms U.ind
#print axioms U.weaken
end GCut.Syntax.Rise.Uniform
