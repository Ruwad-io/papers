import ThreeColourProofs.UniformRiseDecode
import ThreeColourProofs.UniformRiseBalance

/-!
The additional calls depend on two variables only. By renaming, one height suffices in all
environments.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

variable {d n b : ℕ}

def localMax (x : ℕ) := Nat.pair (addCode x x) x

theorem addCode_mono {i j x : ℕ} (hi : i ≤ x) (hj : j ≤ x) :
    addCode i j ≤ addCode x x :=
  Nat.succ_le_succ (pair_le hi (Nat.succ_le_succ hj))

theorem backCode_le {i x : ℕ} (hi : i ≤ x) : backCode i ≤ addCode x x :=
  Nat.succ_le_succ (pair_le hi (Nat.zero_le _))

theorem localMax_ge (x : ℕ) : x ≤ localMax x := Nat.right_le_pair ..

theorem localMax_mono : Monotone localMax :=
  fun _ _ h => pair_le (addCode_mono h h) h

theorem localMax_prim : Primrec localMax := by
  have one : Primrec (fun x : ℕ => x+1) :=
    Primrec.nat_add.comp Primrec.id (Primrec.const 1)
  exact Primrec₂.natPair.comp
    (Primrec.nat_add.comp (Primrec₂.natPair.comp Primrec.id one) (Primrec.const 1)) Primrec.id

def LocalCost (d b : ℕ) : Prop :=
  ∀ {n} (i j : Fin n) (w : Amount n), (∀ ρ, w ρ ≤ localMax (max (ρ i) (ρ j))) →
    U d b [need w]

theorem local_cost : ∃ C, ∀ {d : ℕ}, 2 ≤ d → LocalCost d C := by
  obtain ⟨l,hl⟩ := cheap_absolute localMax_prim
  refine ⟨l+4,?_⟩
  intro d hd n i j w hw
  let V : Amount 2 := fun ρ => localMax (max (ρ 0) (ρ 1))
  have p := hl hd (k := 0) V
    (fun _ _ hρ => localMax_mono (max_le (hρ.2 0) (hρ.2 1))) (by decide)
  let f : Fin 2 → Fin n := fun u => if u = 0 then i else j
  let W : Amount n := fun ρ => localMax (max (ρ i) (ρ j))
  have hp : U d l [need W] := by
    have hh := ren_proof p f
    simpa [ren,V,W,pull,f] using hh
  refine U.up (U.cut (by omega : 1 ≤ d) (need_pos W) ?_ (List.Subset.refl _)
    hp (need_smaller hw)) (by omega)
  simp [List.cons_subset]

theorem LocalCost.raise (h : LocalCost d b) {c : ℕ} (hc : b ≤ c) : LocalCost d c :=
  fun i j w hw => U.up (h i j w hw) hc

theorem LocalCost.one (h : LocalCost d b) {w : Amount (n+1)}
    (hw : ∀ ρ, w ρ ≤ localMax (ρ 0)) : U d b [need w] :=
  h 0 0 w (by simpa using hw)

theorem LocalCost.pair (h : LocalCost d b) : PairCost d n b := by
  intro i hi
  apply h.one
  intro ρ
  exact pair_le (hi.trans (Nat.succ_pos _)) le_rfl

end
#print axioms local_cost
#print axioms LocalCost.pair
end GCut.Syntax.Rise.Uniform
