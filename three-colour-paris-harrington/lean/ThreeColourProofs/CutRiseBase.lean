import ThreeColourProofs.CutLibraryAck

/-!
The derived rules forget the two numerical costs for a while. Each proof is still one finite
derivation of Z, of fixed rank.
-/
namespace GCut.Syntax.Rise

variable {d n s t l : ℕ} {Γ Δ Λ : Seqn n} {A : Formula n}
    {B : Formula (n+1)} {Ξ : Seqn (n+1)}

def Pr (d : ℕ) {n : ℕ} (Γ : Seqn n) : Prop := ∃ l t, Z d t l Γ

theorem Pr.ofZ (h : Z d t l Γ) : Pr d Γ := ⟨_,_,h⟩

theorem Pr.ax (h : ∀ ρ : Env n, ∃ R : Env n → Prop, Formula.atom R ∈ Γ ∧ R ρ) :
    Pr d Γ := ⟨0,0,.ax h⟩

theorem Pr.side (inc : Δ ⊆ Γ) (p : Pr d Δ) : Pr d Γ := by
  obtain ⟨b,t,p⟩ := p
  exact ⟨b+1,t,.rep (by omega) inc p⟩

theorem Pr.ex (u : Term n) (he : Formula.ex B ∈ Γ)
    (inc : Δ ⊆ B.inst u :: Γ) (p : Pr d Δ) : Pr d Γ := by
  obtain ⟨b,t,p⟩ := p
  exact ⟨b+1,max t u.depth,.ex he (le_max_right ..) (by omega) inc
    (p.term_mono (le_max_left ..))⟩

theorem Pr.all (he : Formula.all B ∈ Γ) (inc : Ξ ⊆ B :: Γ.map Formula.weaken)
    (p : Pr d Ξ) : Pr d Γ := by
  obtain ⟨b,t,p⟩ := p
  exact ⟨b+1,t,.all he (by omega) inc p⟩

theorem Pr.cut (hs : s ≤ d) (hp : Positive s A)
    (il : Δ ⊆ A :: Γ) (ir : Λ ⊆ A.dual :: Γ)
    (sl : Pr d Δ) (sr : Pr d Λ) : Pr d Γ := by
  obtain ⟨l,t,pl⟩ := sl
  obtain ⟨k,u,pr⟩ := sr
  exact ⟨max l k+1,max t u,.cut hs hp (by omega) (by omega) il ir
    (pl.term_mono (le_max_left ..)) (pr.term_mono (le_max_right ..))⟩

theorem Pr.ind (v : Term n) (hs : s ≤ d) (hp : Positive s B) (he : B.inst v ∈ Γ)
    (il : Δ ⊆ B.inst .zero :: Γ) (ir : Ξ ⊆ B.dual :: B.inc :: Γ.map Formula.weaken)
    (sl : Pr d Δ) (sr : Pr d Ξ) : Pr d Γ := by
  obtain ⟨l,t,pl⟩ := sl
  obtain ⟨k,u,pr⟩ := sr
  refine ⟨max l k+1,max v.depth (max t u),.ind hs hp (le_max_left ..) he
    (by omega) (by omega) il ir (pl.term_mono ?_) (pr.term_mono ?_)⟩ <;> omega

theorem swap {B' : Formula n} (p : Pr d [A, B']) : Pr d [B', A] := by
  apply Pr.side _ p
  simp [List.cons_subset]

theorem inst_reindex (B : Formula (n+1)) (v : Term n) :
    B.inst v = B.reindex (fun ρ => push (v.eval ρ) ρ) := by
  unfold Formula.inst Formula.subst
  congr 1
  funext ρ i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [Term.eval]

theorem inc_reindex (B : Formula (n+1)) :
    B.inc = B.reindex (fun ρ => push (ρ 0+1) (tail ρ)) := by
  unfold Formula.inc Formula.subst
  congr 1
  funext ρ i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [Term.eval,tail]

theorem weaken_reindex (A : Formula n) : A.weaken = A.reindex tail := rfl

variable {k : ℕ}

@[simp] theorem dual_reindex (A : Formula n) (σ : Env k → Env n) :
    A.dual.reindex σ = (A.reindex σ).dual := by
  induction A generalizing k with
  | atom R => rfl
  | ex B ih => simp [Formula.dual,Formula.reindex,ih]
  | all B ih => simp [Formula.dual,Formula.reindex,ih]

@[simp] theorem weaken_dual (A : Formula n) : A.dual.weaken = A.weaken.dual :=
  dual_reindex A tail

@[simp] theorem inst_dual (B : Formula (n+1)) (u : Term n) :
    B.dual.inst u = (B.inst u).dual := by rw [inst_reindex,inst_reindex,dual_reindex]

@[simp] theorem inc_dual (B : Formula (n+1)) :
    B.dual.inc = B.inc.dual := by rw [inc_reindex,inc_reindex,dual_reindex]

@[simp] theorem tail_lift (σ : Env k → Env n) (ρ : Env (k+1)) :
    tail (liftEnv σ ρ) = σ (tail ρ) := tail_push _ _

@[simp] theorem zero_lift (σ : Env k → Env n) (ρ : Env (k+1)) :
    liftEnv σ ρ 0 = ρ 0 := rfl

#print axioms Pr.ind
#print axioms Pr.cut
#print axioms dual_reindex
end GCut.Syntax.Rise
