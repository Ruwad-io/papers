import ThreeColourProofs.CutRiseBase

/-! Changing the names of all the free variables in a derivation. -/
namespace GCut.Syntax.Rise
variable {d n m k t l s : ℕ}

def pull (f : Fin n → Fin k) (ρ : Env k) : Env n := ρ ∘ f
def liftName (f : Fin n → Fin k) : Fin (n+1) → Fin (k+1) :=
  Fin.cases 0 (fun i => (f i).succ)

@[simp] theorem tail_pull (f : Fin n → Fin k) (ρ : Env (k+1)) :
    tail (pull (liftName f) ρ) = pull f (tail ρ) := by
  funext i
  simp [pull,tail,liftName]

@[simp] theorem pull_head (f : Fin n → Fin k) (ρ : Env (k+1)) :
    pull (liftName f) ρ 0 = ρ 0 := rfl

@[simp] theorem pull_push (f : Fin n → Fin k) (ρ : Env k) (i : ℕ) :
    pull (liftName f) (push i ρ) = push i (pull f ρ) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [pull,liftName]

theorem lift_comp (σ : Env m → Env n) (τ : Env k → Env m) :
    (fun ρ => liftEnv σ (liftEnv τ ρ)) = liftEnv (fun ρ => σ (τ ρ)) := by
  funext ρ
  simp [liftEnv]

theorem reindex_comp (A : Formula n) (σ : Env m → Env n) (τ : Env k → Env m) :
    (A.reindex σ).reindex τ = A.reindex (fun ρ => σ (τ ρ)) := by

  induction A generalizing m k with
  | atom R => rfl
  | ex B ih => rw [Formula.reindex,Formula.reindex,Formula.reindex,ih,lift_comp]
  | all B ih => rw [Formula.reindex,Formula.reindex,Formula.reindex,ih,lift_comp]

def ren (f : Fin n → Fin k) (A : Formula n) : Formula k := A.reindex (pull f)
def rt (f : Fin n → Fin k) : Term n → Term k
  | .zero => .zero
  | .var i => .var (f i)
  | .succ u => .succ (rt f u)

@[simp] theorem rt_depth (f : Fin n → Fin k) (u : Term n) : (rt f u).depth = u.depth := by
  induction u <;> simp_all [rt,Term.depth]

@[simp] theorem rt_eval (f : Fin n → Fin k) (u : Term n) (ρ : Env k) :
    (rt f u).eval ρ = u.eval (pull f ρ) := by
  induction u <;> simp_all [rt,Term.eval,pull]

theorem pull_lift (f : Fin n → Fin k) : liftEnv (pull f) = pull (liftName f) := by
  funext ρ i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [pull,liftName,liftEnv,tail]

@[simp] theorem ren_ex (f : Fin n → Fin k) (B : Formula (n+1)) :
    ren f (.ex B) = .ex (ren (liftName f) B) := by simp [ren,Formula.reindex,pull_lift]

@[simp] theorem ren_all (f : Fin n → Fin k) (B : Formula (n+1)) :
    ren f (.all B) = .all (ren (liftName f) B) := by simp [ren,Formula.reindex,pull_lift]

@[simp] theorem ren_dual (f : Fin n → Fin k) (A : Formula n) :
    ren f A.dual = (ren f A).dual := dual_reindex _ _

@[simp] theorem ren_weaken (f : Fin n → Fin k) (A : Formula n) :
    ren (liftName f) A.weaken = (ren f A).weaken := by
  simp [ren,weaken_reindex,reindex_comp]

@[simp] theorem ren_inst (f : Fin n → Fin k) (B : Formula (n+1)) (u : Term n) :
    ren f (B.inst u) = (ren (liftName f) B).inst (rt f u) := by
  simp [ren,inst_reindex,reindex_comp]

@[simp] theorem ren_inc (f : Fin n → Fin k) (B : Formula (n+1)) :
    ren (liftName f) B.inc = (ren (liftName f) B).inc := by
  simp [ren,inc_reindex,reindex_comp]

@[simp] theorem ren_map (f : Fin n → Fin k) (Γ : Seqn n) :
    (Γ.map Formula.weaken).map (ren (liftName f)) = (Γ.map (ren f)).map Formula.weaken := by
  simp [List.map_map,Function.comp_def]

theorem ren_pos {A : Formula n} (hp : Positive s A) (f : Fin n → Fin k) :
    Positive s (ren f A) := by
  induction hp generalizing k with
  | atom R => exact .atom _
  | ex _ ih =>
    rw [ren_ex]
    exact .ex (by simpa using ih (liftName f))

theorem ren_proof {Γ : Seqn n} (p : Z d t l Γ) (f : Fin n → Fin k) :
    Z d t l (Γ.map (ren f)) := by
  induction p generalizing k with
  | ax h =>
    apply Z.ax
    intro ρ
    obtain ⟨R,hR,hr⟩ := h (pull f ρ)
    exact ⟨R ∘ pull f,List.mem_map.mpr ⟨_,hR,rfl⟩,hr⟩
  | rep hb hs _ ih =>
    exact .rep hb (List.map_subset _ hs) (ih f)
  | @ex _ _ _ _ _ B u he hu hb hs _ ih =>
    apply Z.ex (A := ren (liftName f) B) (u := rt f u) _ (by simpa using hu) hb _ (ih f)
    · exact List.mem_map.mpr ⟨_,he,ren_ex ..⟩
    · simpa only [List.map_cons,ren_inst] using List.map_subset (ren f) hs
  | @all _ _ _ _ _ B he hb hs _ ih =>
    apply Z.all (A := ren (liftName f) B) _ hb _ (ih (liftName f))
    · exact List.mem_map.mpr ⟨_,he,ren_all ..⟩
    · simpa only [List.map_cons,ren_map] using List.map_subset (ren (liftName f)) hs
  | cut hs hp hb hc hl hr _ _ il ir =>
    apply Z.cut hs (ren_pos hp f) hb hc _ _ (il f) (ir f)
    · exact List.map_subset (ren f) hl
    · simpa only [List.map_cons,ren_dual] using List.map_subset (ren f) hr
  | @ind _ _ _ _ _ _ _ _ B u hs hp hu he hb hc hl hr _ _ il ir =>
    apply Z.ind (u := rt f u) hs (ren_pos hp (liftName f)) (by simpa using hu) _ hb hc
      _ _ (il f) (ir (liftName f))
    · exact List.mem_map.mpr ⟨_,he,ren_inst ..⟩
    · simpa only [List.map_cons,ren_inst,rt] using List.map_subset (ren f) hl
    · simpa only [List.map_cons,ren_dual,ren_inc,ren_map] using List.map_subset (ren (liftName f)) hr

theorem Pr.weaken {Γ : Seqn n} (h : Pr d Γ) : Pr d (Γ.map Formula.weaken) := by
  obtain ⟨l,t,H⟩ := h
  exact Pr.ofZ (ren_proof H Fin.succ)

#print axioms ren_proof
#print axioms Pr.weaken
end GCut.Syntax.Rise
