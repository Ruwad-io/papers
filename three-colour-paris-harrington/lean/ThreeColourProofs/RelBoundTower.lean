import ThreeColourProofs.RelBoundLibrary

/-!
The free input parameter can be replaced by the fixed shift x+1, charged to the number of the
tower. At zero all towers have the value g.run 0. So a shift by one is necessary in general.
-/
namespace DescentPH.Seed
noncomputable section

variable (g : Seed) {h k l x r i j : ℕ}

theorem fast_same {a : family h k} {b : family h l} (ab : Same a b) :
    g.fast a = g.fast b := by
  induction a using WellFoundedLT.induction generalizing b with
  | ind a ih =>
    funext y
    have H := ab.step_match y
    cases ha : step a y with
    | none =>
      cases hb : step b y with
      | none => rw [g.zero ha,g.zero hb]
      | some p =>
        rw [ha,hb] at H
        exact False.elim H
    | some p =>
      obtain ⟨a',u⟩ := p
      cases hb : step b y with
      | none =>
        rw [ha,hb] at H
        exact False.elim H
      | some p =>
        obtain ⟨b',v⟩ := p
        rw [ha,hb] at H
        obtain ⟨rfl,heq⟩ := H
        rw [g.step_eq ha,g.step_eq hb,ih _ (step_lt ha) heq]

theorem fast_at_zero (a : family h k) : g.fast a 0 = g.run 0 := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    cases hs : step a 0 with
    | none => exact g.zero hs
    | some p =>
      obtain ⟨b,flag⟩ := p
      rw [g.step_eq hs]
      cases flag <;> exact ih b (step_lt hs)

@[simp] theorem endPoint_at_zero (r k : ℕ) : g.endPoint r k 0 = g.run 0 := by
  cases r with
  | zero => rfl
  | succ h => exact g.fast_at_zero _

theorem endPoint_step (hr : 2 ≤ r) (k x : ℕ) :
    (g.endPoint r k)^[x+1] x ≤ g.endPoint r (k+1) x := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  by_cases hx : x = 0
  · subst x
    simp
  obtain ⟨a,ha,hs⟩ := tower_first (h+1) (k+1) x (by omega)
  obtain ⟨b,hb,hb'⟩ := tower_descent h k x (by omega)
  change (g.fast (tower (h+1) k))^[x+1] x ≤ g.fast (tower (h+1) (k+1)) x
  rw [← g.succ hb',g.limit ha,g.fast_same hs]
  exact g.bound hb

theorem endPoint_level (hr : 2 ≤ r) (hij : i ≤ j) (x : ℕ) :
    g.endPoint r i x ≤ g.endPoint r j x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have H := iterates_mono (f := g.endPoint r j)
      (fun y => (g.endPoint_grow r j y).le) x (show 1 ≤ x+1 by omega)
    exact ih.trans (H.trans (g.endPoint_step hr j x))

theorem endPoint_absorb_one (hr : 2 ≤ r) (k : ℕ) (hx : 1 ≤ x) :
    g.endPoint r k (x+1) ≤ g.endPoint r (k+1) x := by
  have H := iterates_mono (f := g.endPoint r k)
    (fun y => (g.endPoint_grow r k y).le) x (show 2 ≤ x+1 by omega)
  exact ((g.endPoint_strict r k).monotone (g.endPoint_grow r k x)).trans
    (H.trans (g.endPoint_step hr k x))

theorem endPoint_absorb (hr : 2 ≤ r) (k b : ℕ) (hx : 1 ≤ x) :
    g.endPoint r k (x+b) ≤ g.endPoint r (k+b) x := by
  induction b generalizing k with
  | zero => exact le_rfl
  | succ b ih =>
    rw [← Nat.add_assoc,show k+b.succ = k+1+b by omega]
    exact (g.endPoint_absorb_one hr k (by omega : 1 ≤ x+b)).trans (ih _)

end
#print axioms endPoint_at_zero
#print axioms endPoint_step
#print axioms endPoint_absorb
end DescentPH.Seed
