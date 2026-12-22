import ThreeColourProofs.RamseyUpperHardy
import ThreeColourProofs.PHCosts

/-!
Length theorem for a consecutive interval of controlled Cantor labels.
An arbitrary primitive recursive majorant only changes the input
primitive recursively and costs one unit at the bottom of the tower.
-/
namespace GPalette.Upper
open DescentPH GCut Finset
noncomputable section

variable {g p : ℕ → ℕ} {h k q m N : ℕ} {a : family (h+2) k}

def space (g : ℕ → ℕ) (u x : ℕ) := g x*g x + g x + u + x + 1

theorem space_pr (hg : Primrec g) (f t : ℕ → ℕ) (hf : Primrec f) (ht : Primrec t) :
    Primrec (fun x => space g (f x) (t x)) := by
  have H := hg.comp ht
  have S := Primrec.nat_add.comp (Primrec.nat_mul.comp H H) H
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp S hf) ht)
    (Primrec.const 1)

structure Clock (g : ℕ → ℕ) (q : ℕ) where
  shift : ℕ
  time : ℕ → ℕ
  pr : Nat.Primrec time
  ahead : ∀ x, x < time x
  initial : ∀ x, q+shift ≤ time x
  norm : ∀ x, g x+shift+1 ≤ time x
  terms : ∀ x, g x*g x ≤ time x
  tick : ∀ x, time (x+1) ≤ ff shift (time x)

theorem clock_exists (q : ℕ) (hg : Monotone g) (hp : Primrec g) :
    Nonempty (Clock g q) := by
  have hf := space_pr hp id (fun x => x+1) Primrec.id
    (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
  obtain ⟨i,hi⟩ := exists_lt_ack_of_nat_primrec (Primrec.nat_iff.mp hf)
  let p := space g (q+i)
  refine ⟨⟨i,p,Primrec.nat_iff.mp (space_pr hp _ _ (Primrec.const _) Primrec.id),
    fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩⟩
  · unfold p space; omega
  · unfold p space; omega
  · unfold p space; omega
  · unfold p space; omega
  have hx : x ≤ p x := by unfold p space; omega
  have hq : q+i ≤ p x := by unfold p space; omega
  have hj : g (x+1) ≤ g (p x+1) := hg (Nat.succ_le_succ hx)
  have hl := Nat.mul_self_le_mul_self hj
  calc
    p (x+1) ≤ space g (p x) (p x+1) := by unfold p space at *; omega
    _ ≤ ack i (p x) := (hi _).le
    _ ≤ ff i (p x) := ack_below _ _ (by unfold p space; omega)

theorem duration (C : Clock g q) {m : ℕ} {a : family (h+2) k} (H : Trace norm g a (Ico m N)) :
    N < hardy C.shift a (C.time m) := by
  by_cases hm : m < N
  · obtain ⟨w,hw⟩ := H
    obtain ⟨hb,hn,_⟩ := hw m (mem_Ico.mpr ⟨le_rfl,hm⟩)
    have ht : Trace norm g (w m) (Ico (m+1) N) := by
      have sub : Ico (m+1) N ⊆ Ico m N := by
        intro j hj
        exact mem_Ico.mpr ⟨(Nat.le_succ m).trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩
      refine ⟨w,fun i hi => ?_⟩
      obtain ⟨_,ni,di⟩ := hw i (sub hi)
      exact ⟨di m (mem_Ico.mpr ⟨le_rfl,hm⟩) (mem_Ico.mp hi).1,ni,fun j hj => di _ (sub hj)⟩
    have hu := (mass_le (w m)).trans ((Nat.mul_self_le_mul_self hn).trans (C.terms m))
    have step := hardy_drop (i := C.shift) hb
      (le_trans (Nat.succ_le_succ (Nat.add_le_add_right hn _)) (C.norm m)) hu
    exact (duration C ht).trans_le (((hardy_bounds _ _).1 (C.tick m)).trans step)
  · exact ((le_of_not_gt hm).trans_lt (C.ahead _)).trans_le ((hardy_bounds _ _).2 _)
termination_by N-m
decreasing_by omega

theorem duration_reserve (C : Clock g q) (H : Trace norm g (reserve q (h+2)) (Ico m N)) :
    N < fast (plus (reserve q (h+1)) C.shift) (C.time m) := by
  have hd := duration C H
  change N < hardy C.shift
    (appendTerm (nilCNF (h+2) (q+2)) (reserve q (h+1)) 1) (C.time m) at hd
  rwa [hardy_app (high_nil _),hardy_nil] at hd

theorem ceiling_shift (hq : 1 ≤ q) {i t : ℕ} (ht : q+i ≤ t) (h : ℕ) :
    fast (plus (reserve q (h+1)) i) t ≤ endPoint (h+2) (q+1) t := by
  have hlt : plus (reserve q (h+1)) i < tower (h+1) (q+1) := by
    rw [← peak_tower]
    exact gap_at_power (peak_strict (show ofNatK q (by omega : q < q+2) < tower 0 (q+1)
      from show q < q+1 by omega) h) _
  have hn := (norm_plus (reserve q (h+1)) i).trans
    ((Nat.add_le_add_right (norm_reserve hq _) _).trans ht)
  rw [← tower_endPoint _ _ _ (by omega)]
  exact (reach_small hlt.le hn).bound

theorem length_bound (hq : 1 ≤ q) (C : Clock g q)
    (H : Trace norm g (reserve q (h+2)) (Ico m N)) :
    N < endPoint (h+2) (q+1) (C.time m) :=
  (duration_reserve C H).trans_le (ceiling_shift hq (C.initial m) h)

end
#print axioms clock_exists
#print axioms duration
#print axioms length_bound
end GPalette.Upper
