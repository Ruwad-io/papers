import ThreeColourProofs.PaletteIntervals
import ThreeColourProofs.PaletteWindow
import ThreeColourProofs.DescentPHHardy

/-!
The first ordinal interval needs only a constant Ramsey threshold. On later intervals, B n y
pays for the Ramsey threshold and the norm margin of the descent. The upper bounds are explicit
numerical hypotheses on the interval endpoints only.
-/
namespace GPalette
open Finset DescentPH
noncomputable section
variable {h k x m n y P N : ℕ}

theorem finite_gap (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hP : max k x + 2*h + 2 ≤ P) (hN : N ≤ endPoint h k x) :
    ∃ f : Paint (k+3*(h-1)), ∀ U ⊆ Ico P N, ∀ p ∈ U, (∀ i ∈ U, p ≤ i) →
      Homogeneous (h+1) f U → U.card + P ≤ max k x + p + 1 + 2*h := by
  obtain ⟨a,hb,hd⟩ := interval hh hk x P hP
  refine ⟨ordinalPaint hh hk a,?_⟩
  intro U hu p hp hl hm
  have hsub : U ⊆ Ico P (endPoint h k x) := by
    intro i hi
    have := mem_Ico.mp (hu hi)
    exact mem_Ico.mpr ⟨this.1,this.2.trans_le hN⟩
  have hne : U.Nonempty := ⟨p,hp⟩
  have he := ordinal_gap hh hk a hb hd hsub hne hm
  have hh' := U.min'_le p hp
  omega

theorem initial_source (hn : 6 ≤ n) (hm : n+1 ≤ m)
    (hr : ramsey 3 4 4 + (n-4) ≤ 2*m-2) (h0 : B n m ≤ endPoint 2 1 (m/2)) :
    ∃ f, Bad m n (Ico (2*m-2) (B n m)) f := by
  obtain ⟨f,hf⟩ := finite_gap (h := 2) (k := 1) (P := 2*m-2)
    (by omega) (by omega) (by omega) h0
  refine ⟨headTest 4 3 f,early_bad (a := 2*m-2) (x := m/2) (by omega)
    (by omega) (by omega) (fun i hi => hr.trans (mem_Ico.mp hi).1) ?_⟩
  intro U hu p hp hl hh
  have hh' := hf U hu p hp hl hh
  omega

theorem later_source (hn : 6 ≤ n) (hy : n+1 ≤ y)
    (hN : N ≤ endPoint (n-2) (y+2) y) :
    ∃ f, Bad m n (Ico (B n y) N) f := by
  have hP : max (y+2) y + 2*(n-2) + 2 ≤ B n y := by unfold B; omega
  obtain ⟨f,hf⟩ := finite_gap (by omega) (by omega) hP hN
  refine ⟨test (n-2+1) f,full_bad (by omega) (by omega) (by omega) ?_ ?_⟩
  · intro i hi
    have hh := (mem_Ico.mp hi).1
    rw [show n-2+1 = n-1 by omega]
    unfold B at hh
    omega
  intro U hu hl hh
  obtain ⟨p,hp,hpc⟩ := hl
  have hne : U.Nonempty := ⟨p,hp⟩
  have := hf U hu _ (U.min'_mem hne) (fun i hi => U.min'_le i hi) hh
  have := U.min'_le p hp
  omega

def H (r y : ℕ) : ℕ := endPoint r (y+1) y

theorem run_le {a b : family h k} (h : Run a x b y) : x ≤ y := by
  induction h with
  | stay => exact le_rfl
  | before _ hc _ ih => omega

theorem H_ge (r y : ℕ) : y ≤ H r y := by
  cases r with
  | zero => rw [H,endPoint]; omega
  | succ r => exact run_le (run_top r (y+1) y)

theorem H_iterate_ge (r t y : ℕ) : y ≤ (H r)^[t] y := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (H_ge _ _)

end

#print axioms finite_gap
#print axioms initial_source
#print axioms later_source
#print axioms H_iterate_ge

end GPalette
