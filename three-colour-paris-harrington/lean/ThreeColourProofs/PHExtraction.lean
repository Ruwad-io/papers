import ThreeColourProofs.PHCosts
import ThreeColourProofs.DescentPHLower

/-!
Numerical side of the proof-length implication. A calculus must justify
its own witness bound. This file never treats arithmetical reflection as
a built-in rule and does not formalize the syntax of Peano arithmetic.
-/
namespace GPalette
open DescentPH
noncomputable section

/-- Uniform envelope for numerical overheads, including decoding costs.
In the manuscript, a fixed proof of totality supplies t and p. -/
def Envelope (G : ℕ → ℕ) : Prop :=
  ∃ (t : ℕ) (p : ℕ → ℕ), 2 ≤ t ∧ Nat.Primrec p ∧ ∀ x, G x ≤ H t (p x)

theorem primitive_envelope {p : ℕ → ℕ} (hp : Nat.Primrec p) : Envelope p :=
  ⟨2,p,le_rfl,hp,fun x => H_ge 2 (p x)⟩

theorem H_rank {t r : ℕ} (ht : 2 ≤ t) (h : t ≤ r) (y : ℕ) : H t y ≤ H r y := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact ih.trans (H_level (r := i+1) (by omega) y)

theorem uniform_majorant {G : ℕ → ℕ} (h : Envelope G) :
    ∃ k, ∀ r ≥ k, ∀ x ≥ k, G x < H r x := by
  obtain ⟨t,p,ht,hp,hh⟩ := h
  obtain ⟨k,hk⟩ := H_pr (hp.comp .succ)
  refine ⟨t+k+2, ?_⟩
  intro r hr x hx
  obtain ⟨y,rfl⟩ : ∃ y, x = y+1 := ⟨x-1, by omega⟩
  have hr' : 2 ≤ r := by omega
  have hpy : p (y+1) < H r y := hk r hr' y (by omega)
  calc
    G (y+1) ≤ H t (p (y+1)) := hh _
    _ < H t (H r y) := H_strict ht hpy
    _ ≤ H (r-1) (H r y) := H_rank ht (by omega) _
    _ ≤ H r (y+1) := H_previous hr' (by omega)

/-- The input used in the proof-code lower bound. -/
def v (n m : ℕ) : ℕ := (H (n-2))^[n-6] m

theorem v_ge (n m : ℕ) : m ≤ v n m := H_iterate_ge _ _ _

theorem v_freund {n m : ℕ} (hn : 7 ≤ n) (hm : n+1 ≤ m) :
    H (n-2) (n-3) ≤ v n m := by
  have hi : StrictMono (H (n-2)) := H_strict (by omega)
  have hc : Monotone (fun j => (H (n-2))^[j] m) := iterates_mono (H_ge _) _
  exact (hi.monotone (show n-3 ≤ m by omega)).trans (hc (show 1 ≤ n-6 by omega))

theorem double_gap {n m c N : ℕ} (hn : 7 ≤ n) (hm : n+1 ≤ m)
    (hr : ramsey 3 4 4 + (n-4) ≤ 2*m-2) (hc : 3 ≤ c) (h : PH c m n N) :
    H (n-2) (H (n-2) (v n m)) < N := by
  have bound := three_long hn hm hr hc h
  rw [show n-4 = (n-6)+1+1 by omega, Function.iterate_succ_apply',
    Function.iterate_succ_apply'] at bound
  exact bound

theorem no_small_witness {G : ℕ → ℕ} (hg : Envelope G) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ c ≥ 3, ∀ N, PH c m n N →
      H (n-2) (G (v n m)) < N := by
  obtain ⟨k,hk⟩ := uniform_majorant hg
  refine ⟨k+7+ramsey 3 4 4,?_⟩
  intro n hn m hm c hc N h
  have hv := v_ge n m
  have hi : StrictMono (H (n-2)) := H_strict (by omega)
  exact lt_trans (hi (hk (n-2) (by omega) (v n m) (by omega)))
    (double_gap (by omega) hm (by omega) hc h)

end
end GPalette
#print axioms GPalette.uniform_majorant
#print axioms GPalette.v_freund
#print axioms GPalette.no_small_witness
