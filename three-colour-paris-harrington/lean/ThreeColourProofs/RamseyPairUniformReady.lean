import ThreeColourProofs.RamseyPairUniformCode
import ThreeColourProofs.UniformRiseBalance

/-! All levels of every tower admit the same budget. The main cost
is the larger of the rank of the game and the number of bits in k. -/
namespace GCut.Syntax.Rise.Uniform
open DescentPH Profile
noncomputable section

variable {d n h k s b : ℕ}

def provision (C d k : ℕ) := max (3*d+6) (C + Nat.clog 2 (max k d+1))

theorem common_ready :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ {h k s : ℕ} (P : Profile (h+1) (k+1) s),
      s+1+h ≤ d → Contractive P → Ready P d (provision C d k) (2*k+4) := by
  obtain ⟨C,hC⟩ := cheap_absolute envelope_prim
  refine ⟨C,?_⟩
  intro d hd h k s P hs hp
  have large (x : ℕ) : 1 ≤ spare x := by unfold spare; omega
  have hbig (x : ℕ) : 1 ≤ putMax x spare x := (large x).trans (Nat.left_le_pair ..)
  have hc : C + Nat.clog 2 (max k d+1) ≤ provision C d k := le_max_right ..
  constructor
  · unfold provision; omega
  · intro n hn i hi
    refine U.up (hC hd (k := max k d) _ ?_ (by omega)) hc
    exact fun _ x hr => pair_le (hi.trans (hbig x)) (hr.2 0)
  · intro n A q w hn _ hq hw
    refine U.up (hC hd (k := max k d) _ ?_ (by omega)) hc
    intro ρ x hr
    have hu := hq ρ x hr.2
    exact ((hw ρ).trans (max_le hu ((hp _ _).trans hu))).trans (Nat.right_le_pair ..)
  · intro n A hn ha
    refine U.up (hC hd (k := max k d) _ ?_ (by omega)) hc
    intro ρ x hr
    have hx : max k d ≤ x := hr.1
    have room : Room k (tail ρ) x := ⟨by omega,hr.tail.2⟩
    exact pair_le (put_diagonal (by omega) (by omega) (ha _ _ room)) (hr.2 0)

theorem provision_le (C d k : ℕ) :
    provision C d k ≤ C+3*d+6+Nat.clog 2 (k+1) := by
  unfold provision
  rcases max_choice k d with h|h
  · rw [h]; omega
  rw [h]
  have hi : Nat.clog 2 (d+1) ≤ d := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  omega

end
#print axioms common_ready
#print axioms provision_le
end GCut.Syntax.Rise.Uniform
