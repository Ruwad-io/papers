import ThreeColourProofs.PHCofinal

/-! One combinatorial law for every possible policy of a given horizon.
The transfer costs refer to derivation height and rule term depth. -/
namespace GPalette
open GCut.Syntax DescentPH
noncomputable section

variable {r k m b j : ℕ} {Q : Rule} {A : Set Rule}

theorem scale_above (hr : 2 ≤ r) (hk : 4 ≤ k) :
    ¬ Grade r k (scaleLaw r k) := by
  intro h
  obtain ⟨N,hN,hP⟩ := h 0
  exact (scale_cofinal (by omega) (by omega) hP).not_ge hN

theorem scale_dominates (hr : 2 ≤ r) (hk : 4 ≤ k) (hg : Grade r k Q) :
    ∀ x N, scaleLaw r k x N → ∃ y ≤ N, Q x y := by
  intro x N h
  obtain ⟨y,hy,hQ⟩ := hg x
  exact ⟨y,hy.trans (scale_cofinal (by omega) (by omega) h).le,hQ⟩

theorem scale_service (hr : 2 ≤ r) (hk : 4 ≤ k) (hg : Grade r k Q) :
    Z r 1 8 (relative Q [scaleLaw r k]) :=
  Z.dominate_given (by omega) (List.mem_singleton_self _) (scale_dominates hr hk hg)

theorem one_law (hr : 2 ≤ r) (hm : 4 ≤ m) (hb : b ≤ m) (j : ℕ) :
    (∀ x, ∃ N, scaleLaw r (m+j) x N) ∧
    ∀ B : ℕ → Set Rule, (∀ Q ∈ B 0, Grade r m Q) →
      (∀ i, B (i+1) ⊆ GCut.Syntax.next r b (B i)) →
      scaleLaw r (m+j) ∉ B j ∧
        ∀ Q ∈ B j, Z r 1 8 (relative Q [scaleLaw r (m+j)]) := by
  refine ⟨scale_exists _ _,?_⟩
  intro B h₀ hs
  have H := fun (Q : Rule) (hQ : Q ∈ B j) => policy_bound hr hm hb B h₀ hs hQ
  exact ⟨fun h => scale_above hr (by omega) (H _ h),
    fun Q hQ => scale_service hr (by omega) (H Q hQ)⟩

theorem learned_below (hr : 2 ≤ r) (ha : ∀ P ∈ A, Slow r P)
    (h : Learned r A Q) : BelowRamsey r Q :=
  below_ramsey hr ((closed_iff hr).mpr ha _ h)

def ProvesLaw (r : ℕ) (Q : Rule) := ∃ l t, Z r t l [law Q]

theorem slow_of_proof (hr : 2 ≤ r) (h : ProvesLaw r Q) : Slow r Q := by
  obtain ⟨l,t,p⟩ := h
  exact relative_closed (L := []) hr (by simp) p

/-- This assumption is the classical upper-bound interface. -/
def FixedArityUpper (r : ℕ) := ∀ k ≥ 4, ProvesLaw r (scaleLaw r k)

theorem scale_equivalence (hr : 2 ≤ r) (upper : FixedArityUpper r) :
    (ProvesLaw r Q ↔ Slow r Q) ∧ (Slow r Q ↔ BelowRamsey r Q) := by
  have up : BelowRamsey r Q → ProvesLaw r Q := by
    rintro ⟨k,hk,h⟩
    obtain ⟨l,t,p⟩ := upper k hk
    exact ⟨_,_,p.dominate_single hr h⟩
  exact ⟨⟨slow_of_proof hr,fun h => up (below_ramsey hr h)⟩,
    ⟨below_ramsey hr,fun h => slow_of_proof hr (up h)⟩⟩

/-- Replacing the scale law by its explicit lower bound is sufficient to
    eliminate the upper-bound premise from the constructive implication. -/
def BoundLaw (r k : ℕ) : Rule := fun x y => y = endPoint r k (8*(k+x))

theorem bound_equivalence (hr : 2 ≤ r)
    (upper : ∀ k ≥ 4, ProvesLaw r (BoundLaw r k)) :
    ProvesLaw r Q ↔ Slow r Q := by
  refine ⟨slow_of_proof hr,?_⟩
  rintro ⟨k,hk,h⟩
  obtain ⟨l,t,p⟩ := upper k hk
  refine ⟨_,_,p.dominate_single hr ?_⟩
  rintro x y rfl
  exact h x

end
end GPalette
#print axioms GPalette.one_law
#print axioms GPalette.learned_below
#print axioms GPalette.scale_equivalence
#print axioms GPalette.bound_equivalence
