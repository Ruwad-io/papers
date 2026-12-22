import ThreeColourProofs.UniformRiseControl

/-!
One budget pays for all choices of a given level, for any base g and any environment of size at
most N.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n h k s b N : ℕ}

structure Ready (P : Profile (h+1) (k+1) s) (d b N : ℕ) : Prop where
  size : 3*s+6 ≤ b
  pair : ∀ {n}, n+1 ≤ N → PairCost d n b
  adjust : ∀ {n} (A : Env n → family (h+1) (k+1)) (q w : Amount n), n ≤ N →
    Fits A spare → Modest q →
    (∀ ρ, w ρ ≤ max (q ρ) (P.adjust (A ρ) (q ρ))) → U d b [need w]
  code : ∀ {n} (A : Env n → family (h+1) (k+1)), n+1 ≤ N → Fits A spare →
    U d b [need (fun ρ => Nat.pair (put (A (tail ρ))) (ρ 0))]

theorem ready_uniform {P : Line (h+1) s} (hd : 2 ≤ d) (H : Controlled P) :
    ∃ L, ∀ k (g : Seed) N b, L+2*N+k ≤ b → Ready (P k g) d b N := by
  obtain ⟨p,hp,hp'⟩ := H spare spare_prim
  obtain ⟨l₁,h₁⟩ := affordable hd (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)
  obtain ⟨l₂,h₂⟩ := affordable hd (Primrec.nat_add.comp Primrec.id hp)
  obtain ⟨l₃,h₃⟩ := affordable hd
    (Primrec₂.natPair.comp (putMax_prim (h+1) spare_prim) Primrec.id)
  refine ⟨l₁+l₂+l₃+3*s+6,?_⟩
  intro k g N b hb
  constructor
  · omega
  · intro n hn i hi
    refine U.up (h₁ (k := k) _ ?_) (by omega)
    exact fun _ _ hρ => pair_le hi (hρ.2 0)
  · intro n A q w hn ha hq hw
    refine U.up (h₂ (k := k) _ ?_) (by omega)
    intro ρ x hρ
    have hu := hq ρ x hρ.2
    have hv := hp' k g (A ρ) (q ρ) x hρ.1 hu (ha _ _ hρ)
    exact (hw ρ).trans (max_le (hu.trans (Nat.le_add_right ..))
      (hv.trans (Nat.le_add_left ..)))
  · intro n A hn ha
    refine U.up (h₃ (k := k) _ ?_) (by omega)
    intro ρ x hρ
    exact pair_le (put_le (f := spare) hρ.1 (ha _ _ hρ.tail)) (hρ.2 0)

theorem Ready.raise {P : Profile (h+1) (k+1) s} (r : Ready P d b N)
    {c : ℕ} (hc : b ≤ c) : Ready P d c N := by
  constructor
  · exact r.size.trans hc
  · exact fun hn i hi => U.up (r.pair hn i hi) hc
  · exact fun A q w hn ha hq hw => U.up (r.adjust A q w hn ha hq hw) hc
  · exact fun A hn ha => U.up (r.code A hn ha) hc

end
#print axioms ready_uniform
#print axioms Ready.raise
end GCut.Syntax.Rise.Uniform
