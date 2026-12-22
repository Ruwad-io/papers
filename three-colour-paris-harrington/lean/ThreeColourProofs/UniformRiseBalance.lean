import ThreeColourProofs.UniformRisePrice

/-!
The additional cost of bounded choices is logarithmic in k, with coefficient one in front of the
logarithm.
-/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section
variable {d n h s : ℕ}

namespace Uniform

private theorem lift_rank {b r : ℕ} {Γ : Seqn n} (p : U d b Γ) (hd : d ≤ r) : U r b Γ := by
  induction p with
  | ax h => exact Z.ax h
  | rep hb hs _ ih => exact Z.rep hb hs ih
  | ex he hu hb hs _ ih => exact Z.ex he hu hb hs ih
  | all he hb hs _ ih => exact Z.all he hb hs ih
  | cut hs hp hb hc hΔ hΛ _ _ il ir => exact Z.cut (hs.trans hd) hp hb hc hΔ hΛ il ir
  | ind hs hp hu he hb hc hΔ hΛ _ _ il ir =>
    exact Z.ind (hs.trans hd) hp hu he hb hc hΔ hΛ il ir

theorem cheap_absolute {p : ℕ → ℕ} (hp : Primrec p) :
    ∃ l, ∀ {d : ℕ}, 2 ≤ d → ∀ {k n} (F : Amount n), (∀ ρ x, Room k ρ x → F ρ ≤ p x) →
      n ≤ 2*k+4 → U d (l+Nat.clog 2 (k+1)) [need F] := by
  obtain ⟨l,hl⟩ := cheap (le_refl 2) hp
  refine ⟨l,?_⟩
  intro d hd k n F hf hn
  exact lift_rank (hl F hf hn) hd

theorem ready_log {P : Line (h+1) s} (hd : 2 ≤ d) (H : Controlled P) :
    Charges P d (fun k => Nat.clog 2 (k+1)) := by
  obtain ⟨p,hp,hp'⟩ := H spare spare_prim
  obtain ⟨l₁,h₁⟩ := cheap hd (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)
  obtain ⟨l₂,h₂⟩ := cheap hd (Primrec.nat_add.comp Primrec.id hp)
  obtain ⟨l₃,h₃⟩ := cheap hd
    (Primrec₂.natPair.comp (putMax_prim (h+1) spare_prim) Primrec.id)
  refine ⟨l₁+l₂+l₃+3*s+6,?_⟩
  intro k g b hb
  change l₁+l₂+l₃+3*s+6 + Nat.clog 2 (k+1) ≤ b at hb
  constructor
  · omega
  · intro n hn i hi
    refine U.up (h₁ (k := k) _ ?_ hn) (by omega)
    exact fun _ _ hρ => pair_le hi (hρ.2 0)
  · intro n A q w hn ha hq hw
    refine U.up (h₂ (k := k) _ ?_ hn) (by omega)
    intro ρ x hρ
    have hu := hq ρ x hρ.2
    have hv := hp' k g (A ρ) (q ρ) x hρ.1 hu (ha _ _ hρ)
    exact (hw ρ).trans (max_le (hu.trans (Nat.le_add_right ..))
      (hv.trans (Nat.le_add_left ..)))
  · intro n A hn ha
    refine U.up (h₃ (k := k) _ ?_ hn) (by omega)
    intro ρ x hρ
    exact pair_le (put_le (f := spare) hρ.1 (ha _ _ hρ.tail)) (hρ.2 0)

theorem pays_log (hd : 2 ≤ d) : Pays d (fun k => Nat.clog 2 (k+1)) :=
  fun _ hP => ready_log hd hP

end Uniform

theorem uniform_seeded_log (hd : 2 ≤ d) :
    ∃ C, ∀ k (g : Seed), Z d 1 (C+2*k+Nat.clog 2 (k+1))
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨C,hC⟩ := Uniform.seeded_cost hd (Uniform.pays_log hd)
  refine ⟨C,?_⟩
  intro k g
  rw [Nat.add_right_comm]
  exact hC k g

end
#print axioms Uniform.cheap_absolute
#print axioms Uniform.pays_log
#print axioms uniform_seeded_log
end GCut.Syntax.Rise
