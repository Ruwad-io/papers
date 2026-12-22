import ThreeColourProofs.PaletteFourteenColor
import ThreeColourProofs.PaletteBoolean

/-!
The quadruple chosen by the gaps is homogeneous on its four triples, including the two that skip
an interior point. This Ramsey bound only concerns the colouring obtained from this descent.
-/
namespace GPalette.Fourteen
open Finset DescentPH
noncomputable section
variable {S : Nodes} {a b c d : ℕ} {z : ℕ → family 2 1}

theorem shade_four {x y w : family 1 1} (h : Regular x y w) :
    shade y w = shade x y ∧ shade (max x y) w = shade x y ∧
    shade x (max y w) = shade x y := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp [max_eq_right h1.le,max_eq_right h2.le,shade,h1,h2,h1.trans h2]
  · subst x; subst w; simp
  · have h3 := h1.trans h2
    simp [max_eq_left h2.le,max_eq_left h1.le,shade,h1.not_gt,h2.not_gt,h3.not_gt,
      h1.ne',h2.ne',h3.ne']

theorem quadruple (ab : a < b) (bc : b < c) (cd : c < d)
    (hu : gap z a c = max (gap z a b) (gap z b c))
    (hv : gap z b d = max (gap z b c) (gap z c d))
    (h : Regular (gap z a b) (gap z b c) (gap z c d)) :
    ({a,b,c,d} : Nodes).card = 4 ∧ Homogeneous 3 (triples z) {a,b,c,d} := by
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  have ha : a ∉ ({b,c,d} : Nodes) := by simp [ab.ne,ac.ne,ad.ne]
  have hb : b ∉ ({c,d} : Nodes) := by simp [bc.ne,bd.ne]
  have hc : c ∉ ({d} : Nodes) := by simp [cd.ne]
  have he : ({a,b,c,d} : Nodes).card = 4 := by
    rw [card_insert_of_notMem ha,card_insert_of_notMem hb,card_pair cd.ne]
  obtain ⟨h1,h2,h3⟩ := shade_four h
  refine ⟨he,shade (gap z a b) (gap z b c),?_⟩
  intro U hU h3'
  have hn : ¬ ({a,b,c,d} : Nodes) ⊆ U := by
    intro hs
    have := card_le_card hs
    omega
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hn
  have heq : U = ({a,b,c,d} : Nodes).erase x := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨hU,hxu⟩) (by rw [card_erase_of_mem hx,he]; omega)
  rw [heq]
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [erase_insert ha,triples_eq z bc cd,h1]
  · rw [erase_insert_of_ne ab.ne,erase_insert hb,triples_eq z ac cd,hu,h2]
  · rw [erase_insert_of_ne ac.ne,erase_insert_of_ne bc.ne,erase_insert hc,triples_eq z ab bd,hv,h3]
  · rw [erase_insert_of_ne ad.ne,erase_insert_of_ne bd.ne,erase_insert_of_ne cd.ne,erase_singleton]
    exact triples_eq z ab bc

theorem ramsey_fourteen (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → z j < z i) :
    RamseyOn 3 4 14 (triples z) S := by
  intro U hu hc
  have hg : MaxGap (gap z) U := by
    intro a ha b hb c hc' ab bc
    exact delta_max (hd a (hu ha) b (hu hb) ab) (hd b (hu hb) c (hu hc') bc)
  obtain ⟨a,ha,b,hb,c,hc',d,hd',ab,bc,cd,hr⟩ := fourteen hg hc
  exact ⟨{a,b,c,d},insert_subset ha (insert_subset hb (insert_subset hc'
    (singleton_subset_iff.mpr hd'))),
    quadruple ab bc cd (hg a ha b hb c hc' ab bc) (hg b hb c hc' d hd' bc cd) hr⟩

end
#print axioms quadruple
#print axioms ramsey_fourteen

end GPalette.Fourteen
