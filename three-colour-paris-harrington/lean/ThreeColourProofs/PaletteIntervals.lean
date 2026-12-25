import ThreeColourProofs.PaletteGlue
import ThreeColourProofs.PaletteBinary
import ThreeColourProofs.PaletteHead
import ThreeColourProofs.PaletteBound

/-!
The first interval is treated by parity, the others by the two forms of the binary test. The
minimal size m may exceed n+1. Each test uses the explicit Ramsey bound.
-/
namespace GPalette
open Finset
variable {n m k a b c N q x R : ℕ} {S A D : Nodes} {f : Paint q}

def parity (A : Nodes) : Fin 2 := ⟨(∑ y ∈ A, y) % 2,by omega⟩

def Bad (m n : ℕ) (D : Nodes) (f : Paint 2) : Prop :=
  ∀ S ⊆ D, m ≤ S.card → Large S → ¬Homogeneous n f S

theorem parity_bad (hn : 1 ≤ n) (hm : n+1 ≤ m) : Bad m n (Ico 0 (2*m-2)) parity := by
  rintro S hs hc _ ⟨j,hj⟩
  have hi : Set.InjOn (fun x : ℕ => x / 2) S := by
    intro x hx y hy hxy
    by_cases h : x = y
    · exact h
    have hsub : ({x,y} : Nodes) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨U,hu,hU,hcU⟩ := exists_subsuperset_card_eq hsub
      (show ({x,y} : Nodes).card ≤ n+1 by rw [card_pair h]; omega) (by omega)
    have hxU : x ∈ U := hu (by simp)
    have hyU : y ∈ U := hu (by simp)
    have he : ∀ z ∈ U, (∑ w ∈ U.erase z, w)%2 = j.val := by
      intro z hz
      have hh := hj (U.erase z) ((erase_subset _ _).trans hU) (by
        rw [card_erase_of_mem hz,hcU]; omega)
      exact congrArg Fin.val hh
    change x / 2 = y / 2 at hxy
    have h1 := he x hxU
    have h2 := he y hyU
    have h3 := U.sum_erase_add (fun z => z) hxU
    have h4 := U.sum_erase_add (fun z => z) hyU
    omega
  have hr : S.image (fun x => x/2) ⊆ range (m-1) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := (mem_Ico.mp (hs hy)).2
    exact mem_range.mpr (by omega)
  have := card_le_card hr
  rw [card_image_iff.mpr hi,card_range] at this
  omega

theorem full_bad {d : ℕ} (hd : 1 ≤ d) (hdn : d < n) (hq : 1 ≤ q)
    (hp : ∀ i ∈ D, ramsey d n q ≤ i)
    (hb : ∀ S ⊆ D, Large S → ¬Homogeneous d f S) : Bad m n D (test d f) := by
  intro S hs _ hl h
  obtain ⟨p,hpS,hpc⟩ := hl
  have hc := (hp p (hs hpS)).trans hpc
  exact hb S hs ⟨p,hpS,hpc⟩ (binary_test hd hdn hq hc h)

theorem early_bad (hn : 4 ≤ n) (hx : x+n+2 ≤ a) (hq : 1 ≤ q)
    (hp : ∀ i ∈ D, ramsey 3 4 q+(n-4) ≤ i)
    (hb : ∀ U ⊆ D, ∀ p ∈ U, (∀ i ∈ U, p ≤ i) → Homogeneous 3 f U →
      U.card + a ≤ p + x + 5) : Bad m n D (headTest 4 3 f) := by
  intro S hs _ hl h
  obtain ⟨p,hpS,hpc⟩ := hl
  have hne : S.Nonempty := ⟨p,hpS⟩
  have hmin := S.min'_mem hne
  exact head_bound hn (ramsey_on (by omega) hq f D) hs ((large_iff hne).mp ⟨p,hpS,hpc⟩)
    (hp _ (hs hmin)) h hmin (fun i hi => S.min'_le i hi) (fun U hu => hb U hu _)
    hx (ramsey_pos (by omega) hq)

theorem glue_cover (hn : 6 ≤ n) (hm : n+1 ≤ m) (hk : k+2 ≤ n) (hk' : 0 < k)
    (D : Fin k → Nodes) (hc : ∀ x < N, ∃ i, x ∈ D i)
    (hb : ∀ i, ∃ f, Bad m n (D i) f) : ¬PH 3 m n N := by
  classical
  choose f hf using hb
  let p : ℕ → Fin k := fun x => if h : x < N then (hc x h).choose else ⟨0,hk'⟩
  have hp : ∀ x < N, x ∈ D (p x) := by
    intro x hx
    dsimp [p]
    rw [dite_eq_left hx]
    exact (hc x hx).choose_spec
  intro h
  obtain ⟨S,hs,hcS,hl,hh⟩ := h (glue p f)
  obtain ⟨i,hi,hfi⟩ := glue_homogeneous hn hk (hm.trans hcS) hh
  apply hf i S _ hcS hl hfi
  intro x hx
  rw [← hi x hx]
  exact hp _ (mem_range.mp (hs hx))

#print axioms parity_bad
#print axioms full_bad
#print axioms early_bad
#print axioms glue_cover

end GPalette
