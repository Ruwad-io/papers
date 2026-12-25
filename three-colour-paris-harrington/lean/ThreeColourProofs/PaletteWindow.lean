import ThreeColourProofs.PaletteBase
import ThreeColourProofs.DescentPHWindow
import Mathlib.Data.Finset.Sort

/-!
The ordinal colouring is given on numbered sequences. Sorting a finite set produces these
sequences and identifies the windows of length h+1 in increasing order.
-/
namespace GPalette
open Finset DescentPH
noncomputable section
variable {h k i j P N b : ℕ} {S A : Nodes}

def point (S : Nodes) (i : ℕ) : ℕ :=
  if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else 0

theorem point_mem (hi : i < S.card) : point S i ∈ S := by
  rw [point,dite_eq_left hi]
  exact orderEmbOfFin_mem _ _ _

theorem point_lt (hij : i < j) (hj : j < S.card) : point S i < point S j := by
  rw [point,dite_eq_left (hij.trans hj),point,dite_eq_left hj]
  exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,hij.trans hj⟩ : Fin S.card) < ⟨j,hj⟩ from hij)

theorem point_min (hne : S.Nonempty) : point S 0 = S.min' hne := by
  rw [point,dite_eq_left (card_pos.mpr hne),orderEmbOfFin_zero]

theorem points_window (hi : i+h < S.card) :
    ∃ U ⊆ S, U.card = h+1 ∧ ∀ t ≤ h, point S (i+t) = point U t := by
  let g : Fin (h+1) → ℕ := fun t => point S (i+t.val)
  let U := univ.image g
  have hg : StrictMono g := by
    intro x y hxy
    have := Fin.lt_def.mp hxy
    exact point_lt (by omega) (by omega)
  have hc : U.card = h+1 := by
    rw [show U = univ.image g from rfl,card_image_iff.mpr hg.injective.injOn,
      card_univ,Fintype.card_fin]
  have hu : U ⊆ S := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact point_mem (by omega)
  have he : g = ⇑(U.orderEmbOfFin hc) :=
    orderEmbOfFin_unique hc (fun t => mem_image_of_mem g (mem_univ t)) hg
  refine ⟨U,hu,hc,?_⟩
  intro t ht
  change g ⟨t,by omega⟩ = point U t
  rw [he,point,dite_eq_left (by omega),orderEmbOfFin_eq_orderEmbOfFin_iff]

def ordinalPaint (hh : 1 ≤ h) (hk : 1 ≤ k) (a : ℕ → family h k) :
    Paint (k + 3*(h-1)) :=
  fun S => ⟨color (a ∘ point S) 0,color_lt hh hk _ _⟩

theorem ordinal_bound (hh : 1 ≤ h) (hk : 1 ≤ k) (a : ℕ → family h k)
    (hd : ∀ i j, P ≤ i → i < j → j < N → DescentPH.lt (a j) (a i))
    (hs : S ⊆ Ico P N) (hne : S.Nonempty)
    (hm : Homogeneous (h+1) (ordinalPaint hh hk a) S) :
    S.card ≤ norm (a (S.min' hne)) + 2*h := by
  obtain ⟨j,hj⟩ := hm
  have he : ∀ i, i+h < S.card → color (a ∘ point S) i = j.val := by
    intro i hi
    obtain ⟨U,hu,hU,hpoint⟩ := points_window hi
    have heq : color (a ∘ point S) i = color (a ∘ point U) 0 := by
      apply color_ext
      intro t ht
      simp only [Function.comp_apply,Nat.zero_add,hpoint t ht]
    exact heq.trans (congrArg Fin.val (hj U hu hU))
  rw [← point_min hne]
  refine window_bound hh hk (a ∘ point S) S.card ?_ ?_
  · intro i hi
    have h1 := (mem_Ico.mp (hs (point_mem (i := i) (by omega)))).1
    have h2 := (mem_Ico.mp (hs (point_mem hi))).2
    exact hd _ _ h1 (point_lt (by omega) hi) h2
  · intro i hi
    exact (he i hi).trans (he 0 (by omega)).symm

theorem ordinal_gap (hh : 1 ≤ h) (hk : 1 ≤ k) (a : ℕ → family h k)
    (hb : ∀ i, P ≤ i → i < N → norm (a i) + P ≤ b + i + 1)
    (hd : ∀ i j, P ≤ i → i < j → j < N → DescentPH.lt (a j) (a i))
    (hs : S ⊆ Ico P N) (hne : S.Nonempty)
    (hm : Homogeneous (h+1) (ordinalPaint hh hk a) S) :
    S.card + P ≤ b + S.min' hne + 1 + 2*h := by
  have h1 := ordinal_bound hh hk a hd hs hne hm
  have h2 := mem_Ico.mp (hs (S.min'_mem hne))
  have h3 := hb _ h2.1 h2.2
  omega

end

#print axioms points_window
#print axioms ordinal_bound
#print axioms ordinal_gap

end GPalette
