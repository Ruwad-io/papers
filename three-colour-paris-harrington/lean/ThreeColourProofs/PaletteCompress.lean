import ThreeColourProofs.PalettePath

/-!
The three-colour comparison forbids both strict directions when the tail has at least k
elements. The last m elements of a second split then serve as a common target for all m-subsets
of the prefix.
-/
namespace GPalette
open Finset
variable {m n k u v : ℕ} {S A B T P R : Nodes} {f : Paint k} {c : Fin 3}

theorem middle (h : Mono (m+1) (compress f) S c) (hm : 0 < m)
    (hs : m+k ≤ S.card) : c = 1 := by
  obtain ⟨A,T,he,ht,hc,ho⟩ := peel (S := S) (m := S.card-m) (by omega)
  have ha : A ⊆ S := by rw [he]; exact subset_union_left
  have hb : T ⊆ S := by rw [he]; exact subset_union_right
  obtain ⟨B,_,_,hl,_,hr⟩ := path h hm ha hb (by omega) ho
  have hn : c ≠ 0 := by
    intro hx
    have := hl hx
    omega
  have hn' : c ≠ 2 := by
    intro hx
    have := hr hx
    omega
  omega

theorem prefix_mono (h : Mono (m+1) (compress f) S 1) (hm : 0 < m)
    (he : S = P ∪ T) (ht : T.card = m) (ho : Before P T) :
    Mono m f P (f T) := by
  intro A ha hc
  have hao : Before A T := fun _ hi => ho _ (ha hi)
  have has : A ⊆ S := by rw [he]; exact ha.trans subset_union_left
  have hts : T ⊆ S := by rw [he]; exact subset_union_right
  obtain ⟨B,hb,hh,hd⟩ := path h hm has hts hc hao
  rw [← hh.last (hb.trans ht.symm) hao]
  exact hd.2.1 rfl

theorem compress_prefix (h : Homogeneous (m+1) (compress f) S)
    (hm : 0 < m) (hs : m+k ≤ S.card) :
    ∃ P T : Nodes, S = P ∪ T ∧ T.card = m ∧ P.card + m = S.card ∧
        Before P T ∧ Mono m f P (f T) := by
  obtain ⟨c,hc⟩ := h
  have hh := middle hc hm hs
  subst c
  obtain ⟨P,T,he,ht,hp,ho⟩ := peel (S := S) (m := m) (by omega)
  exact ⟨P,T,he,ht,hp,ho,prefix_mono hc hm he ht ho⟩

def PH (k m n N : ℕ) :=
  ∀ f : Paint k, ∃ S ⊆ range N, m ≤ S.card ∧ Large S ∧ Homogeneous n f S

def shifted (n : ℕ) (f : Paint k) (S : Nodes) := f (S.image (fun i => i-n))

theorem shifted_homogeneous (h : Homogeneous m (shifted n f) P) (hp : ∀ i ∈ P, n ≤ i) :
    Homogeneous m f (P.image (fun i => i-n)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro A ha hm
  let B := A.image (fun i => i+n)
  have hb : B ⊆ P := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (ha hi)
    rwa [Nat.sub_add_cancel (hp j hj)]
  have he : B.card = m := by
    rw [show B = A.image (fun i => i+n) from rfl,card_image_iff.mpr _,hm]
    exact fun _ _ _ _ h => by omega
  have hh := hc B hb he
  simpa [shifted,B,image_image,Function.comp_def] using hh

theorem shifted_subset (hp : ∀ i ∈ P, n ≤ i) :
    (P.image (fun i => i-n)).card = P.card := by
  apply card_image_iff.mpr
  intro i hi j hj h
  change i-n = j-n at h
  have := hp i hi
  have := hp j hj
  omega

theorem transfer (h : Homogeneous (m+1) (compress (shifted n f)) S)
    (hm : 0 < m) (hs : m+k ≤ S.card) (hu : 2*m+1 ≤ S.card)
    (hh : m ≤ n) (hl : Large S) (hv : ∀ i ∈ S, n ≤ i) :
    ∃ P ⊆ S, P.card + m = S.card ∧
      let Q := P.image (fun i => i-n)
      Q.card = P.card ∧ m+1 ≤ Q.card ∧ Large Q ∧ Homogeneous m f Q := by
  obtain ⟨P,T,he,_,hc,ho,hf⟩ := compress_prefix h hm hs
  have hp : P ⊆ S := by rw [he]; exact subset_union_left
  have hv' : ∀ i ∈ P, n ≤ i := fun i hi => hv i (hp hi)
  have hcard := shifted_subset hv'
  refine ⟨P,hp,hc,hcard,by omega,?_,
    shifted_homogeneous ⟨_,hf⟩ hv'⟩
  obtain ⟨x,hx,hx'⟩ := hl
  have hn : P.Nonempty := card_pos.mp (by omega)
  have hxlo : P.min' hn ≤ x := by
    rw [he] at hx
    rcases mem_union.mp hx with hx | hx
    · exact P.min'_le x hx
    · exact (ho _ (P.min'_mem hn) _ hx).le
  exact ⟨P.min' hn - n,mem_image.mpr ⟨_,P.min'_mem hn,rfl⟩,by omega⟩

#print axioms middle
#print axioms compress_prefix
#print axioms transfer

end GPalette
