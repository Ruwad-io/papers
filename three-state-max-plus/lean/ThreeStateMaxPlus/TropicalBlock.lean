import ThreeStateMaxPlus.TropicalGate

open Relation
open scoped Classical
noncomputable section

namespace GMachine.Tropical

variable {V : Type} [Fintype V]

def digit (p : V) : ℕ := (Fintype.equivFin V p).val
def base (V : Type) [Fintype V] : ℤ := Fintype.card V + 1
def D (V : Type) [Fintype V] : ℤ := 2 * base V
def payload (p : V) (x : ℤ) := base V * x + digit p
def code (p : V) (x : ℤ) := 2 * payload p x + 1
def number (p : V) (x : ℕ) := 2 * ((Fintype.card V + 1) * x + digit p) + 1

theorem number_code (p : V) (x : ℕ) : (number p x : ℤ) = code p x := by
  simp [number,code,payload,base]

theorem digit_bound (p : V) : (digit p : ℤ) < base V := by
  have hp := (Fintype.equivFin V p).isLt
  unfold base digit
  omega

theorem payload_mono (p q : V) {x y : ℤ} (h : x < y) : payload p x < payload q y := by
  have hd := digit_bound p
  have hp : 0 ≤ base V := by unfold base; omega
  have hm := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hp
  unfold payload
  linarith [show 0 ≤ (digit q:ℤ) from Int.natCast_nonneg _]

theorem code_inj {p q : V} {x y : ℤ} (h : code p x = code q y) : p = q ∧ x = y := by
  unfold code at h
  have he : x = y := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have := payload_mono p q hlt
      omega
    · exact heq
    · have := payload_mono q p hgt
      omega
  subst y
  unfold payload at h
  have hd : digit p = digit q := by omega
  exact ⟨(Fintype.equivFin V).injective (Fin.ext hd),rfl⟩

theorem code_add (p : V) (x y : ℤ) : code p (x+y) = code p x + D V * y := by
  unfold code payload D
  ring

structure Frame (V : Type) where
  src : V
  dst : V
  a : Tile
  before : V × ℤ
  n : ℕ

namespace Frame

variable (f : Frame V)
def left : ℤ := f.a.a + f.a.d.p * f.n
def right : ℤ := f.a.b + f.a.d.q * f.n
def after : V × ℤ := (f.dst, f.right)
def mismatch := code f.before.1 f.before.2 - code f.src f.left
def output := code f.dst f.right
def weights := pair f.a.d f.mismatch f.output
def more : Frame V := { f with n := f.n + 1 }

def legal (E : Finset (V × Tile × V)) (o : V × ℤ) : Prop :=
  (f.src = o.1 ∧ f.dst = o.1 ∧ f.a = ⟨.aa,o.2,o.2⟩ ∧ f.before = o) ∨
  ((f.src,f.a,f.dst) ∈ E ∧ ReflTransGen (arc E) o f.before)

omit [Fintype V] in
theorem legal_more {E : Finset (V × Tile × V)} {o} (h : f.legal E o) : f.more.legal E o := h

theorem next : unary (D V) f.weights = f.more.weights := by
  unfold weights
  rw [unary_pair]
  have hl : f.more.left = f.left + f.a.d.p := by simp [left,more,mul_add,add_assoc]
  have hr : f.more.right = f.right + f.a.d.q := by simp [right,more,mul_add,add_assoc]
  unfold mismatch output
  rw [hl,hr,code_add,code_add]
  simp [more,sub_add_eq_sub_sub]

theorem exact_at (a : I) (h : tie a f.weights) : a = C f.a.d ∧ f.mismatch = 0 := by
  let u := payload f.before.1 f.before.2 - payload f.src f.left
  have he : f.mismatch = 2*u := by unfold mismatch code u; ring
  unfold weights at h
  rw [he] at h
  obtain ⟨ha,hu⟩ := tie_pair f.a.d a u (payload f.dst f.right) h
  exact ⟨ha,he.trans hu⟩

theorem pure (h : f.mismatch = 0) : f.weights = tone (C f.a.d) f.output := by
  funext j
  simp [weights,pair,h,tone]

theorem path {E : Finset (V × Tile × V)} {o} (hf : f.legal E o) (h : f.mismatch = 0) :
    ReflTransGen (arc E) o f.after := by
  obtain ⟨hp,hx⟩ := code_inj (sub_eq_zero.mp h)
  rcases hf with ⟨_,hd,ha,hb⟩ | ⟨ha,hr⟩
  · have hn : f.n = 0 := by
      simp only [left,hb,ha,Shape.p,one_mul] at hx
      omega
    have e : f.after = o := by simp [after,hd,right,ha,hn]
    rw [e]
  · exact hr.tail ⟨f.a, hp.symm ▸ ha, f.n, hx, rfl⟩

end Frame

abbrev Edges (V : Type) := Finset (V × Tile × V)
abbrev Alphabet (E : Edges V) := Option (↥E × I)
def act (E : Edges V) : Alphabet E → Op
  | none => unary (D V)
  | some (e,a) => gate a e.val.2.1.d (code e.val.1 e.val.2.1.a) (code e.val.2.2 e.val.2.1.b)

theorem act_matrix (E : Edges V) (w : Alphabet E) : MatrixLetter (act E w) := by
  rcases w with _|⟨e,a⟩
  · exact unary_matrix _
  · exact gate_matrix _ _ _ _

def root (o : V × ℤ) : Frame V := ⟨o.1, o.1, ⟨.aa,o.2,o.2⟩, o, 0⟩
def originScores (o : V × ℤ) : Scores := tone 2 (code o.1 o.2)

theorem root_init (o : V × ℤ) : originScores o = (root o).weights := by
  have hm : (root o).mismatch = 0 := by simp [Frame.mismatch,Frame.left,root]
  rw [Frame.pure _ hm]
  simp [originScores,Frame.output,Frame.right,root,C]

def block (e : V × Tile × V) (p : V × ℤ) (n : ℕ) : Frame V :=
  ⟨e.1,e.2.2,e.2.1,p,n⟩

theorem on_header (E : Edges V) (e : ↥E) (a : I) (p : V × ℤ) :
    act E (some (e,a)) (tone a (code p.1 p.2)) = (block e.val p 0).weights := by
  rw [act,gate_pure]
  simp [Frame.weights,Frame.output,Frame.mismatch,Frame.left,Frame.right,block]

theorem on_block (E : Edges V) (e : ↥E) (a : I) (p : V × ℤ) (n : ℕ) :
    run (act E) (some (e,a) :: List.replicate n none) (tone a (code p.1 p.2)) =
      (block e.val p n).weights := by
  induction n with
  | zero => exact on_header E e a p
  | succ n ih =>
    rw [List.replicate_succ',← List.cons_append,run_append,ih]
    exact Frame.next _

/-- At sum zero, even the initial units and the last unfinished head are represented. No auxiliary
language is imposed on the words. -/
theorem invariant (E : Edges V) (o : V × ℤ) (w : List (Alphabet E)) :
    let x := run (act E) w (originScores o)
    0 ≤ mass x ∧ (mass x = 0 → ∃ f : Frame V, f.legal E o ∧ x = f.weights) := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨(mass_tone _ _).ge,fun _ => ⟨root o,.inl ⟨rfl,rfl,rfl,rfl⟩,root_init _⟩⟩
  | append_singleton w z ih =>
    let x := run (act E) w (originScores o)
    obtain ⟨hx,hf⟩ := ih
    rw [run_append,show run (act E) [z] = act E z from rfl]
    rcases z with _ | ⟨e,a⟩
    · change 0 ≤ mass (unary (D V) x) ∧ (mass (unary (D V) x) = 0 → _)
      rw [unary_mass]
      refine ⟨hx,fun hz => ?_⟩
      obtain ⟨f,hl,he⟩ := hf hz
      exact ⟨f.more, f.legal_more hl, (congrArg (unary (D V)) he).trans f.next⟩
    · obtain ⟨hm,hc⟩ := gate_mass a e.val.2.1.d (code e.val.1 e.val.2.1.a)
        (code e.val.2.2 e.val.2.1.b) x
      refine ⟨hx.trans hm,fun hz => ?_⟩
      have hh := le_antisymm (hm.trans hz.le) hx
      obtain ⟨f,hl,he⟩ := hf hh
      have ha := hc (hz.trans hh.symm)
      unfold x at ha
      rw [he] at ha
      obtain ⟨ha',hm'⟩ := f.exact_at a ha
      refine ⟨block e.val f.after 0,.inr ⟨e.property,f.path hl hm'⟩,?_⟩
      rw [he,f.pure hm',← ha']
      exact on_header E e a f.after

theorem decoded {E : Edges V} {o t : V × ℤ} {w : List (Alphabet E)}
    (h : run (act E) w (originScores o) = originScores t) :
    ReflTransGen (arc E) o t := by
  obtain ⟨f,hl,he⟩ := (invariant E o w).2 (h ▸ mass_tone _ _)
  have he' : f.weights = tone 2 (code t.1 t.2) := he.symm.trans h
  have ht : tie 2 f.weights := he'.symm ▸ tie_tone _ _
  obtain ⟨ha,hm⟩ := f.exact_at 2 ht
  rw [f.pure hm,← ha] at he'
  have hy : code f.dst f.right = code t.1 t.2 := tone_inj he'
  obtain ⟨h₁,h₂⟩ := code_inj hy
  have heq : f.after = t := Prod.ext h₁ h₂
  rw [← heq]
  exact f.path hl hm

theorem encoded {E : Edges V} {o t : V × ℤ} {goal : V}
    (hd : ∀ v a, (v,a,goal) ∈ E → a.d = Shape.aa)
    (h : ReflTransGen (arc E) o t) :
    ∃ (w : List (Alphabet E)) (a : I),
      run (act E) w (originScores o) = tone a (code t.1 t.2) ∧ (t.1 = goal → a = 2) := by
  induction h with
  | refl => exact ⟨[],2,rfl,fun _ => rfl⟩
  | @tail p t _ hp ih =>
    obtain ⟨w,a,hw,_⟩ := ih
    obtain ⟨b,hb,n,hx,hy⟩ := hp
    let e : ↥E := ⟨(p.1,b,t.1),hb⟩
    refine ⟨w ++ (some (e,a) :: List.replicate n none),C b.d,?_,?_⟩
    · rw [run_append,hw,on_block]
      have hm : (block e.val p n).mismatch = 0 := by
        change code p.1 p.2 - code p.1 (b.a + b.d.p*n) = 0
        rw [hx,sub_self]
      rw [Frame.pure _ hm,hy]
      rfl
    · intro he
      rw [he] at hb
      rw [hd _ _ hb]
      rfl

def finalWeight (t : V × ℤ) : Scores := fun j => -(originScores t j)

theorem graphTest (E : Edges V) (o t : V × ℤ)
    (hd : ∀ v a, (v,a,t.1) ∈ E → a.d = Shape.aa) :
    (∀ w, ∃ j, 1 ≤ run (act E) w (originScores o) j + finalWeight t j) ↔
      ¬ReflTransGen (arc E) o t := by
  constructor
  · intro h hp
    obtain ⟨w,a,hw,ha⟩ := encoded hd hp
    obtain ⟨j,hj⟩ := h w
    rw [hw,ha rfl] at hj
    unfold finalWeight originScores at hj
    omega
  · intro h w
    by_contra hn
    exact h (decoded (end_test _ (code t.1 t.2) (invariant E o w).1 hn))

#print axioms GMachine.Tropical.code_inj
#print axioms GMachine.Tropical.invariant
#print axioms GMachine.Tropical.decoded
#print axioms GMachine.Tropical.encoded
#print axioms GMachine.Tropical.graphTest

end GMachine.Tropical
end
