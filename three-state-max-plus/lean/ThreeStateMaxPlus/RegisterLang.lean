import ThreeStateMaxPlus.Register
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

open Relation List
open scoped Classical
noncomputable section
namespace GMachine

abbrev Prog := Gen Reg
abbrev Cmd := Rel Store

def thenDo (P Q : Cmd) : Cmd := fun x z => ∃ y, P x y ∧ Q y z
infixr:60 " ;; " => thenDo

def exec (F : Store → Store) : Cmd := fun x y => y = F x
def test (i : ℕ) : Cmd := fun x y => y = x ∧ x i = 0
def inc (i : ℕ) : Cmd := exec fun s => s + unitR i
def dec (i : ℕ) : Cmd := fun s t => s = t + unitR i

theorem cinc (i : ℕ) : Prog (inc i) := .atom (.inc i)
theorem cdec (i : ℕ) : Prog (dec i) := .atom (.dec i)
theorem ctest (i : ℕ) : Prog (test i) := .atom (.check i)

/-- No blocking, and correctness of all outputs. -/
def Ens (P : Cmd) (s : Store) (Q : Store → Prop) : Prop :=
  (∃ t, P s t) ∧ ∀ t, P s t → Q t

variable {i j k : ℕ} {P Q : Cmd} {s t : Store} {F G : Store → Prop}

theorem Ens.weaken (h : Ens P s F) (e : ∀ u, F u → G u) : Ens P s G :=
  ⟨h.1,fun u hu => e _ (h.2 u hu)⟩

theorem Ens.seq (h : Ens P s F) (e : ∀ u, F u → Ens Q u G) : Ens (P ;; Q) s G := by
  obtain ⟨t,ht⟩ := h.1
  obtain ⟨v,hv⟩ := (e _ (h.2 _ ht)).1
  refine ⟨⟨v,t,ht,hv⟩, ?_⟩
  rintro v ⟨u,hu,hv⟩
  exact (e _ (h.2 _ hu)).2 _ hv

theorem Ens.exec (f : Store → Store) (s : Store) : Ens (GMachine.exec f) s (· = f s) :=
  ⟨⟨_,rfl⟩,fun _ h => h⟩

theorem Ens.of_eq (h : Ens P s (· = t)) (u : Store) : P s u ↔ u = t := by
  refine ⟨h.2 u,?_⟩
  obtain ⟨v,hv⟩ := h.1
  intro hu
  rwa [hu,← h.2 v hv]

theorem dec_spec (s : Store) (i : ℕ) (u : Store) :
    dec i s u ↔ 0 < s i ∧ u = s.update i (s i - 1) := by
  constructor
  · intro h
    change s = u + unitR i at h
    subst s
    refine ⟨by simp [unitR],Finsupp.ext (fun j => ?_)⟩
    by_cases hj : j = i
    · simp [hj,Finsupp.update_apply,unitR]
    · simp [Finsupp.update_apply,unitR,hj,Finsupp.single_eq_of_ne]
  · rintro ⟨h,rfl⟩
    apply Finsupp.ext
    intro j
    by_cases hj : j = i
    · simpa [hj,Finsupp.update_apply,unitR] using (Nat.sub_add_cancel h).symm
    · simp [Finsupp.update_apply,unitR,hj,Finsupp.single_eq_of_ne]

def loop (i : ℕ) (P : Cmd) : Cmd := ReflTransGen (dec i ;; P) ;; test i

theorem run_loop {n : ℕ} (I : ℕ → Store → Prop)
    (bound : ∀ m u, I m u → u i + m = n)
    (step : ∀ m u, I m u → m < n →
      Ens P (u.update i (u i-1)) (I (m+1)))
    {m : ℕ} (h : I m s) : Ens (loop i P) s (I n) := by
  suffices hh : ∀ l m s, s i = l → I m s → Ens (loop i P) s (I n) from hh _ _ s rfl h
  intro l
  induction l with
  | zero =>
    intro m s hs hi
    have hm := bound _ _ hi
    rw [hs,zero_add] at hm
    subst m
    refine ⟨⟨s,s,.refl,rfl,hs⟩,?_⟩
    rintro u ⟨v,hv,rfl,_⟩
    rcases hv.cases_head with rfl | ⟨_,⟨w,hw,_⟩,_⟩
    · exact hi
    · exact False.elim ((Nat.ne_of_gt ((dec_spec _ _ _).mp hw).1) hs)
  | succ l ih =>
    intro m s hs hi
    have hmn := bound _ _ hi
    have hlt : m < n := by omega
    have hdec := (dec_spec s i (s.update i (s i-1))).mpr ⟨by omega,rfl⟩
    have hstep := step m s hi hlt
    have recur (u : Store) (hu : P (s.update i (s i-1)) u) : Ens (loop i P) u (I n) := by
      have hh := hstep.2 _ hu
      exact ih (m+1) u (by have := bound _ _ hh; omega) hh
    constructor
    · obtain ⟨u,hu⟩ := hstep.1
      obtain ⟨t,v,hv,ht⟩ := (recur u hu).1
      exact ⟨t,v,hv.head ⟨_,hdec,hu⟩,ht⟩
    · rintro t ⟨v,hv,ht⟩
      rcases hv.cases_head with he | ⟨u,⟨w,hw,hu⟩,hrest⟩
      · have : s i = 0 := he.symm ▸ ht.2
        omega
      · rw [((dec_spec s i w).mp hw).2] at hu
        exact (recur u hu).2 t ⟨v,hrest,ht⟩

theorem cloop (i : ℕ) (h : Prog P) : Prog (loop i P) :=
  .seq (.star (.seq (cdec i) h)) (ctest i)

/-- Linear transfer. At each decrement of register i, the same vector δ is added to the other
registers. -/
theorem move_lemma (δ : Store) (hd : δ i = 0) (h : ∀ s, Ens P s (· = s+δ)) (s : Store) :
    Ens (loop i P) s (· = s.update i 0 + (s i) • δ) := by
  let I := fun m (t : Store) => t i + m = s i ∧ ∀ j, j ≠ i → t j = s j + m * δ j
  have H := @run_loop i P s (s i) I (fun _ _ h => h.1)
  have st : ∀ m u, I m u → m < s i → Ens P (u.update i (u i-1)) (I (m+1)) := by
    intro m u hu hm
    refine (h _).weaken ?_
    rintro _ rfl
    refine ⟨?_,fun j hj => ?_⟩
    · simp only [add_apply,Finsupp.update_apply,ite_true,hd,add_zero]
      have := hu.1
      omega
    · simp only [add_apply,Finsupp.update_apply,ite_eq_right hj,hu.2 _ hj,Nat.add_mul,one_mul]
      omega
  have hs : I 0 s := ⟨rfl,by simp⟩
  apply (H st hs).weaken
  intro u hu
  apply Finsupp.ext
  intro j
  by_cases hj : j = i
  · have hh : u i = 0 := by have := hu.1; omega
    simp [Finsupp.update_apply,hj,hh,hd]
  · simp [Finsupp.update_apply,hj,hu.2 j hj]

def clear (i : ℕ) : Cmd := loop i Eq
theorem cclear (i : ℕ) : Prog (clear i) := cloop i .skip

theorem clear_run (i : ℕ) (s : Store) : Ens (clear i) s (· = s.update i 0) := by
  have hh : ∀ s : Store, Ens Eq s (· = s+0) := fun s =>
    ⟨⟨s,rfl⟩,by rintro _ rfl; simp⟩
  simpa [clear] using move_lemma (i := i) 0 (by simp) hh s

theorem inc_run (i : ℕ) (s : Store) : Ens (inc i) s (· = s + unitR i) :=
  Ens.exec _ _

def copy (i j k : ℕ) : Cmd :=
  clear k ;; clear j ;; loop i (inc j ;; inc k) ;; loop k (inc i)

theorem ccopy (i j k : ℕ) : Prog (copy i j k) :=
  .seq (cclear k) (.seq (cclear j) (.seq (cloop i (.seq (cinc j) (cinc k))) (cloop k (cinc i))))

theorem copy_run (s : Store) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Ens (copy i j k) s (· = (s.update j (s i)).update k 0) := by
  refine (clear_run k s).seq ?_
  rintro _ rfl
  refine (clear_run j _).seq ?_
  rintro _ rfl
  have hb : ∀ v, Ens (inc j ;; inc k) v (· = v + (unitR j + unitR k)) := by
    intro v
    refine (inc_run j v).seq ?_
    rintro _ rfl
    rw [← add_assoc]
    exact inc_run _ _
  have hv : (unitR j + unitR k) i = 0 := by
    simp [unitR,hij,hik,Finsupp.single_eq_of_ne]
  have hw : unitR i k = 0 := Finsupp.single_eq_of_ne hik.symm
  refine (move_lemma _ hv hb _).seq ?_
  rintro _ rfl
  refine (move_lemma _ hw (inc_run i) _).weaken ?_
  rintro _ rfl
  apply Finsupp.ext
  intro l
  rcases eq_or_ne l i with rfl | hi
  · simp [Finsupp.update_apply,unitR,hij,hik,hik.symm,hjk.symm,Finsupp.single_eq_of_ne]
  rcases eq_or_ne l j with rfl | hj
  · simp [Finsupp.update_apply,unitR,hij,hik,hi,hjk,hjk.symm,Finsupp.single_eq_of_ne]
  rcases eq_or_ne l k with rfl | hk
  · simp [Finsupp.update_apply,unitR,hi,Finsupp.single_eq_of_ne]
  simp [Finsupp.update_apply,unitR,hi,hj,hk,hij,hik,Finsupp.single_eq_of_ne]

/-- Each computation leaves the registers above k free. -/
def Prefix (k : ℕ) (s t : Store) := ∀ j, j < k → t j = s j
def Writes (k v : ℕ) (s t : Store) := Prefix k s t ∧ t k = v

theorem Prefix.refl (k : ℕ) (s : Store) : Prefix k s s := fun _ _ => rfl
theorem Prefix.trans {u : Store} (a : Prefix i s t) (b : Prefix j t u) (h : i ≤ j) :
    Prefix i s u := fun l hl => (b l (hl.trans_le h)).trans (a l hl)

theorem write_copy (s : Store) (hij : i ≠ j) (hik : i < k) (hjk : j < k) :
    Ens (copy i j k) s (Writes j (s i) s) := by
  apply (copy_run s hij hik.ne hjk.ne).weaken
  rintro _ rfl
  exact ⟨fun l hl => by simp [Finsupp.update_apply,hl.ne,(hl.trans hjk).ne],
    by simp [Finsupp.update_apply,hjk.ne]⟩

abbrev Read (n : ℕ) := Fin n → ℕ
abbrev Input (n : ℕ) := List.Vector ℕ n
def args {n} (ρ : Read n) (s : Store) : Input n := List.Vector.ofFn (fun j => s (ρ j))

def Realize {n : ℕ} (f : Input n → ℕ) : Prop :=
  ∀ (ρ : Read n) k, (∀ i, ρ i < k) → ∃ P, Prog P ∧ ∀ s, Ens P s (Writes k (f (args ρ s)) s)

theorem args_eq {n} {ρ : Read n} (h : ∀ i, ρ i < k) (hp : Prefix k s t) :
    args ρ t = args ρ s := by
  unfold args
  congr 1
  funext i
  exact hp _ (h i)

/-- The arguments of a composition occupy consecutive registers. -/
theorem batch {m n} (g : Fin n → Input m → ℕ) (hg : ∀ i, Realize (g i))
    (ρ : Read m) (k : ℕ) (h : ∀ i, ρ i < k) :
    ∃ P, Prog P ∧ ∀ s, Ens P s
      (fun t => Prefix k s t ∧ ∀ i : Fin n, t (k+i.val) = g i (args ρ s)) := by
  induction n generalizing k with
  | zero =>
    exact ⟨Eq,.skip,fun s => ⟨⟨s,rfl⟩,by rintro _ rfl; exact ⟨.refl _ _,fun i => Fin.elim0 i⟩⟩⟩
  | succ n ih =>
    obtain ⟨P,hP,hp⟩ := hg 0 ρ k h
    obtain ⟨Q,hQ,hq⟩ := ih (fun i => g i.succ) (fun i => hg i.succ) (k+1)
      (fun i => Nat.lt_succ_of_lt (h i))
    refine ⟨P ;; Q,.seq hP hQ,fun s => (hp s).seq fun t ht => (hq t).weaken ?_⟩
    rintro u ⟨hu,hh⟩
    refine ⟨ht.1.trans hu (Nat.le_succ _),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hu k (Nat.lt_succ_self _)).trans ht.2
    · have h1 := hh j
      rw [args_eq h ht.1] at h1
      rw [Fin.val_succ, show k + (j.val+1) = k+1+j.val by omega]
      exact h1

theorem realize_comp {m n} (g : Fin n → Input m → ℕ) {f : Input n → ℕ}
    (hf : Realize f) (hg : ∀ i, Realize (g i)) :
    Realize (fun s => f (List.Vector.ofFn (fun i => g i s))) := by
  intro ρ k h
  obtain ⟨P,hP,hp⟩ := batch g hg ρ k h
  let l := k+n+1
  have hkl : k < l := by unfold l; omega
  obtain ⟨Q,hQ,hq⟩ := hf (fun i => k + i.val) l (fun i => by unfold l; omega)
  refine ⟨P ;; Q ;; copy l k (l+1),.seq hP (.seq hQ (ccopy _ _ _)),
    fun s => (hp s).seq fun t ht => (hq t).seq fun u hu => ?_⟩
  apply (write_copy u hkl.ne' (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hkl)).weaken
  intro v hv
  refine ⟨(ht.1.trans hu.1 hkl.le).trans hv.1 le_rfl,?_⟩
  rw [hv.2,hu.2]
  exact congrArg f (congrArg List.Vector.ofFn (funext ht.2))

theorem realize_get {n} (i : Fin n) : Realize (fun v => v.get i) := by
  intro ρ k h
  refine ⟨_,ccopy (ρ i) k (k+1),fun s => ?_⟩
  simp only [args,List.Vector.get_ofFn]
  exact write_copy _ (h i).ne (Nat.lt_succ_of_lt (h i)) (Nat.lt_succ_self _)

theorem realize_succ : Realize (n := 1) (fun v => v.head.succ) := by
  intro ρ k h
  obtain ⟨P,hP,hp⟩ := realize_get (0 : Fin 1) ρ k h
  refine ⟨P ;; inc k, .seq hP (cinc _), fun s => (hp s).seq fun t ht =>
    (inc_run k t).weaken ?_⟩
  rintro _ rfl
  refine ⟨fun l hl => ?_,?_⟩
  · simp [ht.1 l hl,unitR,Finsupp.single_eq_of_ne hl.ne]
  · simp [unitR,ht.2,List.Vector.get_zero]

theorem realize_zero : Realize (n := 0) (fun _ => 0) := by
  intro ρ k _
  refine ⟨_,cclear k,fun s => (clear_run k s).weaken ?_⟩
  rintro _ rfl
  exact ⟨fun j hj => by simp [Finsupp.update_apply,hj.ne], by simp⟩

open List.Vector

def argsRec {n : ℕ} (ρ : Read (n+1)) (k : ℕ) : Read (n+2) :=
  Fin.cases (k+1) (Fin.cases k (fun j => ρ j.succ))

theorem argsRec_lt {n} {ρ : Read (n+1)} (h : ∀ i, ρ i < k) :
    ∀ i, argsRec ρ k i < k+3 := by
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [argsRec]
  · simp only [argsRec,Fin.cases_succ,Fin.cases_zero]; omega
  · simpa [argsRec] using (h l.succ).trans (show k < k + 3 by omega)

theorem argsRec_eq {n} {ρ : Read (n+1)} (h : ∀ i, ρ i < k) (hp : Prefix k s t) :
    args (argsRec ρ k) t = t (k+1) ::ᵥ t k ::ᵥ (args ρ s).tail := by
  apply List.Vector.ext
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [args,argsRec]
  · simp only [args,List.Vector.get_ofFn,argsRec,Fin.cases_succ,Fin.cases_zero,List.Vector.get_cons_succ,List.Vector.get_cons_zero]
  · simp [args,argsRec,hp _ (h l.succ)]

theorem realize_prec {n} {f : Input n → ℕ} {g : Input (n+2) → ℕ}
    (hf : Realize f) (hg : Realize g) :
    Realize (fun v : Input (n+1) =>
      v.head.rec (f v.tail) (fun y z => g (y ::ᵥ z ::ᵥ v.tail))) := by
  intro ρ k h
  obtain ⟨P,hP,hp⟩ := hf (fun i => ρ i.succ) k (fun i => h i.succ)
  obtain ⟨Q,hQ,hq⟩ := hg (argsRec ρ k) (k+3) (argsRec_lt h)
  let body := Q ;; copy (k+3) k (k+4) ;; inc (k+1)
  have hc : Prog body := .seq hQ (.seq (ccopy _ _ _) (cinc _))
  refine ⟨P ;; clear (k+1) ;; copy (ρ 0) (k+2) (k+4) ;; loop (k+2) body,
    .seq hP (.seq (cclear _) (.seq (ccopy _ _ _) (cloop _ hc))), ?_⟩
  intro s
  let v := args ρ s
  let a : ℕ → ℕ := fun m : ℕ => m.rec (f v.tail) (fun y z => g (y ::ᵥ z ::ᵥ v.tail))
  let I := fun m (u : Store) =>
    u (k+2) + m = v.head ∧ Prefix k s u ∧ u k = a m ∧ u (k+1) = m
  have st : ∀ m u, I m u → m < v.head →
      Ens body (u.update (k+2) (u (k+2)-1)) (I (m+1)) := by
    rintro m u ⟨hcnt,hpr,hval,hidx⟩ hm
    let d := u.update (k+2) (u (k+2)-1)
    have hdp : Prefix k s d := fun j hj => by
      simp [d,Finsupp.update_apply,show j ≠ k+2 by omega,hpr j hj]
    have hargs : args (argsRec ρ k) d = m ::ᵥ a m ::ᵥ v.tail := by
      rw [argsRec_eq h hdp]
      simp [d,v,Finsupp.update_apply,hidx,hval]
    refine (hq d).seq fun w hw => ?_
    have hwk := hw.2
    rw [hargs] at hwk
    have hc1 : w (k+1) = m := by
      rw [hw.1 _ (by omega : k+1 < k+3)]
      simp [d,Finsupp.update_apply,hidx]
    have hc2 : w (k+2) = u (k+2)-1 := by
      rw [hw.1 _ (by omega : k+2 < k+3)]
      simp [d]
    refine (copy_run (i := k+3) (j := k) (k := k+4) w (by omega) (by omega)
      (by omega)).seq ?_
    rintro _ rfl
    refine (inc_run _ _).weaken ?_
    rintro _ rfl
    refine ⟨?_,?_,?_,?_⟩
    · simp [unitR,Finsupp.update_apply,Finsupp.single_eq_of_ne,hc2]
      omega
    · intro l hl
      have hh := hw.1 l (by omega)
      rw [hdp l hl] at hh
      simp [Finsupp.update_apply,unitR,Finsupp.single_eq_of_ne,hl.ne,hh,
        show l ≠ k+4 by omega, show l ≠ k+1 by omega]
    · simpa [unitR,Finsupp.update_apply,Finsupp.single_eq_of_ne,a] using hwk
    · simp [unitR,Finsupp.update_apply,hc1]
  refine (hp s).seq fun t ht => (clear_run _ _).seq ?_
  rintro _ rfl
  have h0 := h 0
  refine (copy_run (i := ρ 0) (j := k+2) (k := k+4) _
    (by omega) (by omega) (by omega)).seq ?_
  rintro _ rfl
  let u := (((t.update (k+1) 0).update (k+2) ((t.update (k+1) 0) (ρ 0))).update (k+4) 0)
  have hi : I 0 u := by
    refine ⟨?_,?_,?_,?_⟩
    · simp [u,Finsupp.update_apply,show ρ 0 ≠ k+1 by omega,v,args,ht.1 _ h0]
    · intro j hj
      simp [u,Finsupp.update_apply,show j ≠ k+1 by omega,show j ≠ k+2 by omega,
        show j ≠ k+4 by omega,ht.1 _ hj]
    · simpa [u,Finsupp.update_apply,a,v,args] using ht.2
    · simp [u,Finsupp.update_apply]
  exact (run_loop I (fun _ _ h => h.1) st hi).weaken fun v hv => ⟨hv.2.1,hv.2.2.1⟩

theorem primitive_realized {n} {f : Input n → ℕ} (hf : Nat.Primrec' f) : Realize f := by
  induction hf with
  | zero => exact realize_zero
  | succ => exact realize_succ
  | get i => exact realize_get i
  | comp g _ _ hf hg => exact realize_comp g hf hg
  | prec _ _ hf hg => exact realize_prec hf hg

open Nat.Partrec Nat.Partrec.Code Denumerable Encodable

def bounded (v : Input 2) : ℕ :=
  bif (evaln v.tail.head (ofNat Code v.head) 0).isSome then 0 else 1

theorem bounded_prim : _root_.Primrec bounded := by
  apply Primrec.cond _ (Primrec.const 0) (Primrec.const 1)
  exact Primrec.option_isSome.comp (primrec_evaln.comp
    (((Primrec.vector_head.comp Primrec.vector_tail).pair
      ((Primrec.ofNat Code).comp Primrec.vector_head)).pair (Primrec.const 0)))

def inputs : Read 2 := fun i => i.val

theorem bounded_iff (c : Code) (s : Store) (hs : s 0 = encode c) :
    bounded (args inputs s) = 0 ↔ (evaln (s 1) c 0).isSome = true := by
  simp [bounded,args,inputs,hs,Denumerable.ofNat_encode]
  cases evaln (s 1) c 0 <;> simp

theorem guess (n m : ℕ) :
    ∃ t, ReflTransGen (inc 1) (start n) t ∧ t 0 = n ∧ t 1 = m := by
  induction m with
  | zero =>
    exact ⟨_,.refl,start_zero _,Finsupp.single_eq_of_ne (by decide : (1:ℕ) ≠ 0)⟩
  | succ m ih =>
    obtain ⟨t,ht,ht0,ht1⟩ := ih
    refine ⟨t + unitR 1, ht.tail rfl,?_,?_⟩
    · simp [ht0,unitR,Finsupp.single_eq_of_ne]
    · simp [ht1,unitR]

theorem keep_input {n} (h : ReflTransGen (inc 1) (start n) t) : t 0 = n := by
  induction h with
  | refl => exact start_zero _
  | tail _ ht ih =>
    change _ = _ + unitR 1 at ht
    rw [ht]
    simp [ih,unitR,Finsupp.single_eq_of_ne]

/-- One register program for arbitrary codes. -/
theorem universal :
    ∃ R, Prog R ∧ ∀ c : Code, (eval c 0).Dom ↔ ∃ z, R (start (encode c)) z := by
  obtain ⟨P,hP,hp⟩ := primitive_realized (Nat.Primrec'.of_prim bounded_prim)
    inputs 2 (fun i => i.isLt)
  refine ⟨ReflTransGen (inc 1) ;; P ;; test 2,.seq (.star (cinc _)) (.seq hP (ctest _)),?_⟩
  intro c
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨m,hm⟩ := evaln_complete.mp hv
    obtain ⟨t,ht,ht0,ht1⟩ := guess (encode c) m
    obtain ⟨u,hu⟩ := (hp t).1
    refine ⟨u,t,ht,u,hu,rfl,?_⟩
    rw [((hp t).2 _ hu).2,bounded_iff c t ht0,ht1]
    exact Option.isSome_iff_exists.mpr ⟨v,hm⟩
  · rintro ⟨_,t,ht,u,hu,rfl,hzero⟩
    rw [((hp t).2 _ hu).2,bounded_iff c t (keep_input ht)] at hzero
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hzero
    exact ⟨v,evaln_complete.mpr ⟨_,hv⟩⟩

#print axioms GMachine.run_loop
#print axioms GMachine.copy_run
#print axioms GMachine.realize_comp
#print axioms GMachine.realize_prec
#print axioms GMachine.primitive_realized
#print axioms GMachine.bounded_prim
#print axioms GMachine.universal

end GMachine
end
