import NoFull
import FullCRT
import Mathlib.Dynamics.PeriodicPts.Defs

noncomputable section
namespace Chen
open Function
variable {F : Type*} [Field F]

structure Triple (F : Type*) where
  x : F
  y : F
  z : F

def Signed (a b : Triple F) : Prop :=
  ∃ e f : F, e^2=1 ∧ f^2=1 ∧ a.x=e*b.x ∧ a.y=f*b.y ∧ a.z=e*f*b.z

def signoid (F : Type*) [Field F] : Setoid (Triple F) where
  r := Signed
  iseqv := by
    constructor
    · exact fun a => ⟨1,1,one_pow _,one_pow _,by simp⟩
    · rintro a b ⟨e,f,he,hf,hx,hy,hz⟩
      refine ⟨e,f,he,hf,?_,?_,?_⟩
      · rw [hx,←mul_assoc,←sq,he,one_mul]
      · rw [hy,←mul_assoc,←sq,hf,one_mul]
      · rw [hz,←mul_assoc (e*f) (e*f),←sq,mul_pow,he,hf,one_mul,one_mul]
    · rintro a b c ⟨e,f,he,hf,hx,hy,hz⟩ ⟨g,h,hg,hh,hx',hy',hz'⟩
      refine ⟨e*g,f*h,by rw [mul_pow,he,hg,one_mul],by rw [mul_pow,hf,hh,one_mul],?_,?_,?_⟩
      · rw [hx,hx',mul_assoc]
      · rw [hy,hy',mul_assoc]
      · rw [hz,hz'];ring

abbrev Point (F : Type*) [Field F] := Quotient (signoid F)
def pt (x y z : F) : Point F := Quotient.mk (signoid F) ⟨x,y,z⟩

lemma pt_eq {x y z a b c : F} :
    pt x y z = pt a b c ↔ ∃ e f : F, e^2=1 ∧ f^2=1 ∧ x=e*a ∧ y=f*b ∧ z=e*f*c :=
  @Quotient.eq _ (signoid F) _ _

def raw (i : Bool) (v : Triple F) : Triple F :=
  if i then ⟨v.z,v.y,v.y*v.z-v.x⟩ else ⟨v.x,v.z,v.x*v.z-v.y⟩

lemma raw_signed (i : Bool) {a b : Triple F} (h : Signed a b) :
    Signed (raw i a) (raw i b) := by
  obtain ⟨e,f,he,hf,hx,hy,hz⟩ := h
  have hef : (e*f)^2=1 := by rw [mul_pow,he,hf,one_mul]
  cases i with
  | false =>
    refine ⟨e,e*f,he,hef,hx,hz,?_⟩
    simp only [raw, Bool.false_eq_true, ↓reduceIte,hx,hy,hz]
    linear_combination (f*b.y)*he
  | true =>
    refine ⟨e*f,f,hef,hf,hz,hy,?_⟩
    simp only [raw, ↓reduceIte,hx,hy,hz]
    linear_combination (e*b.x)*hf

def move (i : Bool) : Point F → Point F :=
  Quotient.map (raw i) (fun _ _ h => raw_signed i h)

lemma mvT (x y z : F) : move false (pt x y z) = pt x z (x*z-y) := rfl
lemma mvU (x y z : F) : move true (pt x y z) = pt z y (y*z-x) := rfl

lemma pt_spin (x y z : F) (n : ℕ) :
    (move false)^[n] (pt x y z) =
      pt x ((spin x)^[n] (y,z)).1 ((spin x)^[n] (y,z)).2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',mvT];rfl

lemma pt_return (x y z : F) (n : ℕ) :
    Returns x y z n ↔ minimalPeriod (move false) (pt x y z) ∣ n := by
  rw [← isPeriodicPt_iff_minimalPeriod_dvd]
  change _ ↔ (move false)^[n] (pt x y z) = pt x y z
  rw [pt_spin,pt_eq]
  constructor
  · rintro ⟨e,f,he,hf,hx,ha⟩
    exact ⟨e,f,he,hf,hx.symm,congrArg Prod.fst ha,congrArg Prod.snd ha⟩
  · rintro ⟨e,f,he,hf,hx,ha,hb⟩
    exact ⟨e,f,he,hf,hx.symm,Prod.ext ha hb⟩

/-- A positive orbit of the two elementary moves. -/
inductive Reach (p : Point F) : Point F → Prop
  | here : Reach p p
  | next {q : Point F} (i : Bool) : Reach p q → Reach p (move i q)

lemma Reach.trans {p q r : Point F} (h : Reach p q) (k : Reach q r) : Reach p r := by
  induction k with
  | here => exact h
  | next i _ ih => exact .next i ih

lemma Reach.iter {p q : Point F} (h : Reach p q) (i : Bool) (n : ℕ) :
    Reach p ((move i)^[n] q) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply'];exact .next i ih

structure Regular (p : Point F) : Prop where
  irreducible : ∀ {x y z}, Reach p (pt x y z) → chi x y z ≠ 4
  nonDihedral : ∀ {x y z}, Reach p (pt x y z) → y ≠ 0 ∨ z ≠ 0
  nonTetrahedral : ∀ {x y z}, Reach p (pt x y z) → y = 0 → x^2=1 → z^2 ≠ 1

structure Periodic (p : Point F) (D : ℕ) : Prop where
  pos : 0 < D
  kill : ∀ {q}, Reach p q → ∀ i, (move i)^[D] q = q
  cross : ∀ {q}, Reach p q → ∀ i j a b, D ∣ a*b →
    (move i)^[a] ((move j)^[b] q) = (move j)^[b] ((move i)^[a] q)

namespace Periodic
variable {p : Point F} {D : ℕ} (h : Periodic p D)
include h

lemma backwards {q : Point F} (hq : Reach p q) (i : Bool) :
    (move i)^[D-1] (move i q) = q := by
  rw [← iterate_succ_apply, show (D-1).succ=D by have := h.pos; omega]
  exact h.kill hq i

lemma reverse {q : Point F} (hq : Reach p q) : Reach q p := by
  induction hq with
  | here => exact .here
  | @next s i hs ih =>
    have ht := (Reach.here (p:=move i s)).iter i (D-1)
    rw [h.backwards hs i] at ht
    exact ht.trans ih

lemma exchange {x y z : F} (ht : Reach p (pt x y z)) : Reach p (pt y x (x*y-z)) := by
  have hs := (Reach.next false ht).iter true (D-1)
  have hq : move true (pt y z x) = move false (pt x y z) := by rw [mvU,mvT,mul_comm z x]
  rw [← hq] at hs
  have hn : Reach p (pt y z x) := by
    have eq : (move true)^[D-1] (move true (pt y z x)) = pt y z x := by
      rw [← iterate_succ_apply,show (D-1).succ=D by have := h.pos; omega]
      have hm := h.kill (Reach.next false ht) true
      rw [← hq] at hm
      have hinj : Function.Injective (move true : Point F → Point F) := by
        let undo (t : Triple F) : Triple F := ⟨t.y*t.x-t.z,t.y,t.x⟩
        have hcompat {a b : Triple F} (hrel : Signed a b) : Signed (undo a) (undo b) := by
          obtain ⟨e,f,he,hf,hx,hy,hz⟩ := hrel
          refine ⟨e*f,f,by rw [mul_pow,he,hf,one_mul],hf,?_,hy,?_⟩
          · simp only [undo,hx,hy,hz];ring
          · simp only [undo,hx];linear_combination -(e*b.x)*hf
        let inv : Point F → Point F := Quotient.map undo (fun _ _ h0 => hcompat h0)
        have hi : LeftInverse inv (move true) := by
          intro a
          refine Quotient.inductionOn a ?_
          rintro ⟨u,v,w⟩
          change pt (v*w-(v*w-u)) v w=pt u v w
          rw [sub_sub_cancel]
        exact hi.injective
      apply hinj
      rw [← Function.iterate_succ_apply' (move true) D, Function.iterate_succ_apply (move true) D]
      exact hm
    rw [eq] at hs
    exact hs
  have hf := Reach.next false hn
  rw [mvT,mul_comm y x] at hf
  exact hf

def sheet (good : Regular p) (_h : Periodic p D) : Sheet F where
  ok x y z := Reach p (pt x y z)
  width x y z := minimalPeriod (move false) (pt x y z)
  positive hq := IsPeriodicPt.minimalPeriod_pos _h.pos (_h.kill hq false)
  period _ := pt_return _ _ _
  live := fun hh => good.nonDihedral hh
  large := fun hh => good.nonTetrahedral hh
  regular := fun hh => good.irreducible hh
  rotate hq n := by rw [← pt_spin]; exact hq.iter false n
  flip hq := _h.exchange hq

end Periodic

#print axioms Periodic.exchange
end Chen

namespace Chen
open Function
variable {F : Type*} [Field F] {p : Point F} {D : ℕ}

abbrev Fiber (p : Point F) := {q : Point F // Reach p q}
def action (i : Bool) (n : ℕ) (a : Fiber p) : Fiber p :=
  ⟨(move i)^[n] a.val,a.property.iter i n⟩

lemma transfer (P : Fiber p → Prop)
    (step : ∀ t : Fiber p, ∀ i, P t → P (action i 1 t))
    {a q : Point F} (ha : Reach p a) (hs : P ⟨a,ha⟩) (hpath : Reach a q) :
    ∀ hq, P ⟨q,hq⟩ := by
  induction hpath with
  | here => exact fun _ => hs
  | @next w i h ih =>
    intro _
    exact step ⟨w,ha.trans h⟩ i (ih _)

def dynamics (h : Periodic p D) : Twists (Fiber p) where
  act := action
  zero _ _ := rfl
  add _ _ _ _ := Subtype.ext (iterate_add_apply _ _ _ _)
  inj i n := by
    have hi : Injective (action i (p:=p) 1) := by
      intro a b hab
      have hval : move i a.val = move i b.val := congrArg Subtype.val hab
      apply Subtype.ext
      rw [← h.backwards a.property i, hval, h.backwards b.property i]
    induction n with
    | zero => exact injective_id
    | succ n ih =>
      intro a b heq
      apply ih
      apply hi
      apply Subtype.ext
      have hv := congrArg Subtype.val heq
      simp only [action, iterate_succ_apply'] at hv ⊢
      exact hv
  connect x y P hs step := transfer P step x.property hs ((h.reverse x.property).trans y.property)
    y.property
  width a := minimalPeriod (move false) a.val
  positive a := IsPeriodicPt.minimalPeriod_pos h.pos (h.kill a.property false)
  period a n := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    exact ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩

theorem no_periodic (good : Regular p) (h : Periodic p D) : False := by
  have hlocal : (dynamics h).Local D :=
    ⟨h.pos,fun i x => Subtype.ext (h.kill x.property i),
      fun i j a b x hab => Subtype.ext (h.cross x.property i j a b hab)⟩
  obtain ⟨⟨w,hw⟩,hmax⟩ := (dynamics h).full_cycle hlocal ⟨p,.here⟩
  obtain ⟨⟨x,y,z⟩,he⟩ := Quotient.exists_rep w
  subst w
  let S := Periodic.sheet good h
  have hg : S.Global (S.width x y z) := fun {_ _ _} ha => hmax ⟨_,ha⟩
  exact S.no_full_cycle hg hw rfl

#print axioms no_periodic
end Chen
