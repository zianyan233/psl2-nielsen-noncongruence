import Signed
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section
namespace Chen
open Matrix
variable {F : Type*} [Field F]

/-- Letters are read from left to right, acting on the right of the basis. -/
def follow (p : Point F) : List Bool → Point F
  | [] => p
  | i::is => follow (move i p) is

lemma follow_append (p : Point F) (v w : List Bool) :
    follow p (v++w) = follow (follow p v) w := by
  induction v generalizing p with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append, follow, ih]

lemma follow_replicate (p : Point F) (i : Bool) (n : ℕ) :
    follow p (List.replicate n i) = (move i)^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,follow,ih,Function.iterate_succ_apply]

lemma Reach.word {p q : Point F} (h : Reach p q) : ∃ w, follow p w=q := by
  induction h with
  | here => exact ⟨[],rfl⟩
  | next i _ ih =>
    obtain ⟨w,rfl⟩ := ih
    exact ⟨w++[i],by rw [follow_append]; rfl⟩

def elementary (D : ℕ) (i : Bool) (a : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod D) :=
  if i then !![1,0;a,1] else !![1,a;0,1]

lemma elementary_zero (D : ℕ) (i : Bool) : elementary D i 0 = 1 := by
  cases i <;> simp [elementary, Matrix.one_fin_two]

lemma elementary_period (D : ℕ) (i : Bool) : elementary D i D = 1 := by
  cases i <;> simp [elementary, Matrix.one_fin_two]

lemma elementary_add (D : ℕ) (i : Bool) (a b : ℕ) :
    elementary D i a * elementary D i b = elementary D i (a+b) := by
  cases i <;> simp [elementary, add_comm]

lemma elementary_comm {D a b : ℕ} (i j : Bool) (h : D ∣ a*b) :
    elementary D i a * elementary D j b = elementary D j b * elementary D i a := by
  have hab : (a : ZMod D) * b = 0 := by rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]; exact h
  have hba : (b : ZMod D) * a = 0 := by rw [mul_comm,hab]
  cases i <;> cases j <;> simp [elementary, hab,hba,add_comm]

def homology (D : ℕ) : List Bool → Matrix (Fin 2) (Fin 2) (ZMod D)
  | [] => 1
  | i::is => elementary D i 1 * homology D is

lemma homology_append (D : ℕ) (v w : List Bool) :
    homology D (v++w) = homology D v * homology D w := by
  induction v with
  | nil => simp [homology]
  | cons i v ih => simp only [List.cons_append,homology,ih,mul_assoc]

lemma homology_replicate (D : ℕ) (n : ℕ) (i : Bool) :
    homology D (List.replicate n i) = elementary D i n := by
  induction n with
  | zero => rw [elementary_zero];rfl
  | succ n ih => rw [List.replicate_succ,homology,ih,elementary_add,add_comm]

/-- Explicit separation by positive Nielsen words at every proposed level. -/
theorem word_separation (p : Point F) (good : Regular p) (D : ℕ) (hD : 0 < D) :
    ∃ v w : List Bool, homology D v = homology D w ∧ follow p v ≠ follow p w := by
  by_contra hn
  have hfac {v w : List Bool} (h : homology D v = homology D w) : follow p v = follow p w := by
    by_contra hne
    exact hn ⟨v,w,h,hne⟩
  apply no_periodic good (D:=D)
  refine ⟨hD,?_,?_⟩
  · intro q hq i
    obtain ⟨w,rfl⟩ := hq.word
    rw [← follow_replicate, ← follow_append]
    apply hfac
    rw [homology_append,homology_replicate,elementary_period,mul_one]
  · intro q hq i j a b hab
    obtain ⟨w,rfl⟩ := hq.word
    simp only [← follow_replicate, ← follow_append]
    apply hfac
    simp only [homology_append,homology_replicate,mul_assoc]
    rw [elementary_comm i j hab]

#print axioms word_separation
end Chen
