import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The trace recursion for two-generator Nielsen orbits. -/
noncomputable section
namespace Chen
open Polynomial
variable {F : Type*} [Field F]

def chi (x y z : F) := x^2 + y^2 + z^2 - x*y*z

def spin (x : F) (v : F × F) : F × F := (v.2, x * v.2 - v.1)

def P : ℕ → F[X]
  | 0 => 0
  | 1 => 1
  | n+2 => X * P (n+1) - P n

def u (x : F) (n : ℕ) := (P n).eval x

@[simp] lemma u_zero (x : F) : u x 0 = 0 := by simp [u,P]
@[simp] lemma u_one (x : F) : u x 1 = 1 := by simp [u,P]
lemma u_next (x : F) (n : ℕ) : u x (n+2) = x * u x (n+1) - u x n := by
  simp [u,P]
@[simp] lemma u_two (x : F) : u x 2 = x := by rw [u_next]; simp
@[simp] lemma u_three (x : F) : u x 3 = x^2 - 1 := by rw [u_next]; simp [sq]

lemma P_deg (F : Type*) [Field F] (n : ℕ) :
    (P (F := F) (n+1)).natDegree = n ∧ P (F := F) (n+1) ≠ 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n hn hn' =>
    have ha := natDegree_X_mul hn'.2
    rw [hn'.1] at ha
    have h := natDegree_sub_eq_left_of_natDegree_lt (p := X * P (F := F) (n+2))
      (q := P (F := F) (n+1)) (by rw [ha, hn.1]; omega)
    have he : (P (F := F) (n+2+1)).natDegree = n+2 := by rw [P,h,ha]
    exact ⟨he, fun hz => by rw [hz,natDegree_zero] at he; omega⟩

lemma spin_formula (x y z : F) (n : ℕ) :
    (spin x)^[n] (y,z) =
      (u x (n+1) * y + u x n * (z - x*y), u x (n+1) * z - u x n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, u_next]
    unfold spin
    ext <;> dsimp <;> ring

lemma spin_chi (x y z : F) (n : ℕ) :
    chi x ((spin x)^[n] (y,z)).1 ((spin x)^[n] (y,z)).2 = chi x y z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    conv_rhs => rw [← ih]
    simp only [spin, chi]
    ring

lemma u_unit (x : F) (n : ℕ) :
    u x (n+1)^2 + u x n ^ 2 - x * u x n * u x (n+1) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [u_next]; linear_combination ih

lemma u_double (x : F) (n : ℕ) : u x (2*n) = x * u (x^2-2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn' =>
    rw [u_next (x^2-2), mul_sub, mul_left_comm x, ← hn, ← hn']
    rw [show 2*(n+2)=2*n+4 by omega, show 2*(n+1)=2*n+2 by omega]
    rw [u_next x (2*n+2), u_next x (2*n+1), u_next x (2*n)]
    ring

lemma u_add (x : F) (k n : ℕ) : u x (k+n) =
    u x (k+1) * u x n + u x k * (u x (n+1) - x*u x n) := by
  have h := congrArg Prod.fst (Function.iterate_add_apply (spin x) k n ((0:F),1))
  rw [spin_formula, spin_formula x 0 1 n, spin_formula] at h
  simpa using h

lemma u_even (x : F) (n : ℕ) : u x (2*n) = u x n * (2*u x (n+1) - x*u x n) := by
  rw [two_mul, u_add]; ring

lemma u_odd (x : F) (n : ℕ) : u x (2*n+1) =
    (u x (n+1) - u x n) * (u x (n+1) + u x n) := by
  rw [show 2*n+1=n+1+n by omega, u_add, u_next]; ring

lemma u_at_two (n : ℕ) : u (2 : F) n = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn' => rw [u_next, hn', hn]; push_cast; ring

lemma u_sign (x e : F) (he : e^2 = 1) (n : ℕ) :
    u (e*x) (n+1) = e^n * u x (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn' =>
    rw [u_next, u_next x (n+1), hn', hn, pow_add e n 2, pow_succ e]
    linear_combination (e^n * u x (n+1)) * he

lemma u_zero_sign (x e : F) (he : e^2 = 1) (n : ℕ) : u (e*x) n = 0 ↔ u x n = 0 := by
  have hn : e ≠ 0 := by intro h; simp [h] at he
  cases n with
  | zero => simp
  | succ n => rw [u_sign x e he]; simp [hn]

lemma spin_scalar (x y z : F) (n : ℕ) (h : u x n = 0) :
    ∃ e : F, e^2=1 ∧ (spin x)^[n] (y,z) = (e*y,e*z) := by
  refine ⟨u x (n+1), ?_, by simp [spin_formula,h]⟩
  simpa [h] using u_unit x n

lemma scalar_of_vector {x y z a b e : F}
    (hK : chi x y z ≠ 4) (hv : y ≠ 0 ∨ z ≠ 0) (he : e^2=1)
    (h : b^2 + a^2 - x*a*b = 1)
    (h₁ : b*y + a*(z-x*y) = e*y) (h₂ : b*z - a*y = e*z) : a=0 := by
  have det : (b-e)^2 - x*a*(b-e) + a^2 = 0 := by
    rcases hv with hy | hz
    · apply (mul_eq_zero.mp (show ((b-e)^2 - x*a*(b-e) + a^2)*y=0 from ?_)).resolve_right hy
      linear_combination (b-e)*h₁ - a*h₂
    · apply (mul_eq_zero.mp (show ((b-e)^2 - x*a*(b-e) + a^2)*z=0 from ?_)).resolve_right hz
      linear_combination a*h₁ + (b-e-x*a)*h₂
  have tr : 2*b-x*a=2*e := by
    have hn : e ≠ 0 := by intro h'; simp [h'] at he
    apply mul_left_cancel₀ hn
    linear_combination h - det - he
  have discr : (x^2-4)*a^2=0 := by
    linear_combination (2*b-x*a+2*e)*tr - 4*h + 4*he
  by_contra ha
  have hx := (mul_eq_zero.mp discr).resolve_right (pow_ne_zero 2 ha)
  have hpair : a*(y^2+z^2-x*y*z)=0 := by linear_combination z*h₁ - y*h₂
  have hp := (mul_eq_zero.mp hpair).resolve_left ha
  apply hK
  unfold chi
  linear_combination hx + hp

lemma u_of_spin {x y z e : F} {n : ℕ}
    (hK : chi x y z ≠ 4) (hv : y ≠ 0 ∨ z ≠ 0) (he : e^2=1)
    (hs : (spin x)^[n] (y,z) = (e*y,e*z)) : u x n = 0 := by
  rw [spin_formula, Prod.mk.injEq] at hs
  exact scalar_of_vector hK hv he (u_unit x n) hs.1 hs.2

#print axioms u_of_spin
#print axioms u_double
end Chen
