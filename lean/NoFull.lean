import Sheet

noncomputable section
namespace Chen
variable {F : Type*} [Field F]

lemma root_congr {x y : F} (h : x^2=y^2) (m : ℕ) :
    u x m=0 ↔ u y m=0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rw [h]
  · rw [h, ← neg_one_mul y]
    exact u_zero_sign y (-1) (by simp) m

lemma chi_flip (x y z : F) : chi y x (x*y-z) = chi x y z := by unfold chi; ring

namespace Sheet
variable (S : Sheet F) {x y z : F} {m : ℕ}

lemma swap_force (hg : S.Global m) (h : S.ok x y z) (h2 : (2:F)≠0) (i : ℕ)
    (hi : S.width ((spin x)^[i] (y,z)).1 x
      (x * ((spin x)^[i] (y,z)).1 - ((spin x)^[i] (y,z)).2) = m) :
    chi x y z = 2 * ((spin x)^[i] (y,z)).1 ^ 2 := by
  have hq := (S.forced hg (S.rotate_flip h i) hi h2).1
  rw [chi_flip, spin_chi] at hq
  exact hq

lemma semisimple (hg : S.Global m) (h : S.ok x y z) (hw : S.width x y z=m)
    (h2 : (2:F)≠0) (hx : x≠0) : x^2=1 ∨ x^2=4 := by
  have hK := (S.forced hg h hw h2).1
  have hx2 : x^2 - 2 ≠ 0 := by
    intro hh
    apply S.regular h
    linear_combination hK + 2*hh
  have ht := S.test h (.inl hx)
  rw [hw] at ht
  have hu : u x (2*m)=0 := (ht _).mpr (dvd_mul_left m 2)
  rw [u_double] at hu
  have hr := (mul_eq_zero.mp hu).resolve_left hx
  obtain ⟨i,hi⟩ := S.saturated hg h hw h2 (x^2-2) (by rw [hr,mul_zero])
  let a := ((spin x)^[i] (y,z)).1
  let b := ((spin x)^[i] (y,z)).2
  have ha : a≠0 := fun he => pow_ne_zero 2 hx2 (hi.symm.trans (by change a^2=0; rw [he];ring))
  let d := S.width a x (x*a-b)
  have hv : S.ok a x (x*a-b) := S.rotate_flip h i
  have hda : u a d=0 := (S.test hv (.inl ha) d).mpr (dvd_refl _)
  have hdb := (root_congr hi d).mp hda
  have hdc : u x (2*d)=0 := by rw [u_double,hdb,mul_zero]
  have hd := (Nat.coprime_two_right.mpr (S.odd_width hg h hw h2)).dvd_of_dvd_mul_left
    ((ht _).mp hdc)
  have he : d=m := Nat.dvd_antisymm (hg hv) hd
  have hsq : x^2 = (x^2-2)^2 := by
    apply mul_left_cancel₀ h2
    rw [← hK, ← hi]
    exact S.swap_force hg h h2 i he
  have hh : (x^2-1)*(x^2-4)=0 := by linear_combination -hsq
  simpa only [mul_eq_zero,sub_eq_zero] using hh

lemma unipotent_prime (h : S.ok x y z) (hw : S.width x y z=m)
    (hx : x≠0) (h4 : x^2=4) : m.Prime := by
  have he (d : ℕ) : ringChar F ∣ d ↔ m ∣ d := by
    rw [← ringChar.spec, ← u_at_two]
    have he := S.test h (.inl hx) d
    rw [hw] at he
    exact (root_congr (x:=2) (y:=x) (by rw [h4];ring) d).trans he
  have hp := S.positive h
  rw [hw] at hp
  have heq : ringChar F=m := Nat.dvd_antisymm ((he m).mpr (dvd_refl _))
    ((he _).mp (dvd_refl _))
  have hch := CharP.char_is_prime_or_zero F (ringChar F)
  rw [heq] at hch
  exact hch.resolve_right hp.ne'

lemma unipotent (hg : S.Global m) (h : S.ok x 0 z) (hw : S.width x 0 z=m)
    (h2 : (2:F)≠0) (hx : x≠0) (h4 : x^2=4) (hz : z^2=x^2) : x^2=1 := by
  have hm := S.unipotent_prime h hw hx h4
  have hz0 : z≠0 := by
    intro he
    apply pow_ne_zero 2 hx
    rw [← hz,he];ring
  let w := (spin x)^[2] ((0:F),z)
  have hw1 : w.1=x*z := by simp [w,Function.iterate_succ_apply',spin]
  have hn : w.1≠0 := by rw [hw1]; exact mul_ne_zero hx hz0
  have hs : S.ok w.1 x (x*w.1-w.2) := S.rotate_flip h 2
  have hwm := (Nat.dvd_prime hm).mp (hg hs)
  have hne : S.width w.1 x (x*w.1-w.2) ≠ 1 := by
    intro hu
    have ht := (S.test hs (.inl hn) 1).mpr (by rw [hu])
    simp at ht
  have hf : chi x 0 z = 2 * w.1 ^ 2 := S.swap_force hg h h2 2 (hwm.resolve_left hne)
  have he : 2*x^2=2*(x*z)^2 := by
    rw [← (S.forced hg h hw h2).1,hf,hw1]
  rw [mul_pow,hz] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [mul_one]
  exact (mul_left_cancel₀ h2 he).symm

theorem no_full_cycle (hg : S.Global m) (h : S.ok x y z) (hw : S.width x y z=m) :
    False := by
  by_cases h2 : (2:F)=0
  · exact S.characteristic_two hg h hw h2
  obtain ⟨_,t,ht,ht2⟩ := S.forced hg h hw h2
  have hx : x≠0 := by
    intro he
    apply (S.live ht).resolve_left (not_not.mpr rfl)
    simpa [he,sq] using ht2
  have hw' : S.width x 0 t=m := by
    have he (d : ℕ) : S.width x 0 t ∣ d ↔ m ∣ d := by
      rw [← S.test ht (.inl hx), S.test h (.inl hx),hw]
    exact Nat.dvd_antisymm (hg ht) ((he _).mp (dvd_refl _))
  have hx1 : x^2=1 := (S.semisimple hg h hw h2 hx).elim id
    (fun h4 => S.unipotent hg ht hw' h2 hx h4 ht2)
  exact S.large ht rfl hx1 (ht2.trans hx1)

#print axioms no_full_cycle
end Sheet
end Chen
