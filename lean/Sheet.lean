import Conic

noncomputable section
namespace Chen
open Polynomial Finset
variable {F : Type*} [Field F]

/-- A trace family stable under a Nielsen twist and the positive basis exchange.
    The hypotheses on traces exclude reducible, dihedral, and tetrahedral pairs. -/
structure Sheet (F : Type*) [Field F] where
  ok : F → F → F → Prop
  width : F → F → F → ℕ
  positive : ∀ {x y z}, ok x y z → 0 < width x y z
  period : ∀ {x y z}, ok x y z → ∀ n, Returns x y z n ↔ width x y z ∣ n
  regular : ∀ {x y z}, ok x y z → chi x y z ≠ 4
  live : ∀ {x y z}, ok x y z → y ≠ 0 ∨ z ≠ 0
  large : ∀ {x y z}, ok x y z → y = 0 → x^2 = 1 → z^2 ≠ 1
  rotate : ∀ {x y z}, ok x y z → ∀ n, ok x ((spin x)^[n] (y,z)).1 ((spin x)^[n] (y,z)).2
  flip : ∀ {x y z}, ok x y z → ok y x (x*y-z)

namespace Sheet
variable (S : Sheet F) {x y z : F} {m : ℕ}
def Global (m : ℕ) : Prop := ∀ {x y z}, S.ok x y z → S.width x y z ∣ m

lemma test (h : S.ok x y z) (hx : x ≠ 0 ∨ (2:F)=0) (n : ℕ) :
    u x n = 0 ↔ S.width x y z ∣ n :=
  ⟨fun hp => (S.period h n).mp (zero_return hp),
   fun hd => return_zero (S.regular h) (S.live h) hx ((S.period h n).mpr hd)⟩

lemma rotate_flip (h : S.ok x y z) (n : ℕ) :
    S.ok ((spin x)^[n] (y,z)).1 x
      (x*((spin x)^[n] (y,z)).1 - ((spin x)^[n] (y,z)).2) :=
  S.flip (S.rotate h n)

lemma global_root (hg : S.Global m) (h : S.ok x y z) : x * u x m = 0 := by
  by_cases hx : x=0
  · rw [hx,zero_mul]
  · rw [(S.test h (.inl hx) m).mpr (hg h),mul_zero]

lemma global_even (hg : S.Global m) (hm : Even m) (h : S.ok x y z) : u x m = 0 := by
  by_cases hx : x=0
  · obtain ⟨k,rfl⟩ := hm
    rw [hx,← two_mul,u_double,zero_mul]
  · exact (S.test h (.inl hx) m).mpr (hg h)

lemma zero_width (h : S.ok x y z) (hx : x=0) : S.width x y z ∣ 2 :=
  (S.period h 2).mp (zero_return (by rw [u_two,hx]))

lemma zero_partner (hg : S.Global m) (hm : Odd m) (h : S.ok x y z) (hy : y=0) :
    z^2=x^2 := by
  have hf := S.flip h
  have hd := S.zero_width hf hy
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hd' := Nat.dvd_gcd hd (hg hf)
  rw [hc.gcd_eq_one] at hd'
  obtain ⟨e,f,_,hf2,_,hs⟩ := (S.period hf 1).mpr hd'
  have he : x*y-z=f*x := congrArg Prod.fst hs
  rw [hy,mul_zero,zero_sub] at he
  calc
    z^2 = (-z)^2 := by ring
    _ = x^2 := by rw [he,mul_pow,hf2,one_mul]

def arc (x y z : F) (m : ℕ) (a : Fin m × Bool) : F × F :=
  mark (eps F a.2) ((spin x)^[a.1.val] (y,z))

lemma arc_inj (h : S.ok x y z) (hw : S.width x y z=m)
    (h2 : (2:F)≠0) : Function.Injective (arc x y z m) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ hh
  have ha := marked_unique (eps_sq (F:=F) b) (eps_sq (F:=F) c)
    (i:=i) (j:=j) (S.live h)
    (fun n hr => hw ▸ ((S.period h n).mp hr)) hh
  exact Prod.ext ha.1 (eps_inj h2 ha.2)

lemma arc_chi (x y z : F) (m : ℕ) (a : Fin m × Bool) :
    chi x (arc x y z m a).1 (arc x y z m a).2 = chi x y z := by
  rw [← spin_chi x y z a.1.val]
  simp only [arc,mark,chi]
  generalize (spin x)^[a.1.val] (y,z) = v
  linear_combination (v.1^2+v.2^2-x*v.1*v.2) * (eps_sq (F:=F) a.2)

lemma P_size {m : ℕ} (hm : 0<m) :
    (P (F:=F) m).natDegree + 1 = m ∧ P (F:=F) m ≠ 0 := by
  cases m with
  | zero => omega
  | succ m => exact ⟨by rw [(P_deg F m).1], (P_deg F m).2⟩

lemma odd_width (hg : S.Global m) (h : S.ok x y z) (hw : S.width x y z=m)
    (h2 : (2:F)≠0) : Odd m := by
  rcases Nat.even_or_odd m with hev | ho
  · have hpos := S.positive h
    rw [hw] at hpos
    obtain ⟨hdeg,hne⟩ := P_size (F:=F) hpos
    have root (a : Fin m × Bool) : (P m).eval (arc x y z m a).1=0 := by
      exact (u_zero_sign _ _ (eps_sq a.2) m).mpr (S.global_even hg hev (S.rotate_flip h a.1.val))
    have hc := (conic_bound_roots x _ _ (S.arc_inj h hw h2)
      (arc_chi x y z m) (P m) hne root).1
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
    omega
  · exact ho

lemma saturated (hg : S.Global m) (h : S.ok x y z) (hw : S.width x y z=m)
    (h2 : (2:F)≠0) (r : F) (hr : r*u r m = 0) :
    ∃ n : ℕ, ((spin x)^[n] (y,z)).1^2 = r^2 := by
  have hpos := S.positive h
  rw [hw] at hpos
  obtain ⟨hdeg,hne⟩ := P_size (F:=F) hpos
  have root (a : Fin m × Bool) : (X * P m).eval (arc x y z m a).1=0 := by
    rw [eval_mul, eval_X]
    have hz := S.global_root hg (S.rotate_flip h a.1.val)
    rcases mul_eq_zero.mp hz with hl | hu
    · simp [arc,mark,hl]
    · exact mul_eq_zero.mpr (.inr ((u_zero_sign _ _ (eps_sq a.2) m).mpr hu))
  have hc := (conic_bound_roots x _ _ (S.arc_inj h hw h2)
    (arc_chi x y z m) (X * P m) (mul_ne_zero X_ne_zero hne) root).2
  have he : (X * P (F:=F) m).natDegree * 2 ≤ Fintype.card (Fin m × Bool) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,natDegree_X_mul hne,hdeg]
  obtain ⟨a,ha⟩ := hc he r (by rw [eval_mul,eval_X]; exact hr)
  refine ⟨a.1.val, ?_⟩
  rw [← ha]
  simp only [arc,mark,mul_pow,eps_sq,one_mul]

lemma forced (hg : S.Global m) (h : S.ok x y z) (hw : S.width x y z=m)
    (h2 : (2:F)≠0) : chi x y z = 2*x^2 ∧
    ∃ t, S.ok x 0 t ∧ t^2=x^2 := by
  have ho := S.odd_width hg h hw h2
  obtain ⟨i,hi⟩ := S.saturated hg h hw h2 0 (by simp)
  have hv : ((spin x)^[i] (y,z)).1=0 := by simpa [sq] using hi
  have ht := S.rotate h i
  have hc := spin_chi x y z i
  rw [hv] at ht hc
  have hz := S.zero_partner hg ho ht rfl
  refine ⟨?_,_,ht,hz⟩
  rw [← hc]
  unfold chi
  rw [hz]
  ring

lemma characteristic_two (hg : S.Global m) (h : S.ok x y z) (hw : S.width x y z=m)
    (h2 : (2:F)=0) : False := by
  have hp := S.positive h
  rw [hw] at hp
  have hit {a b c} (ha : S.ok a b c) : u a m=0 :=
    (S.test ha (.inr h2) m).mpr (hg ha)
  rcases Nat.even_or_odd m with ⟨d,hd⟩ | ⟨d,hd⟩
  · rw [← two_mul] at hd
    have hz := hit h
    rw [hd,u_even,h2,zero_mul,zero_sub,mul_neg] at hz
    by_cases hx : x=0
    · have ht := S.zero_width h hx
      rw [hw] at ht
      have hm : m=2 := by have := Nat.le_of_dvd (by decide : 0<2) ht; omega
      have hy := hit (S.flip h)
      have hz' := hit (S.rotate_flip h 1)
      rw [hm,u_two] at hy hz'
      exact (S.live h).elim (fun ne => ne hy) (fun ne => ne hz')
    · have he : u x d=0 := by simpa [hx] using hz
      have hdv := (S.test h (.inr h2) d).mp he
      rw [hw] at hdv
      have := Nat.le_of_dvd (show 0<d by omega) hdv
      omega
  · have hdeg : (P (F:=F) (d+1) - P d).natDegree=d ∧ P (F:=F) (d+1) - P d ≠ 0 := by
      cases d with
      | zero => simp [P]
      | succ d =>
        have hlt : (P (F:=F) (d+1)).natDegree < (P (F:=F) (d+2)).natDegree := by
          rw [(P_deg F d).1,(P_deg F (d+1)).1]; omega
        have he := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (P_deg F (d+1)).1
        exact ⟨he,fun hz => by rw [hz,natDegree_zero] at he; omega⟩
    let f (i : Fin m) := (spin x)^[i.val] (y,z)
    have inj : Function.Injective f := by
      intro i j hij
      exact (marked_unique (one_pow 2) (one_pow 2) (i:=i) (j:=j) (S.live h)
        (fun n hr => hw ▸ ((S.period h n).mp hr)) (congrArg (mark 1) hij)).1
    have root (i : Fin m) : (P (d+1) - P d).eval (f i).1=0 := by
      have hroot : u (f i).1 m = 0 := hit (S.rotate_flip h i.val)
      rw [hd,u_odd] at hroot
      rw [eval_sub]
      rcases mul_eq_zero.mp hroot with ha | ha
      · exact ha
      · change u (f i).1 (d+1) - u (f i).1 d = 0
        linear_combination ha - (u (f i).1 d)*h2
    have hc := (conic_bound_roots x _ _ inj (fun i => spin_chi x y z i.val)
      _ hdeg.2 root).1
    rw [hdeg.1,Fintype.card_fin] at hc
    omega

#print axioms forced
#print axioms characteristic_two
end Sheet
end Chen
