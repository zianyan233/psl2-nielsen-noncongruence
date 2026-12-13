import Spine

noncomputable section
namespace Chen
open Finset

/-- The two elementary twists on a transitive finite orbit.  No assumption
    about the element -I, the geometric level, or the congruence level. -/
structure Twists (A : Type*) where
  act : Bool → ℕ → A → A
  zero : ∀ i x, act i 0 x = x
  add : ∀ i a b x, act i (a+b) x = act i a (act i b x)
  inj : ∀ i a, Function.Injective (act i a)
  connect : ∀ (x y : A) (P : A → Prop), P x → (∀ (t : A) i, P t → P (act i 1 t)) → P y
  width : A → ℕ
  positive : ∀ x, 0 < width x
  period : ∀ x n, act false n x = x ↔ width x ∣ n

namespace Twists
variable {A : Type*} (G : Twists A)

/-- Necessary conditions when the action factors modulo D. Indeed both
    elementary matrices have D-th power 1 modulo D, and their a- and b-th
    powers commute modulo D whenever D divides a*b. -/
structure Local (D : ℕ) : Prop where
  pos : 0 < D
  kill : ∀ i x, G.act i D x = x
  cross : ∀ i j a b x, D ∣ a*b →
    G.act i a (G.act j b x) = G.act j b (G.act i a x)

variable {D e f : ℕ}

lemma by_level (h : G.Local D) (i : Bool) (x : A) (a b : ℕ) (hab : a ≡ b [MOD D]) :
    G.act i a x = G.act i b x := by
  have step (m : ℕ) : G.act i (D*m) x = x := by
    induction m with
    | zero => rw [mul_zero,G.zero]
    | succ m ih => rw [Nat.mul_succ,G.add,h.kill,ih]
  have reduce (n : ℕ) : G.act i (n%D) x = G.act i n x := by
    calc
      _ = G.act i (n%D) (G.act i (D*(n/D)) x) := by rw [step]
      _ = _ := by rw [← G.add,Nat.mod_add_div]
  rw [← reduce a,← reduce b,show a%D=b%D from hab]

lemma combine (h : G.Local D) (hplus : e+f ≡ 1 [MOD D]) (hmul : D ∣ e*f) (x y : A) :
    ∃ z : A, G.width x ∣ f * G.width z ∧ G.width y ∣ e * G.width z := by
  let P (t : A) :=
    ∃ (z : A) (w : A → A), t=w z ∧
      (∀ i, ∀ a, ∀ v, G.act i (e*a) (w v) = w (G.act i (e*a) v)) ∧
      (∀ a, G.act false (f*a) z=z → G.act false (f*a) x=x)
  have start : P x := ⟨x,id,rfl,fun _ _ _ => rfl,fun _ => id⟩
  have step (t : A) (i : Bool) (ht : P t) : P (G.act i 1 t) := by
    obtain ⟨z,w,rfl,comm,ret⟩ := ht
    refine ⟨G.act i e z,fun v => G.act i f (w v), ?_, ?_, ?_⟩
    · have hw := comm i 1 z
      rw [mul_one] at hw
      rw [← G.by_level h i (w z) _ _ hplus, add_comm,G.add,hw]
    · intro j a v
      rw [h.cross j i _ _ _ (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left hmul a), comm]
    · intro a ha
      apply ret
      apply G.inj i e
      rw [← h.cross i false e (f*a) _ (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hmul a)] at ha
      exact ha
  obtain ⟨z,w,hy,comm,ret⟩ := G.connect x y P start step
  have fixed (a : ℕ) : G.act false (a * G.width z) z = z :=
    (G.period z _).mpr (dvd_mul_left _ _)
  refine ⟨z,(G.period x _).mp (ret _ (fixed f)),(G.period y _).mp ?_⟩
  rw [hy,comm, fixed]

lemma maximal (h : G.Local D) (x : A) (mx : ∀ z, G.width z ≤ G.width x) (y : A) :
    G.width y ∣ G.width x := by
  have divs (t : A) : G.width t ∣ D := (G.period t D).mp (h.kill false t)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hy
  by_contra hbad
  let l := D.factorization p
  let r := D / p^l
  have hD : p^l*r = D := Nat.mul_div_cancel' (Nat.ordProj_dvd D p)
  have hc : Nat.Coprime (p^l) r := (Nat.coprime_ordCompl hp h.pos.ne').pow_left _
  obtain ⟨e,he1,he0⟩ := Nat.chineseRemainder hc 1 0
  obtain ⟨f,hf0,hf1⟩ := Nat.chineseRemainder hc 0 1
  have hplus : e+f ≡ 1 [MOD D] := by
    rw [← hD, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨by simpa using he1.add hf0, by simpa using he0.add hf1⟩
  have hmul : D ∣ e*f := by
    rw [← hD,mul_comm e]
    exact Nat.mul_dvd_mul (Nat.modEq_zero_iff_dvd.mp hf0) (Nat.modEq_zero_iff_dvd.mp he0)
  obtain ⟨z,hx,hy'⟩ := G.combine h hplus hmul x y
  have hz : p^k ∣ G.width z := by
    have hk : k ≠ 0 := by intro hk; simp [hk] at hbad
    have hpd : p ∣ D := dvd_trans (by simpa using pow_dvd_pow p (show 1 ≤ k by omega))
      (dvd_trans hy (divs y))
    have hl : p ∣ p^l := by
      rw [← hD] at hpd
      exact (hp.dvd_mul.mp hpd).resolve_right (hp.coprime_iff_not_dvd.mp
        (Nat.coprime_ordCompl hp h.pos.ne'))
    have hpne : ¬p ∣ e := by
      intro he
      have hq := (he1.of_dvd hl).symm.trans (Nat.modEq_zero_iff_dvd.mpr he)
      exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hq)
    exact ((hp.coprime_iff_not_dvd.mpr hpne).pow_left k).dvd_of_dvd_mul_left (hy.trans hy')
  have hxe : G.width x ∣ e * G.width z := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q j hq hd
    by_cases hqp : q=p
    · subst q
      have hj : j ≤ k := by
        by_contra hk
        exact hbad ((pow_dvd_pow p (show k≤j by omega)).trans hd)
      exact dvd_mul_of_dvd_right ((pow_dvd_pow p hj).trans hz) _
    · have hcop := (((Nat.coprime_primes hq hp).mpr hqp).pow_left j).pow_right l
      have hqD := hd.trans (divs x)
      rw [← hD] at hqD
      exact dvd_mul_of_dvd_left ((hcop.dvd_of_dvd_mul_left hqD).trans
        (Nat.modEq_zero_iff_dvd.mp he0)) _
  have hxz : G.width x ∣ G.width z := by
    have ha := hplus.mul_right (G.width z)
    rw [add_mul,one_mul] at ha
    exact Nat.modEq_zero_iff_dvd.mp ((ha.of_dvd (divs x)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_add hxe hx)))
  have heq := le_antisymm (mx z) (Nat.le_of_dvd (G.positive z) hxz)
  exact hbad (heq ▸ hz)

theorem full_cycle (h : G.Local D) (x : A) :
    ∃ y : A, ∀ z : A, G.width z ∣ G.width y := by
  classical
  let s := (range (D+1)).filter fun w => ∃ t, G.width t=w
  have mem (t : A) : G.width t ∈ s := by
    have hd := (G.period t D).mp (h.kill false t)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd h.pos hd)),t,rfl⟩
  have hs : s.Nonempty := ⟨_,mem x⟩
  obtain ⟨y,hy⟩ := (mem_filter.mp (s.max'_mem hs)).2
  exact ⟨y,G.maximal h y (fun z => by rw [hy]; exact le_max' s _ (mem z))⟩

#print axioms full_cycle
end Twists
end Chen
