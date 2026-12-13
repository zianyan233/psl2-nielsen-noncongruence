import Spine

noncomputable section
namespace Chen
open Polynomial Finset
variable {F : Type*} [Field F]

def mark (e : F) (v : F × F) := (e*v.1,e*v.2)

def Returns (x y z : F) (n : ℕ) : Prop :=
  ∃ e f : F, e^2=1 ∧ f^2=1 ∧ e*x=x ∧
    (spin x)^[n] (y,z) = (f*y, e*f*z)

lemma spin_inj (x : F) : Function.Injective (spin x) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [spin, Prod.mk.injEq] at h
  obtain ⟨rfl,ha⟩ := h
  have : a = c := by linear_combination -ha
  rw [this]

lemma spin_mark (x e : F) (v : F × F) (i : ℕ) :
    (spin x)^[i] (mark e v) = mark e ((spin x)^[i] v) := by
  rcases v with ⟨y,z⟩
  simp only [mark,spin_formula]
  ext <;> dsimp <;> ring

lemma mark_mark (e f : F) (v : F × F) :
    mark e (mark f v) = mark (e*f) v := by simp [mark,mul_assoc]

lemma mark_sq {e : F} (he : e^2=1) (v : F × F) : mark e (mark e v) = v := by
  rw [mark_mark,← sq,he]; simp [mark]

lemma return_mark {x y z e : F} (he : e^2=1) (i : ℕ)
    (h : (spin x)^[i] (y,z) = mark e (y,z)) : Returns x y z i :=
  ⟨1,e,one_pow _,he,one_mul x, by simpa [mark] using h⟩

lemma tied {x y z e f : F} (he : e^2=1) (hf : f^2=1) {m i j : ℕ}
    (hw : ∀ n, Returns x y z n → m ∣ n) (hij : i ≤ j) (hj : j < m)
    (h : mark e ((spin x)^[i] (y,z)) = mark f ((spin x)^[j] (y,z))) : i=j := by
  have hk : (spin x)^[j-i] (y,z) = mark (f*e) (y,z) := by
    apply (spin_inj x).iterate i
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij, spin_mark, ← mark_mark, h, mark_sq hf]
  have hd := hw _ (return_mark (by rw [mul_pow,hf,he,one_mul]) _ hk)
  by_contra hne
  have := Nat.le_of_dvd (show 0<j-i by omega) hd
  omega

lemma marked_unique {x y z e f : F} (he : e^2=1) (hf : f^2=1) {m : ℕ}
    {i j : Fin m} (hv : y ≠ 0 ∨ z ≠ 0) (hw : ∀ n, Returns x y z n → m ∣ n)
    (h : mark e ((spin x)^[i.val] (y,z)) = mark f ((spin x)^[j.val] (y,z))) :
    i=j ∧ e=f := by
  have hidx : i=j := by
    apply Fin.ext
    rcases le_total i.val j.val with a | a
    · exact tied he hf hw a j.isLt h
    · exact (tied hf he hw a i.isLt h.symm).symm
  subst j
  rw [← spin_mark, ← spin_mark] at h
  have hm := (spin_inj x).iterate i.val h
  simp only [mark,Prod.mk.injEq] at hm
  exact ⟨rfl, hv.elim (fun hy => mul_right_cancel₀ hy hm.1) (fun hz => mul_right_cancel₀ hz hm.2)⟩

lemma partner {x a b c : F} (h : chi x a b = chi x a c) : b=c ∨ b+c=x*a := by
  unfold chi at h
  have : (b-c)*(b+c-x*a)=0 := by linear_combination h
  simpa only [mul_eq_zero,sub_eq_zero] using this

lemma conic_bound {I : Type*} [Fintype I] [DecidableEq F] (x k : F) (f : I → F × F)
    (inj : Function.Injective f) (hf : ∀ i, chi x (f i).1 (f i).2 = k) :
    Fintype.card I ≤ (univ.image (fun i => (f i).1)).card * 2 := by
  classical
  let s := univ.image (fun i => (f i).1)
  have ex (a : ↥s) : ∃ i, (f i).1 = a.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    exact ⟨i,hi⟩
  let ref (a : ↥s) := (f (Classical.choose (ex a))).2
  have good (a : ↥s) : chi x a.val (ref a) = k := by
    have hh := hf (Classical.choose (ex a))
    rw [Classical.choose_spec (ex a)] at hh
    exact hh
  let pt (i : I) : ↥s := ⟨(f i).1, mem_image_of_mem _ (mem_univ _)⟩
  let embed (i : I) : ↥s × Bool := (pt i, decide ((f i).2 = ref (pt i)))
  have hi : Function.Injective embed := by
    intro i j h
    have h₁ : pt i = pt j := congrArg Prod.fst h
    have h₂ : decide ((f i).2 = ref (pt i)) = decide ((f j).2 = ref (pt j)) :=
      congrArg Prod.snd h
    have hx : (f i).1 = (f j).1 := congrArg Subtype.val h₁
    apply inj
    refine Prod.ext hx ?_
    have aa := partner ((hf i).trans (good (pt i)).symm)
    have bb := partner ((hf j).trans (good (pt j)).symm)
    rw [h₁] at h₂ aa
    rcases aa with ha | ha
    · have hb : (f j).2 = ref (pt j) := by simpa [ha] using h₂.symm
      exact ha.trans hb.symm
    · rcases bb with hb | hb
      · have hc : (f i).2 = ref (pt j) := by simpa [hb] using h₂
        exact hc.trans hb.symm
      · rw [hx] at ha
        exact add_right_cancel (ha.trans hb.symm)
  simpa [s,Fintype.card_prod] using Fintype.card_le_of_injective embed hi

lemma conic_bound_roots {I : Type*} [Fintype I] (x k : F) (f : I → F × F)
    (inj : Function.Injective f) (hf : ∀ i, chi x (f i).1 (f i).2 = k)
    (p : F[X]) (hp : p ≠ 0) (hpr : ∀ i, p.eval (f i).1 = 0) :
    Fintype.card I ≤ p.natDegree * 2 ∧
    (p.natDegree * 2 ≤ Fintype.card I → ∀ w : F, p.eval w = 0 → ∃ i, (f i).1 = w) := by
  classical
  let s := univ.image (fun i => (f i).1)
  have sub : s ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hpr i))
  have hc : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  have hh : Fintype.card I ≤ s.card * 2 := conic_bound x k f inj hf
  have hsub := card_le_card sub
  refine ⟨by omega, ?_⟩
  intro hbound w hw
  have heq := eq_of_subset_of_card_le sub (by omega)
  have hw' : w ∈ s := by
    rw [heq]
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hw)
  simpa [s] using hw'

def eps (F : Type*) [Field F] (b : Bool) : F := if b then 1 else -1

lemma eps_sq (b : Bool) : (eps F b)^2=1 := by cases b <;> simp [eps]

lemma eps_inj (h2 : (2 : F) ≠ 0) : Function.Injective (eps F) := by
  intro a b he
  cases a <;> cases b <;> try rfl
  · simp only [eps, Bool.false_eq_true, ↓reduceIte] at he
    exfalso; apply h2; linear_combination -he
  · simp only [eps, Bool.false_eq_true, ↓reduceIte] at he
    exfalso; apply h2; linear_combination he

lemma return_zero {x y z : F} {n : ℕ} (hK : chi x y z ≠ 4) (hv : y ≠ 0 ∨ z ≠ 0)
    (hx : x≠0 ∨ (2 : F)=0) (h : Returns x y z n) : u x n=0 := by
  obtain ⟨e,f,he,hf,hex,heq⟩ := h
  have h1 : e=1 := by
    rcases hx with hne | h2
    · exact mul_right_cancel₀ hne (by rw [hex,one_mul])
    · rcases sq_eq_one_iff.mp he with h' | h'
      · exact h'
      · linear_combination h' - h2
  subst e
  rw [one_mul] at heq
  exact u_of_spin hK hv hf heq

lemma zero_return {x y z : F} {n : ℕ} (h : u x n = 0) : Returns x y z n := by
  obtain ⟨e,he,hs⟩ := spin_scalar x y z n h
  exact return_mark he n hs

#print axioms conic_bound_roots
#print axioms marked_unique
end Chen
