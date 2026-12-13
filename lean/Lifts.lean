import Tiny

noncomputable section
namespace Chen
open Matrix
open scoped MatrixGroups
variable {F : Type*} [Field F]

abbrev Mat (F : Type*) := Matrix (Fin 2) (Fin 2) F
abbrev PSL (F : Type*) [Field F] := SL(2,F) ⧸ Subgroup.center SL(2,F)
def pr : SL(2,F) →* PSL F := QuotientGroup.mk' _
def tr (A : SL(2,F)) : F := Matrix.trace (A : Mat F)
def triple (A B : SL(2,F)) := pt (tr A) (tr B) (tr (A*B))

lemma plentiful (hq : 4 ≤ Nat.card F) : ∃ a : F, a≠0 ∧ a^2≠1 := by
  classical
  have hf : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let := Fintype.ofFinite F
  by_contra hn
  have h : (Finset.univ : Finset F) ⊆ {0,1,-1} := by
    intro x _
    by_cases h0 : x=0
    · simp [h0]
    have he := sq_eq_one_iff.mp (not_ne_iff.mp fun h1 => hn ⟨x,h0,h1⟩)
    simp [he]
  have hc := Finset.card_le_card h
  have ht := Finset.card_insert_le (0:F) ({1,-1}:Finset F)
  have hu := Finset.card_insert_le (1:F) ({-1}:Finset F)
  rw [Finset.card_singleton] at hu
  rw [Finset.card_univ,← Nat.card_eq_fintype_card] at hc
  omega

lemma perfect (hq : 4 ≤ Nat.card F) : commutator (PSL F) = ⊤ := by
  obtain ⟨a,ha,ha'⟩ := plentiful hq
  have hs : Function.Surjective (pr (F:=F)) := QuotientGroup.mk'_surjective _
  have h := map_commutator_eq _ (pr (F:=F))
  rw [SL2.commutator_eq_top ha ha',Subgroup.map_top_of_surjective _ hs,
    MonoidHom.range_eq_top_of_surjective _ hs] at h
  exact h.symm

lemma nonabelian (hq : 4 ≤ Nat.card F) : commutator (PSL F) ≠ ⊥ := by
  intro ht
  rw [perfect hq] at ht
  let a : SL(2,F) := SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 from zero_ne_one) 1
  have ha : pr a ∈ (⊤ : Subgroup (PSL F)) := Subgroup.mem_top _
  rw [ht,Subgroup.mem_bot] at ha
  have he := (QuotientGroup.eq_one_iff a).mp ha
  exact one_ne_zero ((SpecialLinearGroup.transvection_mem_center_iff _ _).mp he)

lemma ratio {A B : SL(2,F)} (h : pr A = pr B) :
    ∃ e : F, e^2=1 ∧ (B : Mat F) = e • (A : Mat F) := by
  have hc : A⁻¹ * B ∈ Subgroup.center SL(2,F) := QuotientGroup.eq.mp h
  obtain ⟨e,he,heq⟩ := SpecialLinearGroup.mem_center_iff.mp hc
  refine ⟨e,by simpa using he,?_⟩
  have hsc : (↑(A⁻¹ * B) : Mat F) = e • (1 : Mat F) := by
    rw [← heq,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]
  calc
    _ = (↑(A * (A⁻¹ * B)) : Mat F) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [SpecialLinearGroup.coe_mul,hsc,Matrix.mul_smul,mul_one]

lemma scalar_quot {A : SL(2,F)} {e : F} (he : e^2=1) (ha : (A : Mat F) = e • (1 : Mat F)) :
    pr A=1 := by
  apply (QuotientGroup.eq_one_iff A).mpr
  apply SpecialLinearGroup.mem_center_iff.mpr
  exact ⟨e,by simpa using he,by rw [ha, Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]⟩

lemma tr_swap (A B : SL(2,F)) : tr (A*B) = tr (B*A) := Matrix.trace_mul_comm _ _
@[simp] lemma tr_one : tr (1 : SL(2,F)) = 2 := by
  simp [tr,SpecialLinearGroup.coe_one]

lemma adj (A : SL(2,F)) :
    (↑A⁻¹ : Mat F) = tr A • (1 : Mat F) - (A : Mat F) := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tr,Matrix.trace_fin_two]

lemma tr_skein (A B : SL(2,F)) :
    tr (A*B⁻¹) = tr A * tr B - tr (A*B) := by
  unfold tr
  rw [SpecialLinearGroup.coe_mul,adj,mul_sub,Matrix.mul_smul,mul_one,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,mul_comm]
  rfl

lemma tr_two (A B : SL(2,F)) :
    tr (A*B*B) = tr (A*B)*tr B-tr A := by
  have h := tr_skein (A*B) B
  rw [mul_inv_cancel_right] at h
  linear_combination h

lemma square_mat (A : SL(2,F)) :
    (↑(A^2) : Mat F) = tr A • (A : Mat F) - 1 := by
  have h := congrArg (fun x : SL(2,F) => (x : Mat F)) (mul_inv_cancel A)
  change (↑(A*A⁻¹) : Mat F) = ↑(1 : SL(2,F)) at h
  rw [SpecialLinearGroup.coe_mul,adj,mul_sub,Matrix.mul_smul,mul_one,
    SpecialLinearGroup.coe_one] at h
  rw [sq,SpecialLinearGroup.coe_mul, ← h, sub_sub_cancel]

lemma square_pr {A : SL(2,F)} (ht : tr A=0) : pr A ^ 2=1 := by
  rw [← map_pow]
  apply scalar_quot (e:=-1) (by simp)
  rw [square_mat,ht]; simp

lemma cube_pr {A : SL(2,F)} (ht : tr A ^ 2=1) : pr A ^ 3=1 := by
  rw [← map_pow]
  apply scalar_quot (e:=-tr A) (by rw [neg_sq,ht])
  rw [pow_succ,SpecialLinearGroup.coe_mul,square_mat,sub_mul,Matrix.smul_mul,one_mul]
  have he : (A : Mat F) * (A : Mat F) = tr A • (A : Mat F) - 1 := by
    simpa only [sq,SpecialLinearGroup.coe_mul] using square_mat A
  rw [he,smul_sub,smul_smul,← sq,ht,one_smul,neg_smul]
  simp

lemma pt_same {A B C D : SL(2,F)} (ha : pr A=pr C) (hb : pr B=pr D) :
    triple C D = triple A B := by
  obtain ⟨e,he,hC⟩ := ratio ha
  obtain ⟨f,hf,hD⟩ := ratio hb
  apply pt_eq.mpr
  refine ⟨e,f,he,hf,?_,?_,?_⟩
  · simp [tr,hC]
  · simp [tr,hD]
  · unfold tr
    rw [SpecialLinearGroup.coe_mul,hC,hD,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.trace_smul,smul_eq_mul,SpecialLinearGroup.coe_mul]

lemma tr_conj (A g : SL(2,F)) : tr (g*A*g⁻¹) = tr A := by
  rw [tr_swap,inv_mul_cancel_left]

lemma triple_conj (A B g : SL(2,F)) : triple (g*A*g⁻¹) (g*B*g⁻¹) = triple A B := by
  unfold triple
  rw [show g*A*g⁻¹*(g*B*g⁻¹) = g*(A*B)*g⁻¹ by group,tr_conj,tr_conj,tr_conj]

lemma triple_T (A B : SL(2,F)) : triple A (A*B) = move false (triple A B) := by
  unfold triple
  rw [mvT,← mul_assoc, tr_swap (A*A) B, ← mul_assoc, tr_two,tr_swap B A,mul_comm (tr (A*B))]

lemma triple_U (A B : SL(2,F)) : triple (A*B) B = move true (triple A B) := by
  unfold triple
  rw [mvU, tr_two, mul_comm (tr (A*B)) (tr B)]

#print axioms perfect
#print axioms triple_conj
end Chen
