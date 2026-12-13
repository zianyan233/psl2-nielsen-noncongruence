import Lifts

noncomputable section
namespace Chen
open Matrix
open scoped MatrixGroups
variable {F : Type*} [Field F]

lemma tr_middle (V C W : SL(2,F)) :
    tr (V*C⁻¹*W) = tr (V*W)*tr C - tr (V*C*W) := by
  rw [tr_swap (V*C⁻¹) W, tr_swap V W, tr_swap (V*C) W,← mul_assoc,← mul_assoc,tr_skein]

lemma tr_sq_middle (V C W : SL(2,F)) :
    tr (V*C*C*W) = tr (V*C*W)*tr C - tr (V*W) := by
  have h := tr_middle (V*C) C W
  rw [mul_inv_cancel_right] at h
  linear_combination h

lemma tr_sq (V : SL(2,F)) : tr (V*V) = tr V ^ 2 - 2 := by
  simpa only [one_mul,tr_one,sq] using tr_two 1 V

/-- The functional W ↦ tr((AB−BA)W), tested on the generated subgroup. -/
def lin (A B W : SL(2,F)) := tr (A*B*W) - tr (B*A*W)
def box (A B W : SL(2,F)) :=
  lin A B W=0 ∧ lin A B (W*A)=0 ∧ lin A B (W*B)=0 ∧ lin A B (W*A*B)=0

variable (A B W C J : SL(2,F))

lemma lin_middle : lin A B (W*C⁻¹*J) = lin A B (W*J)*tr C - lin A B (W*C*J) := by
  unfold lin
  simp only [← mul_assoc]
  rw [tr_middle, tr_middle]
  ring

lemma lin_inv : lin A B (W*C⁻¹) = lin A B W*tr C - lin A B (W*C) := by
  simpa using lin_middle A B W C 1

lemma lin_sq_middle : lin A B (W*C*C*J) = lin A B (W*C*J)*tr C - lin A B (W*J) := by
  have h := lin_middle A B (W*C) C J
  rw [mul_inv_cancel_right] at h
  linear_combination h

lemma lin_sq : lin A B (W*C*C) = lin A B (W*C)*tr C - lin A B W := by
  simpa using lin_sq_middle A B W C 1

lemma box_one (hK : chi (tr A) (tr B) (tr (A*B))=4) : box A B 1 := by
  unfold box lin
  simp only [one_mul,mul_one]
  refine ⟨sub_eq_zero.mpr (tr_swap A B),?_,?_,?_⟩
  · rw [mul_assoc A B A,tr_swap A (B*A),sub_self]
  · rw [mul_assoc B A B,tr_swap B (A*B),sub_self]
  · rw [tr_sq,← mul_assoc (B*A),tr_sq_middle B A B,
      mul_assoc B A B,tr_swap B (A*B),tr_two,tr_sq]
    unfold chi at hK
    linear_combination hK

lemma box_A (h : box A B W) : box A B (W*A) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  exact ⟨h1, by rw [lin_sq,h1,h0,zero_mul,sub_zero],h3,
    by rw [lin_sq_middle,h3,h2,zero_mul,sub_zero]⟩

lemma box_B (h : box A B W) : box A B (W*B) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  have hA : lin A B (W*A⁻¹) = 0 := by rw [lin_inv,h0,h1,zero_mul,sub_zero]
  have hAB : lin A B (W*A⁻¹*B) = 0 := by rw [lin_middle,h2,h3,zero_mul,sub_zero]
  have hBA : lin A B (W*B*A) = 0 := by
    have he := lin_inv A B W (B*A)
    rw [mul_inv_rev,←mul_assoc,←mul_assoc,lin_inv,hA,hAB,h0] at he
    simpa using he.symm
  have hBAB : lin A B (W*B*A*B) = 0 := by
    have he := lin_inv A B (W*B) (A*B)
    rw [mul_inv_rev,←mul_assoc (W*B),mul_inv_cancel_right,←mul_assoc (W*B),hA,h2] at he
    simpa using he.symm
  exact ⟨h2,hBA,by rw [lin_sq,h2,h0,zero_mul,sub_zero],hBAB⟩

lemma box_inverse (h : box A B W) (hc : box A B (W*C)) : box A B (W*C⁻¹) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  obtain ⟨k0,k1,k2,k3⟩ := hc
  have h4 := lin_middle A B W C (A*B)
  rw [← mul_assoc,← mul_assoc,← mul_assoc] at h4
  exact ⟨by rw [lin_inv,h0,k0,zero_mul,sub_zero],
    by rw [lin_middle,h1,k1,zero_mul,sub_zero],
    by rw [lin_middle,h2,k2,zero_mul,sub_zero],
    by rw [h4,h3,k3,zero_mul,sub_zero]⟩

lemma box_word (hK : chi (tr A) (tr B) (tr (A*B))=4)
    (h : W ∈ Subgroup.closure ({A,B}:Set SL(2,F))) : box A B W := by
  induction h using Subgroup.closure_induction_right with
  | one => exact box_one A B hK
  | mul_right x _ y hy ih =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact box_A _ _ _ ih
    · exact box_B _ _ _ ih
  | mul_inv_cancel x _ y hy ih =>
    apply box_inverse _ _ _ _ ih
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact box_A _ _ _ ih
    · exact box_B _ _ _ ih

lemma vanishing (hgen : Generates (pr A) (pr B))
    (hK : chi (tr A) (tr B) (tr (A*B))=4) : lin A B W = 0 := by
  let H := Subgroup.closure ({A,B}:Set SL(2,F))
  have htop : H.map pr = ⊤ :=
    hgen _ (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp : A ∈ ({A,B}:Set SL(2,F)))))
      (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp : B ∈ ({A,B}:Set SL(2,F)))))
  have hmem : pr W ∈ H.map pr := by rw [htop]; exact Subgroup.mem_top _
  obtain ⟨V,hv,he⟩ := hmem
  obtain ⟨e,_,heq⟩ := ratio he
  have hz := (box_word A B V hK hv).1
  unfold lin tr at hz ⊢
  rw [SpecialLinearGroup.coe_mul (A*B) W,SpecialLinearGroup.coe_mul (B*A) W,heq,
       Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,←smul_sub]
  change e • (tr (A*B*V) - tr (B*A*V))=0
  exact (congrArg (fun t : F => e • t) hz).trans (smul_zero e)

lemma trace_separates {U V : SL(2,F)} (h : ∀ W, tr (U*W) - tr (V*W) = 0) : U=V := by
  let Q (a b c d : F) (hd : a*d-b*c=1) : SL(2,F) :=
    ⟨!![a,b;c,d],by simpa [Matrix.det_fin_two] using hd⟩
  have h1 := h (Q 1 0 0 1 (by ring))
  have h2 := h (Q 1 1 0 1 (by ring))
  have h3 := h (Q 1 0 1 1 (by ring))
  have h4 := h (Q 2 1 1 1 (by ring))
  simp only [tr, SpecialLinearGroup.coe_mul] at h1 h2 h3 h4
  simp [Q,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at h1 h2 h3 h4
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · linear_combination h4-h2-h3+h1
  · linear_combination h3-h1
  · linear_combination h2-h1
  · linear_combination h2+h3-h4

theorem irreducible (hq : 4 ≤ Nat.card F) (hgen : Generates (pr A) (pr B)) :
    chi (tr A) (tr B) (tr (A*B)) ≠ 4 := by
  intro hk
  have hc : A*B=B*A := trace_separates (fun g => vanishing A B g hgen hk)
  exact commute_impossible hgen (nonabelian hq) (by rw [← map_mul,← map_mul,hc])

#print axioms irreducible
end Chen
