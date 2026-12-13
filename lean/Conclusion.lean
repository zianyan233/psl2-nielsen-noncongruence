import Separation

noncomputable section
namespace Chen
open scoped MatrixGroups
variable {F G : Type*} [Field F] [Group G]

lemma inverse_mod {D : ℕ} (hD : 0 < D) (w : List Bool) :
    ∃ z : List Bool, homology D w * homology D z = 1 := by
  induction w with
  | nil => exact ⟨[],by simp [homology]⟩
  | cons i w ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z ++ List.replicate (D-1) i,?_⟩
    rw [homology_append,homology_replicate,homology,mul_assoc,← mul_assoc (homology D w),
        hz,one_mul,elementary_add,show 1+(D-1)=D by omega, elementary_period]

lemma nielsen_append (a b : G) (v w : List Bool) :
    nielsen a b (v++w) = nielsen (nielsen a b v).1 (nielsen a b v).2 w := by
  induction v generalizing a b with
  | nil => rfl
  | cons i v ih => cases i <;> simp only [List.cons_append,nielsen,ih]

lemma inner_cancel {a b c d : G} {w : List Bool}
    (h : InnerEq (nielsen a b w) (nielsen c d w)) :
    InnerEq (a,b) (c,d) := by
  induction w generalizing a b c d with
  | nil => exact h
  | cons i w ih =>
    cases i with
    | false =>
      simp only [nielsen] at h
      obtain ⟨g,h1,h2⟩ := ih h
      change a=g*c*g⁻¹ at h1
      change a*b=g*(c*d)*g⁻¹ at h2
      refine ⟨g,h1,?_⟩
      change b=g*d*g⁻¹
      apply mul_left_cancel (a:=a)
      rw [h2,h1]; group
    | true =>
      simp only [nielsen] at h
      obtain ⟨g,h1,h2⟩ := ih h
      change a*b=g*(c*d)*g⁻¹ at h1
      change b=g*d*g⁻¹ at h2
      refine ⟨g,?_,h2⟩
      change a=g*c*g⁻¹
      apply mul_right_cancel (b:=b)
      rw [h1,h2]; group

lemma inner_join {s t r : G × G} (h : InnerEq s r) (k : InnerEq t r) :
    InnerEq s t := by
  obtain ⟨g,h1,h2⟩ := h
  obtain ⟨j,k1,k2⟩ := k
  refine ⟨g*j⁻¹,?_,?_⟩
  · rw [h1,k1]; group
  · rw [h2,k2]; group

/-- Every ordered generating pair of PSL₂ over any finite field with at least
    four elements is moved even up to simultaneous conjugacy by a positive
    Nielsen word with trivial abelianization action modulo any prescribed D>0. -/
theorem psl_noncongruence (hq : 4 ≤ Nat.card F) (a b : PSL F)
    (hg : Subgroup.closure ({a,b}:Set (PSL F)) = ⊤) (D : ℕ) (hD : 0 < D) :
    ∃ w : List Bool, homology D w = 1 ∧ ¬InnerEq (nielsen a b w) (a,b) := by
  obtain ⟨v,w,hm,hn⟩ := psl_separation hq a b hg D hD
  obtain ⟨z,hz⟩ := inverse_mod hD w
  by_contra h
  have hk (u : List Bool) (hu : homology D u = homology D w) :
      InnerEq (nielsen (nielsen a b u).1 (nielsen a b u).2 z) (a,b) := by
    rw [← nielsen_append]
    by_contra he
    exact h ⟨u++z,by rw [homology_append,hu,hz],he⟩
  exact hn (inner_cancel (inner_join (hk v hm) (hk w rfl)))

#print axioms psl_noncongruence
end Chen
