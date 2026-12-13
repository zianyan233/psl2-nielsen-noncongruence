import Words
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

noncomputable section
namespace Chen
open scoped commutatorElement

variable {G : Type*} [Group G] {a b : G}

/-- No proper subgroup contains both elements. -/
def Generates (a b : G) := ∀ H : Subgroup G, a ∈ H → b ∈ H → H=⊤

lemma Generates.from_top (h : Subgroup.closure ({a,b} : Set G) = ⊤) : Generates a b := by
  intro H ha hb
  apply top_unique
  rw [← h, Subgroup.closure_le]
  rintro x (rfl | hx)
  · exact ha
  · exact (Set.mem_singleton_iff.mp hx).symm ▸ hb

lemma Generates.symm (h : Generates a b) : Generates b a :=
  fun H hb ha => h H ha hb

lemma Generates.left (h : Generates a b) : Generates (a*b) b := by
  intro H hab hb
  exact h H (by simpa using H.mul_mem hab (H.inv_mem hb)) hb

lemma Generates.right (h : Generates a b) : Generates a (a*b) := by
  intro H ha hab
  exact h H ha (by simpa using H.mul_mem (H.inv_mem ha) hab)

lemma block {s : Set G} (ha : a ∈ Subgroup.normalizer s) (hb : b ∈ s)
    (comm : ∀ u ∈ s, ∀ v ∈ s, u * v = v * u)
    (gen : Generates a b) (per : commutator G = ⊤) : commutator G = ⊥ := by
  let N := Subgroup.closure s
  have hNb : b ∈ N := Subgroup.subset_closure hb
  have hnormal : N.Normal := Subgroup.normalizer_eq_top_iff.mp
    (gen _ (Subgroup.normalizer_le_normalizer_closure s ha) (Subgroup.le_normalizer hNb))
  have htop : N ⊔ Subgroup.closure ({a} : Set G) = ⊤ :=
    gen _ (Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton a)))
      (Subgroup.mem_sup_left hNb)
  have hmono : IsMulCommutative (Subgroup.closure ({a} : Set G)) := by
    apply Subgroup.isMulCommutative_closure
    simp
  have hle := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top htop hmono
  rw [per] at hle
  have hn : N=⊤ := top_unique hle
  have hc : N ≤ Subgroup.centralizer (N : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr (Subgroup.isMulCommutative_closure comm)
  rw [hn] at hc
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hc

lemma commute_impossible (gen : Generates a b) 
    (ne : commutator G ≠ ⊥) (h : a*b=b*a) : False := by
  have hg : Subgroup.closure ({a,b}:Set G) = ⊤ :=
    gen _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hcomm : IsMulCommutative (Subgroup.closure ({a,b}:Set G)) := by
    apply Subgroup.isMulCommutative_closure
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> first | rfl | exact h | exact h.symm
  have hc := Subgroup.le_centralizer_iff_isMulCommutative.mpr hcomm
  rw [hg] at hc
  exact ne (Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hc)

lemma normalizes {s : Set G} (forw : ∀ z ∈ s, a*z*a⁻¹ ∈ s)
    (back : ∀ z ∈ s, ∃ w ∈ s, a*w*a⁻¹=z) : a ∈ Subgroup.normalizer s := by
  intro z
  refine ⟨forw z,fun hz => ?_⟩
  obtain ⟨w,hw,he⟩ := back _ hz
  have heq := mul_left_cancel (mul_right_cancel he)
  exact heq ▸ hw

lemma not_dihedral (gen : Generates a b) (per : commutator G = ⊤)
    (ne : commutator G ≠ ⊥) (hb : b^2=1) (hab : (a*b)^2=1) : False := by
  have hbinv : b⁻¹=b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb)
  have h1 : b*a*b⁻¹=a⁻¹ := by
    rw [hbinv]
    apply eq_inv_of_mul_eq_one_right
    simpa [sq,mul_assoc] using hab
  have h2 : b*a⁻¹*b⁻¹=a := by
    simpa [mul_assoc] using congrArg Inv.inv h1
  apply ne
  apply block (s:={a,a⁻¹}) _ (by simp) _ gen.symm per
  · apply normalizes
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro z (rfl | rfl)
      · exact .inr h1
      · exact .inl h2
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro z (rfl | rfl)
      · exact ⟨_,.inr rfl,h2⟩
      · exact ⟨_,.inl rfl,h1⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> simp

lemma commuting_triple {a b c : G} (ha : a^2=1) (hb : b^2=1) (hc : c^2=1)
    (ht : a*b*c=1) : a*b=b*a := by
  have ia : a⁻¹=a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
  have ib : b⁻¹=b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb)
  have ic : c⁻¹=c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc)
  have hab : a*b=c := (eq_inv_of_mul_eq_one_left ht).trans ic
  exact hab.trans (by simpa [ia,ib,ic] using congrArg Inv.inv hab.symm)

lemma not_tetrahedral (gen : Generates a b) (per : commutator G = ⊤)
    (ne : commutator G ≠ ⊥) (ha : a^3=1) (hb : b^2=1) (hab : (a*b)^3=1) : False := by
  let c := a*b*a⁻¹
  let d := a*c*a⁻¹
  have hc : c^2=1 := by
    calc
      _ = a*b^2*a⁻¹ := by unfold c;simp only [sq];group
      _ = _ := by rw [hb];group
  have hd : d^2=1 := by
    calc
      _ = a*c^2*a⁻¹ := by unfold d;simp only [sq];group
      _ = _ := by rw [hc];group
  have hdb : a*d*a⁻¹=b := by
    calc
      _ = a^3*b*(a^3)⁻¹ := by unfold d c;simp only [pow_succ,pow_zero];group
      _ = _ := by rw [ha];group
  have hprod : c*d*b=1 := by
    rw [← hdb] -- avoid non-definitional rewriting inside c and d
    calc
      _ = (a*b)^3*(a^3)⁻¹ := by unfold d c;simp only [pow_succ,pow_zero];group
      _ = _ := by rw [hab,ha];group
  have rot {u v w : G} (ht : u*v*w=1) : v*w*u=1 := by
    calc
      _ = u⁻¹*(u*v*w)*u := by group
      _ = _ := by rw [ht];group
  have cd := commuting_triple hc hd hb hprod
  have db := commuting_triple hd hb hc (rot hprod)
  have bc := commuting_triple hb hc hd (rot (rot hprod))
  apply ne
  apply block (s:={b,c,d}) _ (by simp) _ gen per
  · apply normalizes
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro z (rfl | rfl | rfl)
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl hdb
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro z (rfl | rfl | rfl)
      · exact ⟨d,.inr (.inr rfl),hdb⟩
      · exact ⟨_,.inl rfl,rfl⟩
      · exact ⟨_,.inr (.inl rfl),rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) <;>
      first | rfl | exact bc | exact bc.symm | exact cd | exact cd.symm | exact db | exact db.symm

#print axioms not_dihedral
#print axioms not_tetrahedral
end Chen
