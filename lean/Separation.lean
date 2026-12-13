import Irreducible

noncomputable section
namespace Chen
open scoped MatrixGroups
variable {F : Type*} [Field F]

lemma reachable_generators {A B : SL(2,F)} (hg : Generates (pr A) (pr B))
    {q : Point F} (h : Reach (triple A B) q) :
    ∃ C D : SL(2,F), Generates (pr C) (pr D) ∧ q = triple C D := by
  induction h with
  | here => exact ⟨A,B,hg,rfl⟩
  | next i _ ih =>
    obtain ⟨C,D,hg',rfl⟩ := ih
    cases i with
    | false => exact ⟨C,C*D,by rw [map_mul];exact hg'.right,(triple_T C D).symm⟩
    | true => exact ⟨C*D,D,by rw [map_mul];exact hg'.left,(triple_U C D).symm⟩

lemma trace_data {A B : SL(2,F)} (hg : Generates (pr A) (pr B))
    {x y z : F} (h : Reach (triple A B) (pt x y z)) :
    ∃ C D : SL(2,F), Generates (pr C) (pr D) ∧
    x^2=(tr C)^2 ∧ y^2=(tr D)^2 ∧ z^2=(tr (C*D))^2 ∧
    chi x y z=chi (tr C) (tr D) (tr (C*D)) := by
  obtain ⟨C,D,hg',hs⟩ := reachable_generators hg h
  obtain ⟨e,f,he,hf,rfl,rfl,rfl⟩ := pt_eq.mp hs
  refine ⟨C,D,hg',?_,?_,?_,?_⟩
  · rw [mul_pow,he,one_mul]
  · rw [mul_pow,hf,one_mul]
  · rw [mul_pow,mul_pow,he,hf,one_mul,one_mul]
  · unfold chi
    have hp : e*tr C*(f*tr D)*(e*f*tr (C*D)) = tr C*tr D*tr (C*D) := by
      calc
        _ = (e^2*f^2)*(tr C*tr D*tr (C*D)) := by ring
        _ = _ := by rw [he,hf,one_mul,one_mul]
    rw [hp,mul_pow,mul_pow,mul_pow,mul_pow,he,hf,one_mul,one_mul,one_mul,one_mul]

lemma regular_generated {A B : SL(2,F)} (hq : 4 ≤ Nat.card F)
    (hg : Generates (pr A) (pr B)) : Regular (triple A B) := by
  constructor
  · intro x y z h
    obtain ⟨C,D,hg',_,_,_,hc⟩ := trace_data hg h
    rw [hc]
    exact irreducible C D hq hg'
  · intro x y z h
    obtain ⟨C,D,hg',_,hy,hz,_⟩ := trace_data hg h
    by_cases h0 : y=0
    · right
      intro h1
      have hd : tr D=0 := by simpa [h0,sq] using hy.symm
      have hcd : tr (C*D)=0 := by simpa [h1,sq] using hz.symm
      exact not_dihedral hg' (perfect hq) (nonabelian hq) (square_pr hd)
        (by rw [← map_mul];exact square_pr hcd)
    · exact .inl h0
  · intro x y z h h0 h1 h2
    obtain ⟨C,D,hg',hx,hy,hz,_⟩ := trace_data hg h
    have hd : tr D=0 := by simpa [h0,sq] using hy.symm
    exact not_tetrahedral hg' (perfect hq) (nonabelian hq) (cube_pr (hx.symm.trans h1))
      (square_pr hd) (by rw [← map_mul];exact cube_pr (hz.symm.trans h2))

variable {G : Type*} [Group G]

/-- Positive Nielsen words on ordered generating pairs. False denotes
    (a,b) ↦ (a,ab), true denotes (a,b) ↦ (ab,b). -/
def nielsen (a b : G) : List Bool → G × G
  | [] => (a,b)
  | false::w => nielsen a (a*b) w
  | true::w => nielsen (a*b) b w

def InnerEq (s t : G × G) : Prop := ∃ g : G, s.1=g*t.1*g⁻¹ ∧ s.2=g*t.2*g⁻¹

lemma read_word (A B : SL(2,F)) (w : List Bool) :
    ∃ C D : SL(2,F), nielsen (pr A) (pr B) w=(pr C,pr D) ∧
      follow (triple A B) w = triple C D := by
  induction w generalizing A B with
  | nil => exact ⟨A,B,rfl,rfl⟩
  | cons i w ih =>
    cases i with
    | false => rw [nielsen,follow,← map_mul,← triple_T]; exact ih _ _
    | true => rw [nielsen,follow,← map_mul,← triple_U]; exact ih _ _

lemma conjugate_readings {A B : SL(2,F)} {v w : List Bool}
    (h : InnerEq (nielsen (pr A) (pr B) v) (nielsen (pr A) (pr B) w)) :
    follow (triple A B) v = follow (triple A B) w := by
  obtain ⟨C,D,hv,ht⟩ := read_word A B v
  obtain ⟨E,L,hw,hu⟩ := read_word A B w
  rw [hv,hw] at h
  obtain ⟨g,he,hf⟩ := h
  obtain ⟨H,rfl⟩ := (show Function.Surjective (pr (F:=F)) from QuotientGroup.mk'_surjective _) g
  rw [ht,hu,← triple_conj E L H]
  exact pt_same (by rw [map_mul,map_mul,map_inv]; exact he.symm)
    (by rw [map_mul,map_mul,map_inv]; exact hf.symm)

/-- For every finite field of order at least four, *every* generating pair
    in SL₂ modulo its center, and *every* positive modulus D, two positive
    words have equal homology matrices modulo D but their outputs are not
    simultaneously conjugate. No exceptional triples are assumed away. -/
theorem psl_separation (hq : 4 ≤ Nat.card F) (a b : PSL F)
    (hg : Subgroup.closure ({a,b}:Set (PSL F)) = ⊤) (D : ℕ) (hD : 0 < D) :
    ∃ v w : List Bool, homology D v = homology D w ∧
      ¬InnerEq (nielsen a b v) (nielsen a b w) := by
  have hs : Function.Surjective (pr (F:=F)) := QuotientGroup.mk'_surjective _
  obtain ⟨A,rfl⟩ := hs a
  obtain ⟨B,rfl⟩ := hs b
  obtain ⟨v,w,hm,hh⟩ := word_separation _ (regular_generated hq (Generates.from_top hg)) D hD
  exact ⟨v,w,hm,fun he => hh (conjugate_readings he)⟩

#print axioms regular_generated
#print axioms psl_separation
end Chen
