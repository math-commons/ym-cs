import ColumnTangent
/-!
# Centered local gauges preserve the triangular determinant and the output norm
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

def trial (g : Site N → Frames N) : Kernel N :=
  of fun i j => (Torus.diagonal (g j.1)⁻¹ * basis N) i j

lemma centered_apply {g : Site N → Frames N} (h : ∀ x, g x x = 1)
    {i j : State N} (a : i.1 = j.1) :
    trial g i j = basis N i j := by
  rcases i with ⟨x,c,s⟩
  rcases j with ⟨y,d,t⟩
  change x = y at a
  subst y
  have b := diagonal_left (g x)⁻¹ (basis N) x x s t
  rw [Pi.inv_apply,h,inv_one] at b
  change _ = (1:Block) * _ at b
  rw [Matrix.one_mul] at b
  exact congrFun (congrFun b c) d

lemma lower_apply (g : Site N → Frames N) {i j : State N} (a : slot j.1 < slot i.1) :
    trial g i j = 0 := by
  rw [trial,of_apply,mul_apply]
  refine sum_eq_zero fun b _ => ?_
  by_cases e : i.1 = b.1
  · have t := key_lt (i:=j) (j:=b) (by rwa [← e])
    rw [fixed t.le,one_apply_ne (show b ≠ j by rintro rfl; exact lt_irrefl _ t),mul_zero]
  · rw [Torus.diagonal,of_apply,if_neg e,zero_mul]

theorem trial_det {g : Site N → Frames N} (h : ∀ x, g x x = 1) :
    (trial g).det = 1 := by
  apply unit_det
  intro i j e
  rcases lt_trichotomy (slot i.1) (slot j.1) with a | a | a
  · exact absurd (key_lt a) e.not_gt
  · exact (centered_apply h (slot_inj a)).trans (fixed e)
  · rw [lower_apply g a,one_apply_ne (show i ≠ j by rintro rfl; exact lt_irrefl _ a)]

lemma diagonal_star (g : Frames N) :
    (Torus.diagonal g)ᴴ = Torus.diagonal g⁻¹ := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  by_cases a : x = y
  · subst y
    by_cases b : s = t
    · subst t
      simp only [conjTranspose_apply,Torus.diagonal,of_apply,↓reduceIte,Pi.inv_apply]
      rfl
    · simp [conjTranspose_apply,Torus.diagonal,b,Ne.symm b]
  · simp [conjTranspose_apply,Torus.diagonal,a,Ne.symm a]

lemma same_weight (A : Kernel N) (g : Frames N) (j : State N) :
    weight (Torus.diagonal g * A) j = weight A j := by
  apply Complex.ofReal_injective
  rw [← gram_entry,← gram_entry,conjTranspose_mul,diagonal_star,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Torus.diagonal g⁻¹)]
  have e := diagonal_inverse g⁻¹
  rw [inv_inv] at e
  rw [e,Matrix.one_mul]

end LocalDet

#print axioms LocalDet.centered_apply
#print axioms LocalDet.lower_apply
#print axioms LocalDet.trial_det
#print axioms LocalDet.diagonal_star
#print axioms LocalDet.same_weight

end FiveBox
end YMCS.Marked.FiniteLevel
