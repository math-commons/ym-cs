import LoopStepOperatorForm
/-!
# Constructing the regularized output from weighted sesquilinear data
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Insertion
open scoped ComplexInnerProductSpace

variable {U H : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Form
variable [CompleteSpace H] (F : Form U H)

def image (x : U) : H := (InnerProductSpace.toDual ℂ H).symm (F.extend x)

lemma pairing (x y : U) : ⟪F.image x,F.scale y⟫ = F.value x y := by
  rw [image,InnerProductSpace.toDual_symm_apply,F.extend_point]

lemma unique {x : U} {z : H} (e : ∀ y : U, ⟪z,F.scale y⟫ = F.value x y) :
    z = F.image x := by
  apply F.dense_range.eq_of_inner_left ℂ
  rintro _ ⟨y,rfl⟩
  rw [pairing,e]

lemma flipped (x y : U) : ⟪F.scale x,F.image y⟫ = F.value x y := by
  rw [← inner_conj_symm,F.pairing,← F.hermitian]

def arise : U →ₗ[ℂ] H where
  toFun := F.image
  map_add' x y := by
    apply Eq.symm
    apply F.unique
    intro z
    rw [inner_add_left,F.pairing,F.pairing,F.hermitian (x+y),map_add,map_add,
        ← F.hermitian,← F.hermitian]
  map_smul' a x := by
    apply Eq.symm
    apply F.unique
    intro z
    simp only [RingHom.id_apply,inner_smul_left,F.pairing,F.hermitian (a • x),
      map_smul,smul_eq_mul,map_mul]
    rw [← F.hermitian]

end Form
end Insertion
end Step

#print axioms Step.Insertion.Form.pairing
#print axioms Step.Insertion.Form.unique
#print axioms Step.Insertion.Form.flipped
#print axioms Step.Insertion.Form.arise

end YMCS.Torus.WilsonLoop.Time
