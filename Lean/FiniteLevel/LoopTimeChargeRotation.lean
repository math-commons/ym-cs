import LoopTimeChargeTrig
/-!
# A pair of elementary special-unitary colour rotations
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

def unitRotation (q : ℂ) (t : ℝ) : Matrix Color Color ℂ :=
  !![Real.cos t, (Real.sin t:ℂ)*q; -(Real.sin t:ℂ)*conj q, Real.cos t]

lemma unitRotation_mem {q : ℂ} (h : q * conj q = 1) (t : ℝ) : unitRotation q t ∈ SU := by
  have y : QuaternionForm (unitRotation q t) := by
    constructor <;> simp [unitRotation,-Complex.ofReal_cos,-Complex.ofReal_sin]
  have z : (unitRotation q t).det = 1 := by
    simp [unitRotation,det_fin_two]
    have u := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq t)
    push_cast at u
    linear_combination u + (Complex.sin t)^2 * h
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,z⟩
  rw [star_eq_conjTranspose,quaternion_adjugate y,Matrix.mul_adjugate,z,one_smul]

def turnBy {q : ℂ} (h : q * conj q = 1) (t : ℝ) : SU := ⟨_,unitRotation_mem h t⟩

end Charge

#print axioms Charge.unitRotation_mem

end YMCS.Torus.WilsonLoop.Time
