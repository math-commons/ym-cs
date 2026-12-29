import LoopStepBundleProfile
import LoopStepBundleNorm
/-!
# Exact two-color sewing at a shared side of oppositely traversed rectangles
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

namespace Bundle
open scoped Kronecker Matrix.Norms.L2Operator

lemma diagonal_alt (U : Block) : alt * (U ⊗ₖ U) = U.det • alt := by
  ext ⟨i,j⟩ ⟨p,q⟩
  rw [alt,Matrix.smul_mul,sub_mul,Matrix.one_mul]
  simp only [Matrix.smul_apply,Matrix.sub_apply,left,Matrix.kronecker_apply]
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [exchange,det_fin_two] <;> ring

lemma alt_diagonal (U : Block) : (U ⊗ₖ U) * alt = U.det • alt := by
  rw [← diagonal_alt]
  rw [alt,Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,Matrix.mul_one,Matrix.one_mul,twist]

lemma twirl : (1:Mat) + ∑ a, (t a ⊗ₖ t a) = (4:ℂ) • alt := by
  change (1:Mat) + g = _
  rw [g_eq,alt,smul_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem sew (X Y : Block) :
    trace (alt * (X ⊗ₖ Y.adjugate)) / 4 = trace (X*Y) / 2 / 4 := by
  rw [alt,Matrix.smul_mul,sub_mul,Matrix.one_mul,trace_smul,trace_sub,
    trace_kronecker,joint_trace]
  simp [trace,Fin.sum_univ_two,mul_apply,adjugate_fin_two]
  ring

end Bundle

end Step

#print axioms Step.Bundle.diagonal_alt
#print axioms Step.Bundle.alt_diagonal
#print axioms Step.Bundle.twirl
#print axioms Step.Bundle.sew

end YMCS.Torus.WilsonLoop.Time
