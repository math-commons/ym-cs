import LoopStepBundleProject
/-!
# Matched pair cancellation through the ordered reference factors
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
open scoped Kronecker

def prop (v : ℂ) : Mat := alt + v • sym

lemma prop_one : prop 1 = 1 := by simp [prop,sym]

lemma prop_mul (v w : ℂ) : prop v * prop w = prop (v*w) := by
  simp only [prop,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,alt_mul,sym_mul,
    sym_alt,alt_sym,smul_zero,add_zero,zero_add,smul_smul]
  rw [mul_comm w v]

lemma prop_trace (v : ℂ) : (prop v).trace = 1+3*v := by
  rw [prop,trace_add,trace_smul,sym_trace,alt_trace,smul_eq_mul,mul_comm]

lemma prop_comm {A : Mat} (a : exchange * A = A * exchange) (v : ℂ) :
    prop v * A = A * prop v := by
  simp only [prop,sym,alt,add_mul,mul_add,mul_sub,sub_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul,a]

lemma prop_column (D : Block) (v : ℂ) :
    prop v * (D ⊗ₖ D) = (D ⊗ₖ D) * prop v := prop_comm (twist D D) v

lemma prop_total (a : Fin 3) (v : ℂ) :
    prop v * total a = total a * prop v := prop_comm (total_exchange a) v

lemma cancel (v : ℂ) :
    ∑ a, total a * prop v * total a = (2:ℂ) • (prop v * gen) := by
  simp only [← prop_total, Matrix.mul_assoc,← Finset.mul_sum,casimir,Matrix.mul_smul]

end Bundle
end Step

#print axioms Step.Bundle.prop_one
#print axioms Step.Bundle.prop_mul
#print axioms Step.Bundle.prop_trace
#print axioms Step.Bundle.prop_comm
#print axioms Step.Bundle.prop_column
#print axioms Step.Bundle.prop_total
#print axioms Step.Bundle.cancel

end YMCS.Torus.WilsonLoop.Time
