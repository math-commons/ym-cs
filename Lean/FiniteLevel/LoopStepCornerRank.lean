import LoopStepCornerGates
/-!
# The two ends of a projected open chain leave only a scalar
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

lemma alt_entry (i j : Index) :
    alt i j = ((if i = j then 1 else 0) - (if i.swap=j then 1 else 0))/2 := by
  rw [alt,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,exchange,smul_eq_mul]
  ring

set_option maxHeartbeats 400000 in
theorem scalar_ends (U : Mat) :
    alt * U * alt = trace (alt * U) • alt := by
  ext ⟨i,j⟩ ⟨p,q⟩
  simp only [Matrix.smul_apply,trace,diag_apply,mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,alt_entry,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> norm_num [Color] <;> ring

lemma crossed_smul (U V : Mat) (x : ℂ) : crossed U (x • V) = x * crossed U V := by
  simp only [crossed,Matrix.smul_apply,smul_eq_mul,← mul_div_assoc,mul_sum]
  refine congrArg (fun z : ℂ => z/2) (sum_congr rfl (fun i _ =>
    sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_)))))
  ring

theorem scalar_factor (x : ℂ) (U : Mat) :
    crossed (prop x) (alt * U * alt) = (1+3*x)/4 * crossed 1 (alt * U * alt) := by
  have e := side_open 1
  rw [prop_one,show ((1+3*1)/4:ℂ) = 1 by norm_num] at e
  rw [scalar_ends,crossed_smul,crossed_smul,side_open,e]
  ring

end Bundle

end Step

#print axioms Step.Bundle.alt_entry
#print axioms Step.Bundle.scalar_ends
#print axioms Step.Bundle.crossed_smul
#print axioms Step.Bundle.scalar_factor

end YMCS.Torus.WilsonLoop.Time
