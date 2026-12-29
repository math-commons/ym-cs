import LoopTimeChargeDeform
/-!
# One-face continuity and an integrable complex majorant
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

variable {X : Type} [TopologicalSpace X]

lemma separate_shift {A : X → SU} (a : Continuous A)
    {u : ℂ → ℂ} (d : Differentiable ℂ u) :
    Separated (fun z x => shiftedHalf (u z) (A x)) :=
  (((Separated.scalar d.cexp).mul (Separated.const (a.subtype_val.matrix_elem 0 0))).add
    ((Separated.scalar d.neg.cexp).mul (Separated.const (a.subtype_val.matrix_elem 1 1)))).mul
      (Separated.const continuous_const)

lemma half_cont : Continuous half :=
  (Complex.continuous_re.comp continuous_subtype_val.matrix_trace).div_const _

lemma half_bound (A : SU) : |half A| ≤ 1 := by
  have h := Vacuum.Forest.Coupling.shift_bounds A
  unfold half
  unfold Vacuum.Forest.Coupling.shiftCost at h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma shifted_bound (z : ℂ) (A : SU) : ‖shiftedHalf z A‖ ≤ Real.cosh z.re := by
  rw [shiftedHalf,norm_mul,norm_inv,show ‖(2:ℂ)‖ = 2 by simp,Real.cosh_eq,div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  exact add_le_add (mul_le_of_le_one_right (Real.exp_pos _).le (entry_le A.property _ _))
    (mul_le_of_le_one_right (Real.exp_pos _).le (entry_le A.property _ _))

end Charge

#print axioms Charge.separate_shift
#print axioms Charge.half_cont
#print axioms Charge.half_bound
#print axioms Charge.shifted_bound

end YMCS.Torus.WilsonLoop.Time
