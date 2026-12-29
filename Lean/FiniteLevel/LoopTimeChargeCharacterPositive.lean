import LoopTimeChargeSpinMean
/-!
# Every normalized spin character is a finite positive-type kernel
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

open Wall (root root_adj root_mul)

theorem character_positive (m : ℕ) : PositiveType (character m) := by
  let V (g : SU) := root (spinMean m) * liftSpin m g
  have v : Continuous V := continuous_const.matrix_mul (spin_lift_cont m)
  refine ⟨Spin m × Spin m,inferInstance,fun i g => V g i.1 i.2,
    fun _ => v.matrix_elem _ _,?_⟩
  intro a b
  have y : trace (V b * (V a)ᴴ) = character m (b*a⁻¹) := by
    rw [← spin_trace,spin_mul,spin_inv]
    unfold V
    rw [conjTranspose_mul,root_adj,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,root_mul (spin_mean_positive m),Matrix.mul_assoc]
  rw [← y,trace,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_apply,Complex.star_def,mul_comm]

end Charge

#print axioms Charge.character_positive

end YMCS.Torus.WilsonLoop.Time
