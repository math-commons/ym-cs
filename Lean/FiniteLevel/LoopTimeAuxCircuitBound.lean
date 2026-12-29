import LoopTimeAuxCircuitLayer
/-!
# Signed partition bound for arbitrarily many auxiliary circuits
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable (e : (N 2).val = n+1)

lemma circuit_bound (d : EvenBox N) (β : ℝ) (k : ℤ) (L : List (Base N)) :
    ‖∫ U, density β k U * circuits e L U ∂prior N‖ ≤ 3^L.length * ‖Z N β k‖ := by
  have q := (Layer.probes d β k (L.map (circuitLayer e))).read
  simp_rw [← circuit_eval e L,← mul_assoc,mul_comm (density _ _ _) ((3:ℂ)^_),mul_assoc]
  rw [integral_const_mul,norm_mul,norm_pow]
  rw [show ‖(3:ℂ)‖ = 3 by norm_num]
  exact mul_le_mul_of_nonneg_left q (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _)

theorem unmarked (d : EvenBox N) (β : ℝ) (k : ℕ) (L : List (Base N)) :
    ‖∫ U, (Torus.gauge β U:ℂ) * ((dirac U).det ^ k * circuits e L U) ∂prior N‖ ≤
      3^L.length * ‖Z N β k‖ := by
  simpa [density,determinant,show ¬(k:ℤ)<0 by omega,mul_assoc] using circuit_bound e d β k L

end Aux
end Charge

#print axioms Charge.Aux.circuit_bound
#print axioms Charge.Aux.unmarked

end YMCS.Torus.WilsonLoop.Time
