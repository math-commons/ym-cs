import LoopTimeAuxEmit
/-!
# Norm bound for both reverse-path endpoints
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
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

namespace Aux

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

lemma absorb_bound (p : Bool) (x : Base N) : ‖absorbGate p x‖ ≤ Real.sqrt 2 := by
  rw [absorbGate_sum]
  apply joint_bound
  intro i
  change ‖star (create p x i)‖ ≤ 1
  rw [norm_star]
  exact create_bound p x i

lemma emit_bound (p : Bool) (x : Base N) : ‖emitGate p x‖ ≤ Real.sqrt 2 := by
  rw [← norm_star]
  exact absorb_bound p x

end Aux
end Charge

#print axioms Charge.Aux.absorb_bound
#print axioms Charge.Aux.emit_bound

end YMCS.Torus.WilsonLoop.Time
