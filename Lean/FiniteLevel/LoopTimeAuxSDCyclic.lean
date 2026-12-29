import LoopTimeAuxSDTrace
/-!
# Directional hopping under proper cyclic frame changes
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

open Torus.Rigid WilsonFree

lemma rotated_axial (z : Site (N ∘ cycle)) (i : Axis) (U : Field N) :
    axialAt z i (Rigid.axisMap cycle U) = axialAt (Rigid.turn cycle N z) (cycle i) U := by
  obtain ⟨S,R,u,q⟩ := cyclicSpin
  have m : WilsonFree.spin (N ∘ cycle) S * WilsonFree.spin (N ∘ cycle) R = 1 := by
    rw [WilsonFree.spin_mul,u,WilsonFree.spin_one]
  have b := adj_commute _ _ _ _ m (spin_map q U)
  change WilsonFree.spin (N ∘ cycle) S * (dirac (axisMap cycle U)).adjugate =
    ((dirac U).submatrix (sites cycle N) (sites cycle N)).adjugate *
      WilsonFree.spin (N ∘ cycle) S at b
  rw [adjugate_submatrix_equiv_self] at b
  have a := move_step q i U
  let H := (stepOp (cycle i) U * (dirac U).adjugate).submatrix (sites cycle N) (sites cycle N)
  have e : WilsonFree.spin (N ∘ cycle) S *
      (stepOp i (axisMap cycle U) * (dirac (axisMap cycle U)).adjugate) =
      H * WilsonFree.spin (N ∘ cycle) S := by
    rw [← Matrix.mul_assoc,a,Matrix.mul_assoc,b,← Matrix.mul_assoc,submatrix_mul_equiv]
  exact spin_trace u e z

end Aux
end Charge

#print axioms Charge.Aux.rotated_axial

end YMCS.Torus.WilsonLoop.Time
