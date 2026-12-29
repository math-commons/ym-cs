import TrackLine
/-!
# Move every left endpoint one date forward across the circular trace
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable [DecidableEq I] {n : ℕ}

lemma advance (D A : Fin (n+1) → Mat I) :
    trace (Bridge.product (fun i => D i * A i)) =
    trace (Bridge.product (fun i => A i * D ((finRotate _).symm i))) := by
  have a (i : Fin n) : (finRotate (n+1)).symm i.succ = i.castSucc :=
    (Equiv.symm_apply_eq _).mpr (finRotate_of_lt i.isLt).symm
  have b : (finRotate (n+1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  have h := Charge.close (1:Mat I) A D
  simp only [Matrix.mul_one,Matrix.one_mul] at h
  rw [h,trace_mul_comm,reverse_eq,rprod_cons]
  simp only [a,b]

#print axioms advance

end Track
end YMCS.Torus.WilsonLoop.Time
