import LoopTimeAuxDelay
/-!
# Schur elimination yields exactly one rank-one perturbation for two endpoint sources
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

theorem eliminate (R : Mat I) (V W : Matrix I (Clock n) ℂ) (U : Matrix (Clock n) I ℂ) :
    det (fromBlocks (R+V*U) (V-W*seam n) U (delay n)) =
      2 * det (R+(V-W)*halfSign n*U) := by
  letI : Invertible (delay n) := ⟨inverseClock n,delay_inv n,inv_delay n⟩
  rw [det_fromBlocks₂₂,delay_det]
  have e : seam n * inverseClock n = inverseClock n - 1 := by
    have p := inv_delay n
    rw [delay,Matrix.sub_mul,Matrix.one_mul] at p
    rw [eq_sub_iff_add_eq,add_comm _ (1:Mat (Clock n))]
    exact (sub_eq_iff_eq_add.mp p).symm
  change 2*det (R+V*U-(V-W*seam n)*inverseClock n*U) = _
  congr 2
  rw [Matrix.sub_mul,Matrix.mul_assoc W,e,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,Matrix.sub_mul,halfSign,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul]
  abel

end Aux
end Charge

#print axioms Charge.Aux.eliminate

end YMCS.Torus.WilsonLoop.Time
