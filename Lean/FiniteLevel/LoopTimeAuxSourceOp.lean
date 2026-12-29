import LoopTimeAuxMinorLinear
/-!
# The linear source operator and its change of basis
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

def srcOp (v : Matrix I Unit ℂ) := exterior (upShear v) - 1

omit [Fintype I] in
lemma lift_linear (k : ℕ) (v w : Matrix I Unit ℂ) (a b : ℂ) :
    Fock.lift k (upShear (a • v + b • w)) - Fock.lift k (1:Mat (I ⊕ Unit)) =
    a • (Fock.lift k (upShear v) - Fock.lift k (1:Mat (I ⊕ Unit))) +
    b • (Fock.lift k (upShear w) - Fock.lift k (1:Mat (I ⊕ Unit))) := by
  ext s t
  exact col_minor (Sector.pick s) (Sector.pick t) (Sector.pick_inj t) v w a b

lemma src_linear (v w : Matrix I Unit ℂ) (a b : ℂ) :
    srcOp (a • v + b • w) = a • srcOp v + b • srcOp w := by
  simp only [srcOp,← ext_unit (I:=I ⊕ Unit),exterior,← blockDiagonal'_sub,
    ← blockDiagonal'_smul,← blockDiagonal'_add]
  congr 1
  funext k
  exact lift_linear k.val v w a b

lemma src_negative (v : Matrix I Unit ℂ) : srcOp (-v) = -(srcOp v) := by
  simpa using src_linear v v (-1) 0

lemma src_move (A : Mat I) (v : Matrix I Unit ℂ) :
    exterior (pad A) * srcOp v = srcOp (A*v) * exterior (pad A) := by
  rw [srcOp,srcOp,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
    ← ext_mul,← ext_mul,slide]

end Aux
end Charge

#print axioms Charge.Aux.lift_linear
#print axioms Charge.Aux.src_linear
#print axioms Charge.Aux.src_negative
#print axioms Charge.Aux.src_move

end YMCS.Torus.WilsonLoop.Time
