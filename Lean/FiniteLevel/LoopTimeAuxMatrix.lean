import LoopTimeAuxLocal
/-!
# The exact enlarged determinant in the presence of two spin sources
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

variable (P Q : T n → Mat I) (v w : T n → Matrix I Unit ℂ) (u : T n → Matrix Unit I ℂ)

def cycleMatrix (P Q : T n → Mat I) :=
  blockDiagonal P - blockDiagonal Q * TimeCycle.shift I ℂ n

def enlarged :=
  cycleMatrix (fun t => extendedP (P t) (v t) (u t))
    (fun t => extendedQ (Q t) (w t))

def markedCycle := cycleMatrix P Q + (V P v - V Q w) * halfSign n * blockDiagonal u

lemma enlarged_blocks : regroup (enlarged P Q v w u) =
    fromBlocks (cycleMatrix P Q + V P v * blockDiagonal u)
      (V P v - V Q w * seam n) (blockDiagonal u) (delay n) := by
  have sub (A B : Mat ((I ⊕ Unit) × T n)) :
      regroup (A-B) = regroup A - regroup B := rfl
  rw [enlarged,cycleMatrix,sub,regroup_mul,expanded_P,expanded_Q,regroup_shift,fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.one_mul]
  have q {I J : Type} (A A' : Mat I) (B B' : Matrix I J ℂ) (C C' : Matrix J I ℂ) (D D' : Mat J) :
      fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A-A') (B-B') (C-C') (D-D') := by
    ext (_|_) (_|_) <;> rfl
  rw [q,cycleMatrix,delay,sub_zero,add_sub_right_comm]

theorem enlarged_det : (enlarged P Q v w u).det = 2 * (markedCycle P Q v w u).det := by
  have d : (regroup (enlarged P Q v w u)).det = (enlarged P Q v w u).det :=
    det_submatrix_equiv_self _ _
  rw [← d,enlarged_blocks,eliminate]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.enlarged_blocks
#print axioms Charge.Aux.enlarged_det

end YMCS.Torus.WilsonLoop.Time
