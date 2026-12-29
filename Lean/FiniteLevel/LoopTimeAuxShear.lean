import LoopTimeChargeOneTest
/-!
# One extra spin coordinate and two triangular endpoint insertions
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

def pad (A : Mat I) : Mat (I ⊕ Unit) := fromBlocks A 0 0 1
def upShear (v : Matrix I Unit ℂ) : Mat (I ⊕ Unit) := fromBlocks 1 v 0 1
def downShear (u : Matrix Unit I ℂ) : Mat (I ⊕ Unit) := fromBlocks 1 0 u 1

lemma up_cancel (v : Matrix I Unit ℂ) : upShear v * upShear (-v) = 1 := by
  rw [upShear,upShear,fromBlocks_multiply]
  simp

lemma down_cancel (u : Matrix Unit I ℂ) : downShear u * downShear (-u) = 1 := by
  rw [downShear,downShear,fromBlocks_multiply]
  simp

omit [DecidableEq I] in
lemma pad_mul (A B : Mat I) : pad A * pad B = pad (A * B) := by
  simp [pad,fromBlocks_multiply]

def extendedP (P : Mat I) (v : Matrix I Unit ℂ) (u : Matrix Unit I ℂ) :=
  pad P * upShear v * downShear u

def extendedQ (Q : Mat I) (w : Matrix I Unit ℂ) := pad Q * upShear w

def extendedT (T : Mat I) (v w : Matrix I Unit ℂ) (u : Matrix Unit I ℂ) :=
  downShear (-u) * upShear (-v) * pad T * upShear w

lemma send {P Q T : Mat I} (a : P * T = Q)
    (v w : Matrix I Unit ℂ) (u : Matrix Unit I ℂ) :
    extendedP P v u * extendedT T v w u = extendedQ Q w := by
  rw [extendedP,extendedT,extendedQ,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (downShear u),down_cancel,Matrix.mul_one,
    Matrix.mul_assoc _ (upShear v),up_cancel,Matrix.mul_one,pad_mul,a]

lemma prefactor (P : Mat I) (v : Matrix I Unit ℂ) (u : Matrix Unit I ℂ) :
    (extendedP P v u).det = P.det := by
  simp [extendedP,pad,upShear,downShear]

end Aux
end Charge

#print axioms Charge.Aux.up_cancel
#print axioms Charge.Aux.down_cancel
#print axioms Charge.Aux.pad_mul
#print axioms Charge.Aux.send
#print axioms Charge.Aux.prefactor

end YMCS.Torus.WilsonLoop.Time
