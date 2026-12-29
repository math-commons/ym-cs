import WeaveInside
/-!
# Norm-one color tests, stable under ordered products and scalar observations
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


def small (A : Mat I) := ‖A‖ ≤ 1

lemma small.unit : small (1:Mat I) := norm_of_square (by simp)

lemma small.mul (a : small A) (b : small B) : small (A*B) :=
  (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)

lemma small.scale (a : small A) {z : ℂ} (h : ‖z‖ ≤ 1) : small (z • A) := by
  unfold small
  rw [norm_smul]
  exact mul_le_one₀ h (norm_nonneg _) a

lemma small.adj (a : small A) : small Aᴴ := by
  unfold small
  rw [l2_opNorm_conjTranspose]
  exact a

lemma small.isometry (h : Aᴴ*A = 1) : small A := norm_of_square h.le

lemma small.inside (a : small A) : Inside 1 A := Inside.free a

#print axioms small.unit
#print axioms small.mul
#print axioms small.scale
#print axioms small.adj
#print axioms small.isometry

end Interlace
end YMCS.Torus.WilsonLoop.Time
