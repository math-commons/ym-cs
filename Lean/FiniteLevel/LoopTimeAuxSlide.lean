import LoopTimeAuxCost
/-!
# Remove all dependence of endpoint matrices on the temporal links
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

open WilsonSlice
lemma slide (Z : Mat I) (v : Matrix I Unit ℂ) :
    upShear (Z*v) * pad Z = pad Z * upShear v := by
  simp [upShear,pad,fromBlocks_multiply]

def lead (x : X I) : Matrix (X I) Unit ℂ :=
  match x with
  | .inl _ => 0
  | .inr i => ket (.inr i)

lemma slide_left (x : X I) (W : Mat I) :
    exterior (upShear (-(leftAt x W))) * spinLink W =
      spinLink W * exterior (upShear (lead x)) := by
  rw [spinLink,← ext_mul,← ext_mul]
  cases x with
  | inl i =>
    simp only [leftAt,lead,neg_zero]
    simpa only [Matrix.mul_zero] using congrArg exterior
      (slide (rotation W) (0 : Matrix (X I) Unit ℂ))
  | inr i => rw [leftAt,lead,neg_neg,slide]

end Aux
end Charge

#print axioms Charge.Aux.slide
#print axioms Charge.Aux.slide_left

end YMCS.Torus.WilsonLoop.Time
