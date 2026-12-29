import LoopTimeAuxShearLift
/-!
# Partial isometries in the shear decomposition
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

omit [Fintype I] in
lemma erase_adj (x y : I) : (erasePair x y)ᴴ = erasePair x y := by
  simp [erasePair,conjTranspose_single]

lemma erase_sq {x y : I} (h : x ≠ y) : erasePair x y * erasePair x y = erasePair x y := by
  simp [erasePair,Matrix.sub_mul,Matrix.mul_sub,Matrix.single_mul_single_of_ne _ _ _ _ h,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm]

lemma erase_drop {x y : I} (h : x ≠ y) (c : ℂ) : erasePair x y * Matrix.single x y c = 0 := by
  simp [erasePair,Matrix.sub_mul,Matrix.single_mul_single_of_ne _ _ _ _ h.symm]

lemma shear_gram {x y : I} (h : x ≠ y) {c : ℂ} (b : star c*c=1) :
    (erasePair x y + Matrix.single x y c)ᴴ * (erasePair x y + Matrix.single x y c) =
      1 - Matrix.single x x 1 := by
  have e := congrArg Matrix.conjTranspose (erase_drop h c)
  rw [conjTranspose_mul,erase_adj,conjTranspose_zero] at e
  rw [conjTranspose_add,erase_adj,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    e,erase_drop h c,erase_sq h,conjTranspose_single,Matrix.single_mul_single_same,b,
    zero_add,add_zero,erasePair,sub_add_cancel]

end Aux
end Charge

#print axioms Charge.Aux.erase_adj
#print axioms Charge.Aux.erase_sq
#print axioms Charge.Aux.erase_drop
#print axioms Charge.Aux.shear_gram

end YMCS.Torus.WilsonLoop.Time
