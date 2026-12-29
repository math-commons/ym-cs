import LoopTimeAuxSlide
/-!
# The source step factors around the unmodified temporal rotation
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

variable {n : ℕ} (x y : X I) (s t r : T n)
def firstLeg := exterior (upShear (pulseAt s (lead x) r))
def secondLeg := exterior (upShear (pulseAt s (rightAt x) r))
def lastLeg := exterior (downShear (-(pulseAt t (bra y) r)))

lemma one_up : exterior (upShear (0 : Matrix (X I) Unit ℂ)) = 1 := by
  have z : upShear (0 : Matrix (X I) Unit ℂ) = 1 := by simp [upShear]
  rw [z,ext_unit]

lemma one_down : exterior (downShear (0 : Matrix Unit (X I) ℂ)) = 1 := by
  have z : downShear (0 : Matrix Unit (X I) ℂ) = 1 := by simp [downShear]
  rw [z,ext_unit]

lemma source_step (B C : Mat I) (W : T n → Mat I) :
    insertedStep B C (W r) (pulseAt s (leftAt x (W s)) r)
      (pulseAt s (rightAt x) r) (pulseAt t (bra y) r) =
    lastLeg y t r * spinLink (W r) * firstLeg x s r * sheet B C * secondLeg x s r := by
  rw [insertedStep,lastLeg,firstLeg,secondLeg]
  by_cases h : r = s
  · subst r
    simp only [pulseAt,if_true]
    rw [Matrix.mul_assoc _ _ (spinLink _),slide_left,← Matrix.mul_assoc]
  simp [pulseAt,h,one_up]

end Aux
end Charge

#print axioms Charge.Aux.one_up
#print axioms Charge.Aux.one_down
#print axioms Charge.Aux.source_step

end YMCS.Torus.WilsonLoop.Time
