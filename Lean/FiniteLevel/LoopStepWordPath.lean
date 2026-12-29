import LoopStepTwirlMean
import LoopAlgebra
/-!
# The commutator of two lattice contours at the same vertex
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

namespace Step
open Reference Vacuum.Forest

namespace Word

variable (C D : Contour N) (j : C.point = D.point)

def commutator (C D : Contour N) (h : C.point = D.point) : Contour N :=
  ((C.chain D h).chain C.reverse rfl).chain D.reverse h

lemma evaluate (U : Field N) :
    (commutator C D j).value U = value (C.hol U) (D.hol U) := by
  simp only [commutator,Contour.value,Contour.hol_chain,Contour.hol_reverse]
  rfl

end Word
end Step

#print axioms Step.Word.evaluate

end YMCS.Torus.WilsonLoop.Time
