import LoopTimeAuxRows
/-!
# The row identities at arbitrary lattice endpoints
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

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

lemma actual_entry (U : Field N) (i j : Color) :
    actualCofactor e x y p q s t U i j =
    (GaugeTime.change (fun r => colour (line e U r)) * GaugeTime.groupSpin (reordered e U))
      (coordinate y q t j) (coordinate x p s i) := by
  rw [← physical_matrix]
  rfl

lemma actual_upper (U : Field N) (i j : Color) :
    actualCofactor e x y p true s t U i j =
      ∑ k, (line e U t y).val j k * rawCofactor e x y p true s t U i k := by
  rw [actual_entry]
  simp_rw [← raw_entry]
  exact upper_row _ _ _ _ _ _

lemma actual_lower (U : Field N) (i j : Color) :
    actualCofactor e x y p false s (finRotate _ t) U i j =
      edgeSign t * rawCofactor e x y p false s t U i j := by
  rw [actual_entry,← raw_entry]
  exact lower_row _ _ _ _ _ _

end Aux
end Charge

#print axioms Charge.Aux.actual_entry
#print axioms Charge.Aux.actual_upper
#print axioms Charge.Aux.actual_lower

end YMCS.Torus.WilsonLoop.Time
