import LoopTimeChargeMap
/-!
# The axis-one spatial winding as a temporal insertion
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

open Torus.Rigid

def onAxis (N : Shape) (s : Stamp N) : Plane.Base (N ∘ cycle) := (s,0)

lemma turn_site (s : Stamp N) :
    Rigid.turn cycle N (Plane.join (onAxis N s) 0) = Plane.join 0 s := by
  funext j
  obtain ⟨i,rfl⟩ := cycle.surjective j
  rw [look]
  fin_cases i <;> rfl

lemma matched (s : Stamp N) (U : Field N) :
    (wind (Plane.join (onAxis N s) 0) 2).value (axisMap cycle U) =
      (insertion (Spatial.winding N 1) s).fn U := by
  have a := insertion_zero (Spatial.winding N 1) (shiftBy s U)
  rw [shifted_value,zero_add] at a
  rw [a,mapped_line,turn_site]
  change (wind (Plane.join 0 s) 1).value U =
    (wind 0 1).value (slide (Plane.join 0 s) U)
  rw [slide_line,zero_add]

end Charge

#print axioms Charge.turn_site
#print axioms Charge.matched

end YMCS.Torus.WilsonLoop.Time
