import LoopTimeChargeRowScreen
/-!
# Rotate arbitrary normalized spin rows to spatial windings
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

abbrev SpinDates (N : Shape) := List (Stamp N × ℕ)

def rotateDates (w : SpinDates N) : SpinRow (N ∘ cycle) :=
  w.map fun z => (onAxis N z.1,z.2)

def spatialRow (w : SpinDates N) (U : Field N) :=
  (w.map fun z => reading (Spatial.winding N 1) z.1 (wilsonPoly z.2) U).prod

lemma rotate_dates {n : ℕ} (e : ((N ∘ cycle) 2).val = n+1)
    (w : SpinDates N) (U : Field N) :
    spinValue e (rotateDates w) (Rigid.axisMap cycle U) = spatialRow w U := by
  simp only [spinValue,rotateDates,List.map_map,spatialRow]
  apply congrArg List.prod
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,observable_wind,matched,reading]

lemma reading_real (s : Stamp N) (m : ℕ) (U : Field N) :
    conj (reading (Spatial.winding N 1) s (wilsonPoly m) U) =
      reading (Spatial.winding N 1) s (wilsonPoly m) U := by
  have h := char_real m (winding (spatial_count N) (onAxis N s)
    (Rigid.axisMap cycle U))
  change conj (observable _ _ _ _) = observable _ _ _ _ at h
  rw [observable_wind,matched] at h
  exact h

end Charge

#print axioms Charge.rotate_dates
#print axioms Charge.reading_real

end YMCS.Torus.WilsonLoop.Time
