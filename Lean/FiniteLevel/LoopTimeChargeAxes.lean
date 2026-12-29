import LoopTimeChargeOrient
import LoopTimeSlice
import LoopSliceOperator
/-!
# Proper rotation of the finite-volume expectation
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

lemma cyclic_gauge (β : ℝ) (U : Field N) :
    Torus.gauge β (axisMap cycle U) = Torus.gauge β U := by
  have h : slide (0:Site N) U = U := by
    funext e
    simp [slide,addr]
  simpa only [Rigid.reindex,Function.comp_apply,h] using gauge_reindex 0 cycle β U

lemma cyclic_density (β : ℝ) (k : ℤ) (U : Field N) :
    density β k (axisMap cycle U) = density β k U := by
  rw [density,density,cyclic_gauge,determinant,determinant,cyclic_det]

lemma cyclic_Z (N : Shape) (β : ℝ) (k : ℤ) : Z (N ∘ cycle) β k = Z N β k := by
  rw [Z,Z,← (axis_law (N:=N) cycle).map_eq,integral_map
    (axis_law cycle).measurable.aemeasurable (density_continuous β k).aestronglyMeasurable]
  simp only [cyclic_density]

lemma cyclic_mean (β : ℝ) (k : ℤ) {F : Field (N ∘ cycle) → ℂ} (u : Continuous F) :
    expectation β k F = expectation β k (fun U => F (axisMap cycle U)) := by
  have a : Continuous (fun U => density β k U * F U) := (density_continuous _ _).mul u
  rw [expectation,expectation,cyclic_Z,← (axis_law (N:=N) cycle).map_eq,integral_map
    (axis_law cycle).measurable.aemeasurable a.aestronglyMeasurable]
  simp only [cyclic_density]

end Charge

#print axioms Charge.cyclic_gauge
#print axioms Charge.cyclic_density
#print axioms Charge.cyclic_Z
#print axioms Charge.cyclic_mean

end YMCS.Torus.WilsonLoop.Time
