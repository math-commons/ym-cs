import LoopTimeAuxSDCyclic
/-!
# Exact mean relation between rotated boxes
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

open Torus.Rigid WilsonFree

def plain (β : ℝ) (k : ℕ) (F : Field N → ℂ) :=
  (∫ U, (Torus.gauge β U:ℂ) * (F U * (dirac U).det ^ k) ∂prior N) /
    Z N β ((k+1:ℕ):ℤ)

variable (e : (N 2).val = n+1) (β : ℝ) (k : ℕ)

lemma line_plain (F : Field N → ℂ) :
    Track.lineMean e β k (fun _ _ => 1) F = plain β k F := by
  simp only [Track.lineMean,Watch.spatial,prod_const_one,one_mul,plain]

lemma plain_rotate {F : Field (N ∘ cycle) → ℂ} (h : Continuous F) :
    plain β k F = plain β k (fun U => F (axisMap cycle U)) := by
  have a : Continuous (fun U => (Torus.gauge β U:ℂ) * (F U * (dirac U).det ^ k)) := (Complex.continuous_ofReal.comp (gauge_continuous β)).mul
    (h.mul (dirac_continuous.matrix_det.pow k))
  rw [plain,plain,cyclic_Z,← (axis_law (N:=N) cycle).map_eq,integral_map
    (axis_law cycle).measurable.aemeasurable a.aestronglyMeasurable]
  simp only [cyclic_gauge,cyclic_det]

lemma axial_rotate (z : Site (N ∘ cycle)) (i : Axis) :
    plain β k (axialAt z i) = plain β k (axialAt (Rigid.turn cycle N z) (cycle i)) := by
  rw [plain_rotate β k (N:=N) (axial_cont z i)]
  simp only [rotated_axial]

end Aux
end Charge

#print axioms Charge.Aux.line_plain
#print axioms Charge.Aux.plain_rotate
#print axioms Charge.Aux.axial_rotate

end YMCS.Torus.WilsonLoop.Time
