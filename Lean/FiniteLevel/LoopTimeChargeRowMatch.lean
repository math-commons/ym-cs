import LoopTimeChargeRowMean
/-!
# Rotate the whole row to spectators at arbitrary dates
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

variable (β : ℝ) (k : ℕ) (B : Spatial N) (s t : Stamp N)

def along (C : Spatial N) (d : List (Stamp N)) (U : Field N) :=
  (d.map fun s => (insertion C s).fn U).prod

def marked (β : ℝ) (k : ℕ) (B : Spatial N) (s : Stamp N) (P : Polynomial ℂ) (d : List (Stamp N)) :=
  expectation β k (fun U => reading B s P U * along B d U)

lemma rotate_row {n : ℕ} (e : ((N ∘ cycle) 2).val = n+1)
    (d : List (Stamp N)) (U : Field N) :
    rowValue e (d.map (onAxis N)) (Rigid.axisMap cycle U) = along (Spatial.winding N 1) d U := by
  simp only [rowValue,List.map_map,along]
  apply congrArg List.prod
  apply List.map_congr_left
  intro y _
  simp only [Function.comp_apply,observable_wind,first_poly,Polynomial.eval_X,matched]

lemma marked_mean {n : ℕ} (e : ((N ∘ cycle) 2).val = n+1)
    (m : ℕ) (d : List (Stamp N)) :
    marked β k (Spatial.winding N 1) s (wilsonPoly m) d =
      expectation β k (fun U => observable e (onAxis N s) m U *
        rowValue e (d.map (onAxis N)) U) := by
  have h : Continuous (fun U => observable e (onAxis N s) m U *
      rowValue e (d.map (onAxis N)) U) := (obs_cont _ _ _).mul (rowValue_cont _ _)
  rw [cyclic_mean (N:=N) β k h,marked]
  apply congrArg
  funext U
  rw [rotate_row,observable_wind,matched]
  rfl

end Charge

#print axioms Charge.rotate_row
#print axioms Charge.marked_mean

end YMCS.Torus.WilsonLoop.Time
