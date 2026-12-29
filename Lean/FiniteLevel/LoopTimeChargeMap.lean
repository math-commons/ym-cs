import LoopTimeChargeAxes
/-!
# Reindexing a fundamental winding contour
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

lemma map_forward {M : Shape} (U : Field N) (V : Field M) (L : Site N → Site M)
    (i j : Axis) (s : ∀ y, L (Torus.step y i) = Torus.step (L y) j)
    (w : ∀ y, U (y,i) = V (L y,j)) (x : Site N) (l : ℕ) :
    (Torus.links U).along x (forward i l) = (Torus.links V).along (L x) (forward j l) := by
  induction l generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [forward,forward,List.replicate_succ,List.replicate_succ,Links.along,Links.along]
    change U (x,i) * (Torus.links U).along (Torus.step x i) (forward i n) =
      V (L x,j) * (Torus.links V).along (Torus.step (L x) j) (forward j n)
    rw [w,ih,s]

lemma mapped_line (p : Rigid.Order) (x : Site (N ∘ p)) (U : Field N) (i : Axis) :
    (wind x i).value (axisMap p U) = (wind (Rigid.turn p N x) (p i)).value U := by
  have y := map_forward (axisMap p U) U (Rigid.turn p N) i (p i) (fun z => advance p z i)
    (fun z => mapped p U z i) x ((N ∘ p) i).val
  exact congrArg (fun g : SU => g.val.trace/2) y

lemma slide_line (v x : Site N) (U : Field N) (i : Axis) :
    (wind x i).value (slide v U) = (wind (x+v) i).value U := by
  have y := map_forward (slide v U) U (addr v) i i (fun z => addr_step v z i)
    (fun _ => rfl) x (N i).val
  exact congrArg (fun g : SU => g.val.trace/2) y

end Charge

#print axioms Charge.map_forward
#print axioms Charge.mapped_line
#print axioms Charge.slide_line

end YMCS.Torus.WilsonLoop.Time
