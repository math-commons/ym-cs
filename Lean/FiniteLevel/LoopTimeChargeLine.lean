import LoopTimeChargeEndpoint
/-!
# The class probe is a polynomial in the original Wilson contour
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable (x : Base N)

lemma partial_line (U : Field N) (s : Fin (n+1)) :
    (Torus.links U).along (Plane.join x 0) (forward 2 s.val) = follow 1 (line e U) s x := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    rw [Fin.val_succ,one_more,follow_succ,Pi.mul_apply]
    exact congrArg₂ (· * ·) ih (congrArg (fun z => U (z,2)) (endpoint e x U s.castSucc))

lemma winding_hol (U : Field N) :
    (wind (Plane.join x 0) 2).hol U = winding e x U := by
  change (Torus.links U).along (Plane.join x 0) (forward 2 (N 2).val) = _
  rw [congrArg (forward 2) e,one_more]
  have y := partial_line e x U (Fin.last n)
  have w := endpoint e x U (Fin.last n)
  rw [Fin.val_last] at y w
  rw [y,w,winding,loop,closing,stream,inv_one,mul_one]
  rfl

lemma observable_wind (m : ℕ) (U : Field N) :
    observable e x m U = (wilsonPoly m).eval ((wind (Plane.join x 0) 2).value U) := by
  rw [observable,Contour.value,winding_hol e,poly_eval]

end Charge

#print axioms Charge.partial_line
#print axioms Charge.winding_hol
#print axioms Charge.observable_wind

end YMCS.Torus.WilsonLoop.Time
