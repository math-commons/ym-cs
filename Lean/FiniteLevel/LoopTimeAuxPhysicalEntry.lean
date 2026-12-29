import LoopTimeAuxReadChoice
/-!
# The full change of variables for both endpoint colors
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

def rawCofactor (U : Field N) (i j : Color) :=
  (GaugeTime.raw (fun r => Plane.B (Plane.links e U r)) (fun r => Plane.C (Plane.links e U r))
    (fun r => colour (line e U r))).adjugate (component q y j,t) (component p x i,s)

lemma physical_entry (U : Field N) (i j : Color) :
    readOp (fun r => spinLink (colour (line e U r)))
      (fun r => planeWeight (Plane.links e U r)) p s t (create p x i) (create q y j)ᴴ =
    (spinSign p * (2*sign s t)) * rawCofactor e x y p q s t U i j := by
  let B (r : T n) := Plane.B (Plane.links e U r)
  let C (r : T n) := Plane.C (Plane.links e U r)
  let W (r : T n) := colour (line e U r)
  have u (r : T n) := LatticeTrace.temporal (fun z => (line e U r z).val)
    (fun z => colour_data (line e U r z))
  exact read_choice B C W (component p x i) (component q y j) s t even_row
    (fun r => (u r).1) (fun r => (u r).2.2) (fun r => planePSD _) _ p (spin_component p x i)

end Aux
end Charge

#print axioms Charge.Aux.physical_entry

end YMCS.Torus.WilsonLoop.Time
