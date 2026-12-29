import LoopTimeAuxSDEndpoints
/-!
# Site traces in terms of the two positive transfer profiles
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

open Track Interlace
variable {β : ℝ} {f : T n → Links N → ℂ}

open Beam

lemma point_origin : Plane.point e (0,0) = 0 := by
  funext i
  fin_cases i <;> simp [Plane.point,Plane.join,Plane.clock] <;> rfl

lemma scalar_endpoint (U : Field N) :
    scalarAt 0 U = Track.opened e 0 true true 0 0 U +
      returned e 0 false false 0 (Fin.last n) U := by
  rw [upper_first,lower_last,← point_origin e,scalar_split]

lemma axial_endpoint (U : Field N) :
    (-1:ℂ) * axialAt 0 2 U = Track.opened e 0 false false 0 0 U +
      returned e 0 true true 0 (Fin.last n) U := by
  have z := axial_split e 0 (Fin.last n) U
  rw [finRotate_last,point_origin] at z
  rw [lower_first,upper_last,z,neg_one_mul,neg_add_rev]

lemma plain_add (e : (N 2).val = n+1) (β : ℝ) (k : ℕ) {F G : Field N → ℂ}
    (h : Continuous F) (g : Continuous G) :
    plain β k (fun U => F U + G U) = plain β k F + plain β k G := by
  rw [← line_plain e,← line_plain e,← line_plain e,line_add e β k (fun _ => continuous_const) h g]

lemma scalar_profile (β : ℝ) (k : ℕ) :
    plain β k (scalarAt (N:=N) 0) =
    Beam.profile e true 0 β k 0 + reverseProfile e false 0 β k (Fin.last n) := by
  rw [funext (scalar_endpoint e)]
  have a : Continuous (Track.opened e 0 true true 0 0) := by
    rw [funext (upper_first e 0)]
    exact pair_cont e 0 0 true true 0 0 (Q:=fun _ => 1) continuous_const
  have v : Continuous (returned e 0 false false 0 (Fin.last n)) := by
    rw [funext (lower_last e 0)]
    exact pair_cont e 0 0 false false 0 0 (Q:=fun _ => 1) continuous_const
  rw [plain_add e β k a v]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.point_origin
#print axioms Charge.Aux.scalar_endpoint
#print axioms Charge.Aux.axial_endpoint
#print axioms Charge.Aux.plain_add
#print axioms Charge.Aux.scalar_profile

end YMCS.Torus.WilsonLoop.Time
