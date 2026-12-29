import LoopTimeAuxSDLinear
/-!
# The normalized local Dirac identity with arbitrary bounded layer measurements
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

variable (β : ℝ) (k : ℕ) (a : ∀ i, Continuous (f i))
include a

theorem signed_equation (z : Site N) :
    2 * lineMean e β k f (scalarAt z) -
      ∑ i, lineMean e β k f (axialAt z i) =
      4 * expectation β ((k+1:ℕ):ℤ) (Watch.spatial e f) := by
  have w : (fun U => 2 * scalarAt z U) =
      fun U => (axialAt z 0 U + axialAt z 1 U) + axialAt z 2 U + 4 * (dirac U).det := by
    funext U
    have h := local_equation z U
    rw [Fin.sum_univ_three] at h
    exact sub_eq_iff_eq_add'.mp h
  have q := congrArg (lineMean e β k f) w
  have b : Continuous (fun U => axialAt z 0 U + axialAt z 1 U) := (axial_cont z 0).add (axial_cont z 1)
  have c : Continuous (fun U => axialAt z 0 U + axialAt z 1 U + axialAt z 2 U) := b.add (axial_cont z 2)
  rw [line_scale,line_add e β k a (G:=fun U => 4 * (dirac U).det) c (continuous_const.mul dirac_continuous.matrix_det),
      line_add e β k a b (axial_cont z 2),line_add e β k a (axial_cont z 0) (axial_cont z 1),
      line_scale,line_det] at q
  rw [Fin.sum_univ_three]
  exact sub_eq_iff_eq_add'.mpr q

end Aux
end Charge

#print axioms Charge.Aux.signed_equation

end YMCS.Torus.WilsonLoop.Time
