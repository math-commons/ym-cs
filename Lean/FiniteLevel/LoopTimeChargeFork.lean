import LoopTimeChargeTransverse
/-!
# A wall factor and two transverse half-plane factors cost at most the unmarked partition function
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

variable (c : Cut N) {i : Axis}
lemma two_planes (w : EvenBox N) (β : ℝ) (k : ℤ)
    (d : i ≠ c.axis) (f g : Layer N i) {b : Field N → ℂ}
    (v : Continuous b) (n : NearSide c f.fn) (r : FarSide c g.fn)
    (s : OnWall c b) (a : ∀ U, ‖b U‖ ≤ 1) :
    ‖∫ U, density β k U * (b U * (f.fn U * g.fn U)) ∂prior N‖ ≤ ‖Z N β k‖ := by
  rw [← weighted_eq]
  have h := crossing c β k f.cont g.cont v n r s a
  have A := layer_bound w β k (doubled c d f)
  have B := layer_bound w β k (doubled c d g)
  exact le_of_mul_le_mul_left (h.trans ((add_le_add A B).trans_eq (two_mul _).symm))
    (by norm_num : (0:ℝ) < 2)

end Charge

#print axioms Charge.two_planes

end YMCS.Torus.WilsonLoop.Time
