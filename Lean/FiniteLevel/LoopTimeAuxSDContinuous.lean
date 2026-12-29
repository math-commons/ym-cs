import LoopTimeAuxSDSplit
/-!
# Continuity for fermion responses without matrix inversion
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

lemma pair_cont {Q : Field N → SU} (h : Continuous Q) :
    Continuous (fun U => colorPair (Q U) (actualCofactor e x y p q s t U)) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (dirac_continuous.matrix_adjugate.matrix_elem _ _).mul (h.subtype_val.matrix_elem i j)

lemma site_cont (z : Site N) : Continuous (scalarAt z) := by
  unfold scalarAt diagBlock
  refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun j _ => ?_
  exact dirac_continuous.matrix_adjugate.matrix_elem (z,c,j) (z,c,j)

lemma axial_cont (z : Site N) (i : Axis) : Continuous (axialAt z i) := by
  have c : Continuous (stepOp (N:=N) i) := by
    apply continuous_matrix
    intro a b
    exact (continuous_const.mul (shift_continuous _ _ _ _ _)).add
      (continuous_const.mul (shift_continuous _ _ _ _ _).star)
  unfold axialAt diagBlock
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ => ?_
  exact (c.matrix_mul dirac_continuous.matrix_adjugate).matrix_elem (z,a,j) (z,a,j)

lemma spatial_cont (a : ∀ i, Continuous (f i)) : Continuous (Watch.spatial e f) :=
  continuous_finsetProd _ fun i _ => (a i).comp (f:=fun U => Plane.links e U i)
    (continuous_pi fun _ => continuous_apply _)

end Aux
end Charge

#print axioms Charge.Aux.pair_cont
#print axioms Charge.Aux.site_cont
#print axioms Charge.Aux.axial_cont
#print axioms Charge.Aux.spatial_cont

end YMCS.Torus.WilsonLoop.Time
