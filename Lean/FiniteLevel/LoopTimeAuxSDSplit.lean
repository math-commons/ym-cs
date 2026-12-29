import LoopTimeAuxSDUpper
/-!
# Local scalar and temporal hopping traces in the open-line measurements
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

lemma sum_single_color (f : Color → Color → ℂ) : colorPair 1 f = ∑ i, f i i := by
  change ∑ i, ∑ j, f i j * (1:Mat Color) i j = _
  simp [Matrix.one_apply]

lemma scalar_split (U : Field N) :
    scalarAt (Plane.point e (x,s)) U =
    localPair e x true true s U + localPair e x false false s U := by
  rw [localPair,localPair,sum_single_color,sum_single_color,scalarAt,diagBlock,
    Finset.sum_comm,Fin.sum_univ_two]
  rfl

lemma axial_split (U : Field N) :
    axialAt (Plane.point e (x,finRotate _ t)) 2 U =
    edgeSign t * prevPair e x true t U +
    edgeSign (finRotate _ t) * nextPair e x false (finRotate _ t) U := by
  rw [axialAt,diagBlock,Finset.sum_comm,Fin.sum_univ_two]
  have h := Plane.point_time e x t
  have a (c : Color) := upper_trace U (Plane.point e (x,t)) c
  simp only [h,sign_time] at a
  have r : star (if t=Fin.last n then (-1:ℂ) else 1) = edgeSign t := by
    by_cases y : t=Fin.last n <;> simp [edgeSign,y]
  simp only [a,r,lower_trace,sign_time,Plane.point_time,← Finset.mul_sum]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.sum_single_color
#print axioms Charge.Aux.scalar_split
#print axioms Charge.Aux.axial_split

end YMCS.Torus.WilsonLoop.Time
