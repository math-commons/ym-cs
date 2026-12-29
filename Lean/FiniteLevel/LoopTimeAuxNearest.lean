import LoopTimeAuxReverseBound
/-!
# All equal-time spin entries and both orientations of one-link transfer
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

def localPair (U : Field N) := colorPair 1 (actualCofactor e x x p q s s U)

def nextPair (U : Field N) :=
  colorPair (line e U s x) (actualCofactor e x x p false s (finRotate _ s) U)

def prevPair (U : Field N) :=
  colorPair ((line e U t x)⁻¹) (actualCofactor e x x p true (finRotate _ t) t U)

lemma local_upper : localPair e x p true s = physicalTransport e x p true s s := by
  funext U
  rw [physicalTransport,physical_same]
  rfl

lemma local_lower :
    localPair e x p false (finRotate _ t) = backPhysical e x p false (finRotate _ t) t := by
  funext U
  rw [backPhysical,backLine,reverseSegment,if_pos rfl]
  simp only [Bool.false_eq_true,if_false,mul_one]
  rfl

lemma next_pair : nextPair e x p s = physicalTransport e x p false s s := by
  funext U
  rw [physicalTransport,physicalLine,segment_same]
  simp only [Bool.false_eq_true,if_false,mul_one]
  rfl

lemma prev_pair : prevPair e x p t = backPhysical e x p true (finRotate _ t) t := by
  funext U
  rw [backPhysical,backLine,reverseSegment,if_pos rfl,one_mul]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.local_upper
#print axioms Charge.Aux.local_lower
#print axioms Charge.Aux.next_pair
#print axioms Charge.Aux.prev_pair

end YMCS.Torus.WilsonLoop.Time
