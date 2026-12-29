import LoopTimeAuxOrdinary
import TrackCyclic
/-!
# Exchanging the source and sink on a complementary temporal arc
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

variable (W M : T n → Mat I) (p : Bool) (s t : T n) (V H : Mat I)

omit [Fintype I] in
lemma ext_hit (r : T n) :
    hit t V ((finRotate _).symm r) = hit (finRotate _ t) V r := by
  simp only [hit,Equiv.symm_apply_eq]

lemma read_order :
    readOp W 1 p s t V H =
    trace (Bridge.product (fun r => W r * (hit s V r * hit (finRotate _ t) H r))) := by
  rw [readOp,Track.advance]
  simp only [ext_hit]
  simp [tick,Matrix.mul_assoc]

lemma swap_order (h : s ≠ finRotate _ t) :
    readOp W 1 p s t V H =
    readOp W 1 p (finRotate _ t) ((finRotate _).symm s) H V := by
  rw [read_order,read_order,Equiv.apply_symm_apply]
  have a (r : T n) :
      hit s V r * hit (finRotate _ t) H r = hit (finRotate _ t) H r * hit s V r := by
    by_cases l : r=s
    · subst r; simp only [hit,if_neg h,Matrix.mul_one,Matrix.one_mul]
    simp [hit,l]
  simp_rw [a]

lemma adjacent :
    readOp W 1 p (finRotate _ t) t V H =
    trace (Bridge.product (fun r => W r * hit (finRotate _ t) (V*H) r)) := by
  rw [read_order]
  have a (r : T n) :
      hit (finRotate _ t) V r * hit (finRotate _ t) H r =
      hit (finRotate _ t) (V*H) r := by
    by_cases l : r=finRotate _ t <;> simp only [hit,l,if_true,if_false,Matrix.one_mul]
  simp_rw [a]

end Aux
end Charge

#print axioms Charge.Aux.ext_hit
#print axioms Charge.Aux.read_order
#print axioms Charge.Aux.swap_order
#print axioms Charge.Aux.adjacent

end YMCS.Torus.WilsonLoop.Time
