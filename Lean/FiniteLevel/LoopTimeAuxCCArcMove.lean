import LoopTimeAuxCCFactor
/-!
# Adjugate transport on translated arcs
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

def spinIndex (p : Bool) : Torus.Spin := if p then 0 else 1

lemma opposite_spin : flip (spinIndex p) = spinIndex (!p) := by
  cases p <;> simp [flip,spinIndex]

lemma move_arc (v : Site N) (U : Field N) (z w : Site N) (r : Torus.Spin) (Q : SU) :
    arcPair (Rigid.slide v U) z w r Q = (Rigid.phase v w * Rigid.phase v z) *
      arcPair U (Rigid.addr v z) (Rigid.addr v w) r Q := by
  simp only [arcPair,colorPair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [slide_adjugate]
  change Rigid.phase v w * (dirac U).adjugate (Rigid.addr v w,j,r) (Rigid.addr v z,i,r) *
    Rigid.phase v z * Q.val i j = _
  ring

lemma forward_arc (U : Field N) : physicalTransport e x p p 0 t U =
    arcPair U (Plane.point e (x,0)) (Plane.point e (x,cyc n (extent p t))) (spinIndex p)
      (pathFrom (line e U) 0 (extent p t) x) := by
  rw [physicalTransport,landing_time,temporal_forward]
  cases p <;> rfl

lemma backward_arc (U : Field N) : backPhysical e x (!p) (!p) 0 t.rev U =
    arcPair U (Plane.point e (x,0)) (Plane.point e (x,cyc n (n+1-extent p t))) (spinIndex (!p))
      (pathFrom (line e U) (n+1-extent p t) (extent p t) x)⁻¹ := by
  rw [backPhysical,landing_time,opposite_extent,temporal_reversed]
  cases p <;> rfl

end Aux
end Charge

#print axioms Charge.Aux.move_arc
#print axioms Charge.Aux.forward_arc
#print axioms Charge.Aux.backward_arc

end YMCS.Torus.WilsonLoop.Time
