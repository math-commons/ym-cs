import LoopTimeAuxCCArcMove
/-!
# Exact reflection at the level of the trace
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

lemma arc_mirror (U : Field N) :
    physicalTransport e x p p 0 t (Rigid.slide (timeShift e (n+1-extent p t)) U) =
      seamPair n (extent p t) * backPhysical e x (!p) (!p) 0 t.rev U := by
  rw [forward_arc,shifted_path,move_arc,phase_start,phase_stop _ _ _ (extent_le p t),
    mul_one,from_origin,to_origin _ _ _ (extent_le p t),arc_reverse,opposite_spin,backward_arc]

theorem reflected (U : Field N) :
    Track.opened e x p p 0 t (Rigid.slide (timeShift e (n+1-extent p t)) U) =
      returned e x (!p) (!p) 0 t.rev U := by
  rw [Track.opened,physical_identity,arc_mirror,← mul_assoc,reflected_phase,returned,
    reverse_identity]

end Aux
end Charge

#print axioms Charge.Aux.arc_mirror
#print axioms Charge.Aux.reflected

end YMCS.Torus.WilsonLoop.Time
