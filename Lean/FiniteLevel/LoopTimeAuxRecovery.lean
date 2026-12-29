import LoopTimeAuxEndpoints
/-!
# Every reordered Wilson cofactor is a two-endpoint trace difference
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

open WilsonSlice
variable (B C W : T n → Mat I)

def sourced (x y : X I) (s t : T n) :=
  markedCycle (fun r => WilsonSlice.pivot (B r) (C r) (W r))
    (fun r => WilsonSlice.incoming (B r) (C r))
    (pulseAt s (leftAt x (W s))) (pulseAt s (rightAt x)) (pulseAt t (bra y))

theorem reorder_entry (x y : X I) (s t : T n)
    (h : ∀ r, W r * (W r)ᴴ = 1) :
    det (sourced B C W x y s t) =
      (GaugeTime.raw B C W).det + sign s t * (GaugeTime.raw B C W).adjugate (y,t) (x,s) :=
  pulse_det _ _ _ _ _ _ _ (endpoint x (B s) (C s) (W s) (h s)) rfl

lemma recovery (x y : X I) (s t : T n) (h : ∀ r, W r * (W r)ᴴ = 1) :
    2*‖(sourced B C W x y s t).det - (GaugeTime.raw B C W).det‖ =
      ‖(GaugeTime.raw B C W).adjugate (y,t) (x,s)‖ := by
  rw [reorder_entry _ _ _ _ _ _ _ h,add_sub_cancel_left,norm_mul,sign_abs]
  ring

end Aux
end Charge

#print axioms Charge.Aux.reorder_entry
#print axioms Charge.Aux.recovery

end YMCS.Torus.WilsonLoop.Time
