import LoopTimeAuxEndpointCost
/-!
# The two enlarged traces use one and the same unmodified temporal rotation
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
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

namespace Aux

open YMCS.TimeCycle
variable {n : ℕ} (B C W : T n → Mat I)

def traceOp (L R H : T n → Mat (Many I)) :=
  trace (partialProduct (fun r => L r * spinLink (W r) * R r * sheet (B r) (C r) * H r)
    (Fin.last n))

lemma trace_marked (x y : X I) (s t : T n) :
    readCofactor B C W x y s t =
      traceOp B C W (lastLeg y t) (firstLeg x s) (secondLeg x s) := by
  unfold readCofactor lineTrace traceOp
  simp_rw [source_step]

lemma trace_free : readFree B C W = traceOp B C W 1 1 1 := by
  simp only [readFree,lineTrace,Pi.zero_apply,bare_step,traceOp,Pi.one_apply,
    Matrix.one_mul,Matrix.mul_one]

lemma sign_unit (s t : T n) : ‖2*sign s t‖ = 1 := by rw [norm_mul,sign_abs];norm_num

theorem trace_adjugate (e : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (r : ∀ t, W t * (W t)ᴴ = 1) (h : ∀ t, (B t).PosSemidef)
    (x y : X I) (s t : T n) :
    2*sign s t * (GaugeTime.raw B C W).adjugate (y,t) (x,s) =
      traceOp B C W (lastLeg y t) (firstLeg x s) (secondLeg x s) - traceOp B C W 1 1 1 := by
  rw [← cofactor_identity B C W x y s t e d r h,trace_free,trace_marked]

end Aux
end Charge

#print axioms Charge.Aux.trace_marked
#print axioms Charge.Aux.trace_free
#print axioms Charge.Aux.sign_unit
#print axioms Charge.Aux.trace_adjugate

end YMCS.Torus.WilsonLoop.Time
