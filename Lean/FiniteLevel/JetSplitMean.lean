import JetShadeScalar
import JetRealForm
/-!
# The phase response of an inherited real connected field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

open YMCS.Curvature.Jet.Response

def densityMean :=
  let u := v.mixed
  let y := jointFactors a
  a.w 0 * oddMean (gaussian (Free s.l s.M ⊕ Fin 1) v.P)
    (curvature u v.P BoundMarks.tag y v.spare) (Response.drift u v.P BoundMarks.tag y v.spare)
    (lead u v.P BoundMarks.tag y v.spare 0) (cubic u v.P BoundMarks.tag y v.spare 0)

lemma real_inherited (re : ∀ i U V, (a.field i U).im = (a.field i V).im) :
    RealMarks v.mixed v.P BoundMarks.tag (jointFactors a) v.spare := by
  intro i d X
  unfold mixed jointFactors
  rw [BoundMarks.marked_piece,v.temp]
  apply s.real_piece v.carry a.wp re
  simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X

set_option maxHeartbeats 1200000 in
theorem mean_response (re : ∀ i U V, (a.field i U).im = (a.field i V).im) :
    v.carryResponse.im = v.densityMean := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.H a.q t.radius v.carry.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b a.q
  have q := v.quiet v.carry a.wp (fun i => (a.valid i).2)
  have h := v.real_inherited re
  rw [carryResponse,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  exact congrArg (a.w 0 * ·) (h.inherited row disk q 0)

#print axioms real_inherited
#print axioms mean_response
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
