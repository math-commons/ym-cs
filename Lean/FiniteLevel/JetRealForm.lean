import JetRealMoment
import JetRealBase
/-!
# The first possible odd coefficient for the direct clover pair
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s}

namespace Resolution
variable (v : Resolution a)


open YMCS.Curvature.Jet.Response

def densityResponse :=
  let u := v.probes
  let y := factors s
  s.weight * oddPair (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
    (curvature u v.P BoundMarks.tag y v.spare) (drift u v.P BoundMarks.tag y v.spare)
    (lead u v.P BoundMarks.tag y v.spare 0) (cubic u v.P BoundMarks.tag y v.spare 0)
    (lead u v.P BoundMarks.tag y v.spare 1) (cubic u v.P BoundMarks.tag y v.spare 1)

set_option maxHeartbeats 1200000 in
theorem phase_response (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    v.directResponse.im = v.densityResponse := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ b v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P b v.D s.q t.radius v.pair.1)
  have disk := BoundMarks.origin_disk s.p.s₂ b s.q
  have h : RealMarks v.probes v.P BoundMarks.tag (factors s) v.spare := v.real_probe s re
  rw [directResponse,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  exact congrArg (s.weight * ·) (h.direct row disk v.stationary 0 1)

#print axioms phase_response
end Resolution
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
