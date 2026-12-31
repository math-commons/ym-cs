import ParityKernelPrice
import JetPhaseMoments
/-!
# Separate the Wilson phase cumulant at the level of the integrand

The other terms are the remaining bulk coefficient of grade two,
the cross term from the first grade and its coupling to cubic marks.
They are kept with the normalization and both disconnected products.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)

open YMCS.Curvature.Jet.Response

def otherPhase :=
  let d := Resolution.factors s
  let K := clippedPhase v T
  let A := curvature v.probes v.P BoundMarks.tag d v.spare
  let B := drift v.probes v.P BoundMarks.tag d v.spare
  let f := lead v.probes v.P BoundMarks.tag d v.spare
  let p := cubic v.probes v.P BoundMarks.tag d v.spare
  Response.oddPair (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
    (fun Y => A Y - K Y) B (f 0) (p 0) (f 1) (p 1)

set_option maxHeartbeats 1000000 in
theorem response_split (bare : s.laws = Laws.start _ s.β 1)
    (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    (fullPair v).im - phaseCumulant v T = otherPhase v T := by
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
  have r : RealMarks v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare :=
    v.real_probe s re
  have f := moments v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare row disk
    v.stationary r 0 1
  have z := kernel_moments v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare
    row disk r 0 1
  have e : (fullPair v).im =
      Response.oddPair (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
        (curvature v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare)
        (drift v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare)
        (lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 0)
        (cubic v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 0)
        (lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 1)
        (cubic v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare 1) :=
    r.direct row disk v.stationary 0 1
  rw [e]
  dsimp only [phaseCumulant,otherPhase]
  rw [← clipped_eq v T bare]
  exact subtract_phase _ _ _ _ _ _ _ _ f z

theorem two_prices (bare : s.laws = Laws.start _ s.β 1)
    (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    |phaseCumulant v T| ≤ layerPrice s ∧ |otherPhase v T| ≤ layerPrice s := by
  obtain ⟨a,b⟩ := selected_bounds v
  rw [← response_split v T bare re,← cumulant v T bare re,← Complex.sub_im]
  exact ⟨(Complex.abs_im_le_norm _).trans a,(Complex.abs_im_le_norm _).trans b⟩

theorem signed_six (bare : s.laws = Laws.start _ s.β 1)
    (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    v.directResponse.im = s.weight * (phaseCumulant v T + otherPhase v T) := by
  rw [← response_split v T bare re,add_sub_cancel,Resolution.directResponse,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  rfl

#print axioms response_split
#print axioms two_prices
#print axioms signed_six
end YMCS.Torus.ParityClover.Bare
end
