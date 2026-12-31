import JetQuarticBulk
import ParityPhaseTerms
/-!
# An explicit expression for what the quadratic Wilson kernel misses

The remaining phase consists of a quartic bulk term and terms involving
the imaginary part of the first grade of the action. In particular the
formula does not take a difference of two conditional correlations.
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

def higherDensity (Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :=
  let d := Resolution.factors s
  let u := U v.probes v.P BoundMarks.tag d v.spare 1 Y
  (fourth v.probes v.P BoundMarks.tag d v.spare Y).im + u.re * u.im

def quarticAndDrift :=
  let d := Resolution.factors s
  let B := drift v.probes v.P BoundMarks.tag d v.spare
  let f := lead v.probes v.P BoundMarks.tag d v.spare
  let p := cubic v.probes v.P BoundMarks.tag d v.spare
  Response.oddPair (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
    (higherDensity v) B (f 0) (p 0) (f 1) (p 1)

theorem residual_formula (bare : s.laws = Laws.start _ s.β 1) :
    otherPhase v T = quarticAndDrift v := by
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
  have e : (fun Y =>
      curvature v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare Y -
        clippedPhase v T Y) = higherDensity v := by
    rw [← clipped_eq v T bare]
    funext Y
    exact remove_quadratic v.probes v.P BoundMarks.tag (Resolution.factors s)
      v.spare row disk Y
  dsimp only [otherPhase,quarticAndDrift]
  rw [e]

#print axioms residual_formula
end YMCS.Torus.ParityClover.Bare
end
