import ParityPhaseGrades
import ParitySourceChoice
import ParityPhaseResidual
/-!
# Vanishing of the higher density for the two real marks

The cancellation is pointwise. Neither the two marked rows nor
the auxiliary coordinates need to satisfy a reflection identity.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open YMCS.Curvature.Jet.Response
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)

theorem pair_zero (h : v.Shared) : quarticAndDrift v = 0 := by
  unfold Resolution.Shared at h
  have d (X) : (U v.probes v.P BoundMarks.tag (Resolution.factors s)
      v.spare 1 X).im = 0 :=
    h.drift_zero v.D s.q v.spare X v.anchor v.ok.toTuning
  have y (X) : higherDensity v X = 0 := by
    have f : (fourth v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare X).im = 0 :=
      h.fourth_zero v.D s.q v.spare X v.anchor v.ok.toTuning
    simp only [higherDensity,f,d,mul_zero,add_zero]
  simp [quarticAndDrift,Response.oddPair,Response.oddMean,Response.drift,y,d]

#print axioms pair_zero
end YMCS.Torus.ParityClover.Flow
end
