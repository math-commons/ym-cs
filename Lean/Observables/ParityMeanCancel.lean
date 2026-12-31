import ParityPairCancel
import ParityFlowDensity
/-!
# Exact quadratic reduction for the signed density at each selected step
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

theorem mean_zero (h : v.Shared) : restMean v = 0 := by
  unfold Resolution.Shared at h
  have d (X) : (U v.mixed v.P BoundMarks.tag (Resolution.jointFactors a)
      v.spare 1 X).im = 0 :=
    h.drift_zero v.H a.q v.spare X v.anchor v.ok.toTuning
  have f (X) : (fourth v.mixed v.P BoundMarks.tag (Resolution.jointFactors a)
      v.spare X).im = 0 :=
    h.fourth_zero v.H a.q v.spare X v.anchor v.ok.toTuning
  simp [restMean,Response.oddMean,Response.drift,f,d]

variable {p : PairStep.Split a} {q : p.Terms}

theorem higher_zero (h : q.Shared) : higherPart q = 0 := by
  rw [higherPart,mean_zero _ h.mean,pair_zero _ h.pair,mul_zero,mul_zero,add_zero]

theorem density_matrix (h : q.Shared) (T : CoreForm s.E s.p.t 0) :
    q.density = matrixPart T q := by
  rw [density_split T q,higher_zero h,add_zero]

#print axioms mean_zero
#print axioms higher_zero
#print axioms density_matrix
end YMCS.Torus.ParityClover.Flow
end
