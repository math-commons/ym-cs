import ParityFlowKernel
/-!
# Two-amplitude measurements of the restricted density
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
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


def evenAngle (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (angle s T X + angle s T (-X))/2

def estimate (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (16 * evenAngle s T (Sparse.half X) - evenAngle s T X)/3

def estimateEntry (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (i j : Pin (Free s.l s.M)) :=
  estimate s T (probeAt i j 1) - estimate s T (probeAt i j (-1))

lemma angle_rest
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) :
    evenAngle s T X = residualAt v X + (evenSource v X).im := by
  rw [evenAngle,angle_eq v T X h small,
    angle_eq v T (-X) (Sparse.pulse.neg X h) small]
  change _ = (((exponent v X + exponent v (-X))/2 - evenSource v X).im + _)
  simp

lemma estimate_error
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) :
    estimate s T X - (sourceQuad v X).im =
      (16*residualAt v (Sparse.half X) - residualAt v X)/3 := by
  have c := congrArg Complex.im (source_quad v X h)
  simp [Complex.mul_im] at c
  rw [estimate,angle_rest v T _ (half_pulse X h) small,angle_rest v T X h small]
  linarith


#print axioms estimate_error
end YMCS.Torus.ParityClover.Flow
end
