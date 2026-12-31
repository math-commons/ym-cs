import ParityPhaseRotation
/-!
# The high logarithm respects real gauge orbits separately at each output site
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
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving TwoFields.Coarse
open YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence YMCS.MeanSeries
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    (u : AngleSlot s.M → ℝ) (b : ‖u‖ ≤ s.p.c) (T : CoreForm s.E s.p.t u)
open YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable [LinearOrder (Free s.l s.M)]
variable {w : AngleSlot s.M → ℝ} (d : ‖w‖ ≤ s.p.c)
    (g : Frames s.M) (e : expPoint s.p.t w = Torus.rotate g (expPoint s.p.t u))
open TwoFields YMCS.RootCount

include b in
omit [LinearOrder (Free s.l s.M)] in
lemma background_at :
    YMCS.OutputRow.background coordinates u = fun i => (u i : ℂ) := by
  have hu := low_box (s:=s) u b
  funext i
  rw [YMCS.OutputRow.background,← Scalar.read u _ hu,read_coordinate]
  exact congrFun (to_complex hu) i

set_option maxHeartbeats 500000 in
include b d e in
theorem row_turn (y : Site s.M) :
    Scalar.value (v.correctionRows y) u = Scalar.value (v.correctionRows y) w := by
  let Q := TwoFields.corners s.l s.M
  have h := JointMasks.plain (rate_pos s.p.s₂).le (size_nn Q) (reduction s.p.s₂ Q)
  have j := v.source_turn u b d g e
  rw [← background_at (s:=s) u b,← background_at (s:=s) w d] at j
  have t := unit_coordinates (l:=s.l) s.p.s₂.disk.data.pos s.M
  have hu := low_box (s:=s) u b
  have hw := low_box (s:=s) w d
  simp only [correctionRows,phaseRows,TwoFields.Coarse.rawHigh,YMCS.AnalyticHistory.raw,Pi.zero_apply,zero_add,
    ← Scalar.read u _ hu,← Scalar.read w _ hw,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Scalar.read,Scalar.read]
  exact OutputRow.equal (TwoFields.Coarse.weighted s.p.s₂ Q v.G) (enlarge v.P) volume triple_dim
    (RootCount.row (TwoFields.Coarse.budget s.p.s₂ Q v.G v.anchor v.ok.enlarge)) v.ok.enlarge.slack
    external h coordinates (reads_norm Q coordinates s.p.s₂.disk.data.pos t)
    (physical_input s.p.s₂ Q v.G) hu hw (same_pair s.p.s₂ Q v.G (enlarge v.P) _ _ j) x

#print axioms background_at
#print axioms row_turn
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
