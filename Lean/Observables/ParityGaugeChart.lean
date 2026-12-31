import ParityGaugeFirst
import ParityMovingJet
import WSignalDecode
/-!
# Reading a charged observable along an arbitrary path with a prescribed velocity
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open YMCS.Degrees YMCS.MeanSeries
namespace Retained
variable {c t : ℝ} {f : Field N → ℂ} {F : Series (AngleSlot N)}
open YMCS.SeriesGradient
open Torus.WilsonLoop.Marked.Ball.Slot
variable {V : ℝ → Field N} {A : Fields N}

def direction (t : ℝ) (A : Fields N) (i : AngleSlot N) :=
  (t/2)⁻¹ * asSpace A i.1 i.2

theorem decode_deriv (ht : 0 < t) (a : atIdentity V (vel (asSpace A))) :
    HasDerivAt (fun r => decode t (V r)) (direction t A) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have e := (Signal.scaled_decode a t ht i).const_mul (t/2)⁻¹
  simpa only [Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (show t/2 ≠ 0 by positivity)]
    using! e

theorem chart_jet {b : ℂ} (ht : 0 < t) (hc : 0 < c) (bc : c ≤ 1)
    (g : GaugeFixed f) (d : FieldSeries t c (fun U => f U - b) F)
    (a : atIdentity V (vel (asSpace A))) :
    Tendsto (fun r : ℝ => (f (V r) - f 1)/(r:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (evaluateReal (degreePart 2 F) (direction t A))) := by
  have e := decode_deriv ht a
  have z : decode t (V 0) = 0 := by rw [zero_of_jet a,Signal.decode_zero]
  have u := e.continuousAt.tendsto
  rw [z] at u
  have w := moving_second F _ (no_retained_linear hc g d) z e
  have h : evaluateReal F 0 = f 1 - b := by
    rw [eval_eq _ _ (by simp),d _ (by simpa using hc.le),Continuation.exp_zero]
  refine w.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (u.eventually (Metric.closedBall_mem_nhds 0 hc)),
    mem_nhdsWithin_of_mem_nhds ((identity_limit a).eventually (Signal.lift_back t ht))]
    with r hr hy
  have j : ‖decode t (V r)‖ ≤ c := by simpa using hr
  rw [eval_eq _ _ (unit_box (j.trans bc)),d _ j,hy,h,sub_sub_sub_cancel_right]

#print axioms decode_deriv
#print axioms chart_jet
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
