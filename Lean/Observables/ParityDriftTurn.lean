import ParityDriftDifference
/-!
# Reading the mixed coefficient from physical phase quotients

Subtract the zero-background response before dividing by the two
ray factors. The doubled phase identity avoids logarithm choices.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {t z : ℝ} {k : ℤ}
    {V : SeriesMat l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}
    {G G₁ G₂ G₃ : JointSource l M}
open Conversion YMCS.AnalyticHistory Angular
open YMCS.Degrees YMCS.RootCount YMCS.Vertices YMCS.Occurrence
open YMCS.Torus.ParityClover.Bare
namespace Drift
open TwoFields
variable {m H ξ : ℝ} {s : Scale l m H}
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G)
    {u : AngleSlot M → ℝ} {x : Slot l M → ℝ} {ε : ℝ}
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
variable (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (r : MovingReal G)

include r a in
lemma compare_source (hu : ‖u‖ < 1) (hx : ‖x‖ < 1) (b : ℝ) :
    phaseOf (Complex.exp (series G b x u)) = phaseOf (response G ε u x) := by
  rw [exp_series a (unit_box hu.le) (unit_box hx.le),r.same_turn b ε hu hx]

include hu hx r a in
theorem mixed_turn :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      phaseOf (response G ε (t • u) (t • x)) / phaseOf (response G ε 0 (t • x)) =
        Complex.exp (2 * (((changeAt G ε x u t).im * t^2:ℝ):ℂ) * Complex.I) := by
  have d : ∀ᶠ t : ℝ in 𝓝 0, ‖t • u‖ < 1 :=
    (continuous_id.smul continuous_const).continuousAt.norm.eventually
      (gt_mem_nhds (by simp))
  have e : ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ < 1 :=
    (continuous_id.smul continuous_const).continuousAt.norm.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds d,mem_nhdsWithin_of_mem_nhds e,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)]
    with t ht y z h
  rw [← compare_source a r y z (t*ε),
    ← compare_source a r (show ‖(0 : AngleSlot M → ℝ)‖ < 1 by simp) z (t*ε),
    turn_exp,turn_exp,← Complex.exp_sub,← sub_mul,← mul_sub,← Complex.ofReal_sub,
    ← Complex.sub_im,series_difference hu hx (by simpa using h) ht,← Complex.ofReal_pow,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,mul_comm (t^2)]

#print axioms compare_source
#print axioms mixed_turn
end Drift
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
end
