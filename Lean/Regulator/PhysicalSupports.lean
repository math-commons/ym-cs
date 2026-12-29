import WeightedVertices

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}
variable (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ energy V U)) {β : ℝ} {k : ℤ}

open YMCS.Conditioned
open YMCS.RootSplit
variable [LinearOrder (Free l M)]


lemma same_groups {ι : Type} [LinearOrder ι] {I J : Finset ι → ℂ}
    {f g : ι → Finset ι → ℂ} (a : YMCS.RootSplit.Data I f) (b : YMCS.RootSplit.Data J g)
    (h : ∀ A, I A = J A) : f = g := by
  funext x
  refine funext (YMCS.RootSplit.invert ?_)
  intro A
  rw [a.localSum,b.localSum,YMCS.RootSplit.delta,YMCS.RootSplit.delta,h,h]

omit [μ.IsAddHaarMeasure] in
lemma weighted_actual (P : Parameters) (A : Finset (Free l M)) :
    YMCS.Occurrence.actual (weightedInput s G) P μ A (slackAt s) =
      YMCS.Occurrence.actual (vertices s G) P μ A (fun _ => 1) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only
  congr 1
  apply tsum_congr
  intro a
  rw [weighted_term,one_mul]
  rfl

def TotalCost (s : Scale l m H) (c : Free l M → Finset (Free l M) → ℂ) (w : ℝ) :=
  ∀ x, ∑ T, ‖c x T‖ * Real.exp (rateOut s * YMCS.SpatialLog.extent (anchor l M) x T) ≤ w

theorem spatial_log (b : Anchored s C G) (a : Tuning s C P) :
    TotalCost s (assigned s G μ P) ((P.t/P.u)^2) := by
  let T := weightedInput s G
  have r := weighted_row s G b a
  have y := YMCS.Masked.data T P μ triple_dim r a.slack _ (slack_bound s)
  have z := YMCS.Masked.data _ P μ triple_dim (vertex_row s G b a) a.slack
    (fun _ => 1) (fun _ => norm_one.le)
  have e := same_groups y z (weighted_actual s G μ P)
  intro x
  unfold assigned
  rw [← e]
  exact YMCS.SpatialLog.log_supports _ _ μ triple_dim r a.slack (anchor l M)
    (rate_pos s).le (pay s) x


end
end YMCS.Torus.Vacuum.Slice
