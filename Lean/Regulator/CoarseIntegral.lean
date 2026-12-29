import CoarseTuning

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

namespace Coarse

open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable [LinearOrder (Free l M)]

lemma unchanged (P : Parameters) (X : Modes l M) (u : J → ℂ)
    (F : Finset (Free l M)) :
    exponent (weighted s q G) P F (TaylorLog.decorate external u (multiplier s q)) X =
      exponent (input s q G) P F (factors s q u) X := by
  refine tsum_congr fun d => ?_
  simp only [TaylorLog.decorate,factors,weighted]
  split
  · rw [mul_assoc,mul_assoc]
    exact congrArg (_ * ·) (neutral s q G P X d)
  rfl

lemma same_pair (P : Parameters) (u v : J → ℂ)
    (rot : Rotated (input s q G) P (factors s q u) (factors s q v)) :
    Rotated (weighted s q G) P (TaylorLog.decorate external u (multiplier s q))
      (TaylorLog.decorate external v (multiplier s q)) := by
  obtain ⟨R,y⟩ := rot
  exact ⟨R,fun X h => by rw [unchanged,unchanged]; exact y X h⟩

theorem read (b : Anchors s q C G) (a : Ready s C P) (u : J → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (T : Finset (Free l M)) (μ : Measure Colour.Triple) :
    actual (weighted s q G) P μ T (TaylorLog.decorate external u (multiplier s q)) =
      integralAt s G a.toTuning u hu T μ := by
  rw [← actual_eq s q G b a.toTuning u hu T μ]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => congrArg Complex.exp (unchanged s q G P X u T)

variable (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure] [Countable J]

theorem joint_cost (b : Anchors s q C G) (a : Ready s C P) (x : Free l M) :
    ∑ T, cost (w (place q) (rate_pos s).le (JointMasks.frame root x T))
      (JointMasks.joint (weighted s q G) P μ external (multiplier s q) x T)
        ≤ (P.t/P.u)^2 :=
  JointMasks.joint_budget _ P μ triple_dim (RootCount.row (budget s q G b a)) a.slack
    root (place q) external (rate_pos s).le x (contains s q G) (slots q)
    (size_nn q) (cover q) (reduction s q)

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
