import DualIntegral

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

variable [LinearOrder (Free l M)] (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    (b : Anchors s q C G) (a : Tuning s C P)

def logs (P : Parameters) :=
  JointMasks.joint (input s q G) P μ external (rebate s q)

def price (P : Parameters) : Prop :=
  ∀ x, ∑ T, cost (w (whereAt q) (rate_pos s).le (JointMasks.frame (anchor l M) x T))
      (logs s q G μ P x T) ≤ (P.t/P.u)^2

variable [Countable J]
include b a
theorem price_logs : price s q G μ P := by
  intro x
  exact JointMasks.joint_budget (input s q G) P μ triple_dim (joint_row s q G b a) a.slack
    (anchor l M) (whereAt q) external (rate_pos s).le x
    (keeps_high q) (keeps_low q) (nonneg q) (fits q) (allowance s q)

theorem read_logs (u : J → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    @RootSplit.Data (Free l M) (fun _ _ => LinearOrder.toDecidableEq _ _) (fun T => integralAt s G a u hu T μ)
      (fun x T => evaluate (character u hu) (logs s q G μ P x T)) := by
  have r := joint_row s q G b a
  have h := JointMasks.plain (rate_pos s).le (nonneg q) (allowance s q)
  have e : (fun T => integralAt s G a u hu T μ) =
      (fun T => actual (input s q G) P μ T (factors s q u)) :=
    funext (fun T => (actual_eq s q G b a u hu T μ).symm)
  rw [e,show (fun x T => evaluate (character u hu) (logs s q G μ P x T)) =
    Masked.parts (input s q G) P μ (factors s q u) from
      funext (fun x => funext (JointMasks.read_joint _ _ _ triple_dim r a.slack external h u hu x))]
  exact Masked.data (input s q G) P μ triple_dim r a.slack _ (JointMasks.decorate_bound external h u hu)

end
end YMCS.Torus.Vacuum.Slice.TwoFields
