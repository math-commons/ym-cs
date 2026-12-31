import ParityLiftPhysical
import ParityGaugeChart
/-!
# Lift bounds in the angular coordinates used by the real-pair recursion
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
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Retained

theorem norm_lift {K : ℝ} (n : 0 ≤ K) (h : BoundedLift l τ K)
    (v : Passage r X z ρ) (A : Fields v.w.M) :
    ‖Retained.direction p.t (lowLift v.w.D A)‖ ≤ K * ‖Retained.direction p.t A‖ := by
  obtain ⟨m,C,d⟩ := v.w.edge.origin
  let u : Row v.w.M := fun i => asSpace A i.1 i.2
  have h' : ‖Retained.direction p.t A‖ = ‖(p.t/2)⁻¹‖ * ‖u‖ :=
    norm_smul (p.t/2)⁻¹ u
  rw [h',mul_left_comm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  change ‖(p.t/2)⁻¹ * fill (Slice.response v.w.D (Slice.assemble v.w.M u)) i.1 i.2‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs (fill _ _ _)]
  exact mul_le_mul_of_nonneg_left (h d v.w.D i.1 i.2 u) (norm_nonneg _)

#print axioms norm_lift
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
