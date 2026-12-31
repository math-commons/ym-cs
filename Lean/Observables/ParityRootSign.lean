import ParityRootCost
import ParityMatrixProduct
/-!
# The small phase in the physical covariance and cumulant tests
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

open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData ScoreRows.Propagation
open Retained
variable {γ D : ℝ} (v : Passage r X z ρ) (T : v.Core)
variable (s : Spatial p γ D)
variable (F : Account v.first)
local notation "Noise" => Space2 l v.w.M

lemma origin : errorForm v T F 0 = 0 := by
  have d : v.high T 0 = 0 := by
    have e := v.high_match T 0
    rw [WithLp.toLp_zero,map_zero] at e
    exact e
  change F.jetSum (v.high T 0) = _
  rw [d,Account.jetSum]
  refine sum_eq_zero fun i _ => ?_
  have u := F.localCost i
  have w := jet_scale u.fixed (has_gate (v.w.step v.d).move).pos
    (u.rated (r.threshold_floor.trans v.w.start)) 0 0
  simpa using congrArg Complex.im w

include s in
theorem small :
    Signs.Small (fun Y => F.jetSum (v.high T Y)) (rowBound r γ D / v.w.F^2) := by
  refine ⟨error_quad v T F,origin v T F,?_⟩
  intro x y j a e b
  exact (touch v T s F x y j a e b).trans (radius_cost v)

#print axioms origin
#print axioms small
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
