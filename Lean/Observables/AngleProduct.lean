import FluxLimit

/-!
# Logarithm of the rotated quaternion link at the origin
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation

def turn (v : Triple) := Angular.angle (Assembly.Smoothing.product v)

lemma turn_zero : turn 0 = 0 := by
  rw [turn,product_zero,Angular.angle_one]

lemma turn_regular : ContDiffAt ℝ ω turn 0 :=
  Angular.analytic_angle product_regular product_zero

lemma turn_slope (v : Triple) : fderiv ℝ turn 0 v = Assembly.Smoothing.slope v := by
  have d : HasFDerivAt Angular.undo (ContinuousLinearMap.id ℝ Angular.R)
      (Angular.get (Assembly.Smoothing.product ((0:ℝ) • v))) := by
    rw [zero_smul,product_zero,Angular.get_one]
    exact Conversion.outgoing.2.2
  have t : HasDerivAt (fun x : ℝ => turn (x • v)) (Assembly.Smoothing.slope v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Angular.undo) (l' := ContinuousLinearMap.id ℝ Angular.R) 0 d (get_ray v)
  have e : HasFDerivAt turn (fderiv ℝ turn 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact (turn_regular.differentiableAt (by simp)).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (l := turn) (l' := fderiv ℝ turn 0) 0 e (ray_linear v)).unique t

def turnEntry (i : Axis) (v : Triple) : ℂ := turn v i

def TurnDisk (a : ℝ) :=
  ∀ i, ∃ T, ‖T‖ ≤ 1 ∧ LocalTaylor.Realizes (turnEntry i) a T

theorem turn_disk : ∃ a, 0 < a ∧ TurnDisk a := by
  have h (i : Axis) : ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∃ T, ‖T‖ ≤ 1 ∧ LocalTaylor.Realizes (turnEntry i) a T := by
    have s : ContDiffAt ℝ ω (turnEntry i) 0 :=
      Germ.cx (contDiffAt_pi.mp turn_regular i)
    obtain ⟨R,p,f⟩ := LocalTaylor.small_cube s (by simp [turnEntry,turn_zero]) one_pos
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),self_mem_nhdsWithin]
      with b hb x using f b (le_of_lt x) hb.le
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (eventually_all.mpr h)).exists

#print axioms turn_zero
#print axioms turn_regular
#print axioms turn_slope
#print axioms turn_disk

end YMCS.Descent.Chart
