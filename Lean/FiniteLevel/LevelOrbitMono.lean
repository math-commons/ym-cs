import LevelSpreadLift
import LevelTailTotal
import LevelTentAgree
/-!
# Cancellation for a monomial that touches a changed link
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
theorem touched (hr : 0 < r) (T : OutputSeries M) (x : Site M) (m : AngleSlot M →₀ ℕ)
    {z : Fin 4 → Config M} (hb : 0 ≤ b) (hz : ∀ p i, ‖z p i‖ ≤ 1)
    (e : ∀ i, ∑ p, z p i = 0)
    (sp : ∀ p, WindowSize (z p) o r b)
    {j : AngleSlot M} (hj : j ∈ m.support) (h : j.1.1 = o) :
    ‖∑ p, (Hol.mon T m (z p) - Hol.mon T m 0)‖ ≤
      4*b*exp (-(r/2)*dist (locate x) (locate o)) *((w (fineMark M) hr.le {locate x}).val m * ‖entry m T‖) := by
  let z₀ (p : Fin 4) (i : AngleSlot M) := if i ∈ m.support then z p i else 0
  let W := Higher.chargeAt x o hr m
  have hW : 0 ≤ W := mul_nonneg (exp_pos _).le (SpatialCost.pos _ _)
  have eq (p : Fin 4) : Hol.mon T m (z p) = Hol.mon T m (z₀ p) := by
    refine congrArg (entry m T * ·) (prod_congr rfl ?_)
    intro i hi
    simp only [z₀,if_pos (mem_sigma.mp (show i ∈ m.support.sigma _ from hi)).1]
  have n₀ (i) : ∑ p, z₀ p i = 0 := by
    simp only [z₀]
    split <;> simp [e]
  have a₁ (p i) : ‖z₀ p i‖ ≤ min 1 (√(W*b)) := by
    by_cases h : i ∈ m.support
    · simp only [z₀,if_pos h]
      exact le_min (hz _ _) ((sp p).bound hr hb x hj ‹j.1.1 = o› i h)
    simp only [z₀,if_neg h,norm_zero]
    positivity
  simp only [eq]
  refine (centered_mon m T (by positivity) (min_le_left _ _) a₁ n₀).trans ?_
  have y₀ := pow_le_pow_left₀ (show 0 ≤ min 1 (√(W*b)) by positivity) (min_le_right _ _) 2
  rw [Real.sq_sqrt (by positivity)] at y₀
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y₀
    (by norm_num : (0:ℝ) ≤ 4)) (norm_nonneg _)).trans_eq ?_
  unfold W Higher.chargeAt
  ring

#print axioms touched

end Orbit

end YMCS.Level.PureGuard
