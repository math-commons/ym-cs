import LevelTailSite
import PeakFourthRemainder
/-!
# One scalar remainder estimate, summed over the full angular density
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
namespace Higher
def totalDiff (G : Dens M) (u v : Config M) (s : ℝ) := ∑ x, rowDiff (G x) u v s

theorem Change.total (z : Change u v o a b ε) (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (h : 0 < t) (sm : t ≤ 1) {G : Dens M} (hk : 0 ≤ K) (g : pays ha.le K G) :
    ‖comb t (totalDiff G u v)‖ ≤ t^2 * (28*ε*b*Mixed.volume (a/2)*K) := by
  have y : comb t (totalDiff G u v) = ∑ x, comb t (rowDiff (G x) u v) := by
    simp only [comb,totalDiff,smul_sum,sum_add_distrib,sum_sub_distrib]
  rw [y]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun x _ => (z.site ha hb he h sm x (G x)).trans
    (mul_le_mul_of_nonneg_left (g x) (by positivity))).trans ?_
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (YMCS.Peak.Lattice.site_budget (half_pos ha) o)
    (show 0 ≤ 28*t^2*ε*b by positivity)) hk).trans_eq (by ring)

lemma total_real (G : Dens M) (u v : AngleSlot M → ℝ) (s : ℝ) :
    totalDiff G (fun i => u i) (fun i => v i) s =
      SeriesGradient.total G (s • u) - SeriesGradient.total G (s • v) := by
  have y (w : AngleSlot M → ℝ) :
      stretch (fun i => w i) s = fun i => (((s • w) i):ℂ) := by
    funext i
    simp [stretch]
  simp only [totalDiff,rowDiff,y,SeriesGradient.total,sum_sub_distrib]
  rfl

#print axioms Change.total
#print axioms total_real

end Higher

end YMCS.Level.PureGuard
