import LevelDriftUniform
import HighReversal
/-!
# The exact first variation of the finite contour exponent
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace Still
open Source Station
variable {ι α : Type} [Fintype ι] [Fintype α] {T : Input ι α r} {p : Vec ι} {c : ℂ}

lemma ray (Y : Vec ι) : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const Y

omit [Fintype α] in
lemma entry_ray (hr : 0 < r) (T : Input ι α r) (Y : Vec ι) (a : α) :
    HasDerivAt (fun t : ℝ => T.f a (t • Y))
      (fderiv ℂ (T.f a) 0 (mask (T.S a) Y)) 0 := by
  have an := ((T.ctrl a).reg 0 (by rw [norm_zero]; positivity)).differentiableAt
  have z := (an.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
    (ray (mask (T.S a) Y)) (zero_smul _ _).symm
  have w : (fun t : ℝ => T.f a (t • Y)) = T.f a ∘ (fun t : ℝ => t • mask (T.S a) Y) := by
    funext t
    apply T.dep
    intro i hi
    simp only [Pi.smul_apply,support,if_pos hi]
  rw [w]
  exact z

lemma total_ray (hr : 0 < r) (T : Input ι α r) (Y : Vec ι) :
    HasDerivAt (fun t : ℝ => sumAt T (t • Y)) (field (grad T 0) Y) 0 := by
  rw [Source.grad,Source.duality,Source.collect,_root_.sum_apply]
  exact HasDerivAt.fun_sum fun a _ => entry_ray hr T Y a

lemma linear_ray (p Y : Vec ι) :
    HasDerivAt (fun t : ℝ => field p (t • Y)) (field p Y) 0 := by
  have eq : (fun t : ℝ => field p (t • Y)) = (fun t : ℝ => t • field p Y) := by
    funext t
    simp only [field,Cut.dot,Pi.smul_apply,smul_sum,mul_smul_comm]
  rw [eq]
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const (field p Y)

theorem exponent (hr : 0 < r) (T : Input ι α r) (p Y : Vec ι) (c : ℂ) :
    HasDerivAt (fun t : ℝ => c + field p (t • Y) + sumAt T (t • Y))
      (field (p + grad T 0) Y) 0 := by
  rw [field_add]
  exact ((linear_ray p Y).const_add c).add (total_ray hr T Y)

#print axioms exponent

end Still

end YMCS.Level.PureGuard
