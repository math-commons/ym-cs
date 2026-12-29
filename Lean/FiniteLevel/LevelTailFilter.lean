import LevelTailCubic
/-!
# A two-scale cancellation that kills linear and quadratic terms exactly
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
def factor (t : ℝ) (n : ℕ) :=
  t^2 - (2-t)*t^n + 4*(1-t)*(t/2)^n

lemma first_zero (t : ℝ) : factor t 1 = 0 := by unfold factor; ring
lemma second_zero (t : ℝ) : factor t 2 = 0 := by unfold factor; ring

theorem factor_bound (h : 0 < t) (sm : t ≤ 1) (n : ℕ) (high : 3 ≤ n) :
    |factor t n| ≤ 7*t^2 := by
  have e := pow_le_pow_of_le_one h.le sm (show 2 ≤ n by omega)
  have a := pow_le_pow_left₀ (by positivity : 0 ≤ t/2) (half_le_self h.le) n
  have b : 0 ≤ 1-t := by linarith
  have p : 0 ≤ 2-t := by linarith
  have m := mul_le_mul (show 2-t ≤ 2 by linarith) e (by positivity) (by norm_num)
  have y := mul_le_mul (show 4*(1-t) ≤ 4 by linarith) (a.trans e) (by positivity) (by norm_num)
  unfold factor
  apply abs_le.mpr
  constructor
  · linarith only [m,show 0 ≤ 4*(1-t)*(t/2)^n by positivity,sq_nonneg t]
  linarith only [y,show 0 ≤ (2-t)*t^n by positivity,sq_nonneg t]

def comb (t : ℝ) (f : ℝ → ℂ) :=
  (t^2:ℝ) • f 1 - (2-t) • f t + (4*(1-t)) • f (t/2)

def stretch (u : Config M) (s : ℝ) : Config M := fun i => (s:ℂ)*u i

lemma mono_scale (T : OutputSeries M) (m : AngleSlot M →₀ ℕ) (u : Config M) (s : ℝ) :
    Hol.mon T m (stretch u s) = (s^(slots m).card:ℝ) • Hol.mon T m u := by
  simp only [Hol.mon,stretch,prod_mul_distrib,prod_const,Complex.real_smul,Complex.ofReal_pow]
  ring

#print axioms factor_bound
#print axioms mono_scale

end Higher

end YMCS.Level.PureGuard
