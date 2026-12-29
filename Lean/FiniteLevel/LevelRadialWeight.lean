import LevelRadialRay
/-!
# Polynomial growth in a rooted gauge fits the analytic spatial budget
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
variable {T : OutputSeries M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
open YMCS.Peak.Lattice
variable {U V W Y : Field M} {C : Schur.Cov M} {A : Field M → ℝ} {G H : Dens M}
  {P : Plan l 1} {n : ℕ} {D : Field M → ℝ} {u v : Space M} {d : ℝ}
open YMCS.AnalyticHistory
open Slice.Continuation.Combined.Axial
def sizeCost (a y : ℝ) := ((300:ℝ)/y)^2 * ((8/a)^4 * exp (a/2))

lemma sizeCost_nn (a y : ℝ) : 0 ≤ sizeCost a y := by unfold sizeCost; positivity

lemma root_weight (ha : 0 < a) (ht : 0 ≤ t) :
    (1+t)^4 ≤ exp (a/2*t) * ((8/a)^4 * exp (a/2)) := by
  have e : 1+t ≤ 8/a * exp (a*(1+t)/8) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [Real.add_one_le_exp (a*(1+t)/8)]
  refine (pow_le_pow_left₀ (by positivity) e 4).trans_eq ?_
  rw [mul_pow,← exp_nat_mul,mul_left_comm (exp _) ((8/a)^4),← exp_add]
  congr 2; push_cast; ring

lemma scaled_point (hy : 0 < y) (u : Space M) (x : Site M) (i k : Axis) :
    ‖scaled y u ((x,i),k)‖ ≤ ‖colors u i x‖ / y := by
  change ‖((y⁻¹*u (x,i) k:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hy,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
    (PiLp.norm_apply_le (colors u i x) k)) (by positivity)

theorem window (p : RootChart U o r) (hr : 0 < r) (sm : r ≤ 1/300)
    (low : d ≤ 2*r^4) (m : Moved U W d) (ha : 0 < a) (hy : 0 < y) :
    WindowSize (scaled y (Vacuum.coord W)) o a (sizeCost a y*r^4) := by
  rintro ⟨⟨x,i⟩,k⟩
  obtain ⟨e,f⟩ := p.step hr (by linarith) low m (x,i)
  have c₀ : ‖colors (Vacuum.coord W) i x‖ ≤ 2 * op.d (W (x,i)) 1 := by
    rw [angleVec_at]
    exact angle_size (e.trans (by linarith))
  have z := (scaled_point hy (Vacuum.coord W) x i k).trans
    (div_le_div_of_nonneg_right (c₀.trans (mul_le_mul_of_nonneg_left f (by norm_num))) hy.le)
  refine (pow_le_pow_left₀ (norm_nonneg _) z 2).trans ?_
  unfold sizeCost
  change (2*(150*(1+dist (locate o) (locate x))^2*r^2)/y)^2 ≤
    exp (a/2*dist (locate o) (locate x))*_
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left (root_weight ha (dist_nonneg (x:=locate o) (y:=locate x)))
    (show 0 ≤ (300/y)^2*r^4 by positivity)) (le_of_eq ?_)) <;> ring

#print axioms root_weight
#print axioms window

end Higher

end YMCS.Level.PureGuard
