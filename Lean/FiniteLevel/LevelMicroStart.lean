import LevelMicroBase
/-!
# A uniform link comparison for every fixed microscopic level
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
open ScoreRows.Propagation.VacuumDensity
variable {N : ℕ} [NeZero N] {z : ZMod N}
variable {C₀ q S b₀ : ℝ}
theorem outside (hs : 0 < S) (hb : 0 < β) (price₁ : 49 ≤ C₀)
    (limit : q ≤ 1/2) (high : 2*b₀ ≤ β)
    (nz : cappedWeight S (Laws.start M β k) U ≠ 0)
    (p : ‖determinant k U‖ ≤ ‖determinant k (1:Field M)‖ *
      exp (4*Forest.count M + b₀ * energy U)) :
    cappedWeight S (Laws.start M β k) U ≤
      cappedWeight S (Laws.start M β k) 1 * exp (C₀ * Forest.count M) * Torus.gauge (q*β) U := by
  have cover : U ∈ Noise.region M S :=
    by_contra fun bad => nz (Set.indicator_of_notMem bad _)
  rw [one _ _ _ hs,read U _ _ cover]
  refine (mul_le_mul_of_nonneg_right p (exp_pos _).le).trans ?_
  rw [Torus.gauge,mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_le_exp]
  have y : b₀ + q*β ≤ β := by linarith only [high,mul_le_mul_of_nonneg_right limit hb.le]
  linarith only [mul_le_mul_of_nonneg_right y (energy_nonneg U),
    mul_le_mul_of_nonneg_right (show 4 ≤ C₀ by linarith) (Forest.count_pos M).le]

theorem link_start (k : ℕ) (hs : 0 < S) (price₁ : 49 ≤ C₀) (limit : q ≤ 1/2) :
    ∃ N, ∀ᶠ β : ℝ in atTop, ∀ {M : Shape}, Tall N M →
      Forest.LinkBall (cappedWeight S (Laws.start M β k)) β C₀ q := by
  obtain ⟨N,B,h⟩ := det_roof k
  refine ⟨N,?_⟩
  filter_upwards [eventual_det k,eventually_ge_atTop (2*B),
    eventually_gt_atTop 0,eventually_ge_atTop (16/S)] with β small high hb cap M wide
  exact ⟨fun _ sm => inside hs hb ((div_le_iff₀' hs).mp cap) price₁ sm (small sm),
    fun U nz => outside hs hb price₁ limit high nz (h wide U)⟩

#print axioms outside
#print axioms link_start

end Micro

end YMCS.Level.PureGuard
