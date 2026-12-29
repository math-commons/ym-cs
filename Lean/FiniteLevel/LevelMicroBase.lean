import LevelMicroCeiling
/-!
# Converting the determinant estimates to bounds for the actual starting law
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
lemma read (U : Field M) (k : ℕ) (β : ℝ) (active : U ∈ Noise.region M S) :
    cappedWeight S (Laws.start M β k) U =
      ‖determinant k U‖ * exp (-(β*energy U)) := by
  rw [cappedWeight,Set.indicator_of_mem active]
  simp only [Laws.start,Torus.density,norm_mul,Complex.norm_real,Torus.gauge,
    Real.norm_of_nonneg (exp_pos _).le,mul_comm]

lemma one (M : Shape) (k : ℕ) (β : ℝ) (hs : 0 < S) :
    cappedWeight S (Laws.start M β k) 1 = ‖determinant k (1:Field M)‖ := by
  rw [read _ _ _ (vacuum_in _ hs.le),← Torus.gauge,WilsonBall.gauge_one,mul_one]

theorem inside (hs : 0 < S) (hb : 0 < β) (high : 16 ≤ S*β) (price₁ : 49 ≤ C₀)
    (sm : ∀ e, defect (U e) ≤ β⁻¹)
    (p : ‖determinant k (1:Field M)‖ ≤ ‖determinant k U‖ * exp (Forest.count M)) :
    cappedWeight S (Laws.start M β k) 1 * exp (-(C₀ * Forest.count M)) ≤
      cappedWeight S (Laws.start M β k) U := by
  have cover : U ∈ Noise.region M S := fun x i j =>
    le_of_mul_le_mul_left ((WilsonBall.face_price hb sm x i j).trans
      (high.trans_eq (mul_comm _ _))) hb
  rw [one _ _ _ hs,read U _ _ cover]
  refine (mul_le_mul_of_nonneg_right p (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_le_exp]
  linarith only [energy_price hb sm,mul_le_mul_of_nonneg_right price₁ (Forest.count_pos M).le]

#print axioms inside

end Micro

end YMCS.Level.PureGuard
