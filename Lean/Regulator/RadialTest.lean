import ComplexAxis
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

open Colour YMCS.Ward.Link
open scoped Matrix.Norms.Operator

lemma get_move (x : Triple) (h : ‖x‖ = 1) (s : ℝ) :
    get (Colour.move (s • x)) = Real.tan s • (x.ofLp) := by
  have e : (Colour.move (s • x)).val = Real.cos s • (1:Block) + Real.sin s • lie x := by
    change NormedSpace.exp (lie (s • x)) = _
    rw [Colour.times,lift_exp _ (imaginary x h)]
  funext i
  rw [Angular.get,e,Pi.smul_apply,smul_eq_mul,Real.tan_eq_sin_div_cos]
  fin_cases i <;> simp [lie,algebra,Vacuum.color,Complex.real_smul,one_apply,-Complex.ofReal_cos,-Complex.ofReal_sin,
    show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide] <;> ring

def length (z : Angular.R) := ‖WithLp.toLp 2 z‖

theorem rad_right (z : Angular.R) :
    Angular.test (rad (length z) • z) = z := by
  by_cases w : length z = 0
  · have p : z = 0 := by simpa [length] using w
    rw [p,smul_zero,Angular.test_zero]
  let x := WithLp.toLp 2 z
  have h : ‖(length z)⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
      (lt_of_le_of_ne (show 0 ≤ length z from norm_nonneg x) (Ne.symm w)))]
    exact inv_mul_cancel₀ w
  have d : WithLp.toLp 2 (rad (length z) • z) =
      Real.arctan (length z) • ((length z)⁻¹ • x) := by
    rw [rad,if_neg w,div_eq_mul_inv,smul_smul]
    rfl
  rw [Angular.test,put,d,get_move _ h,Real.tan_arctan]
  exact congrArg WithLp.ofLp (smul_inv_smul₀ w x)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
