import ChartReadback
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

variable (c : ScoreRows.Chart B hr σ b t X) (pos : 0 < σ*b) (tp : 0 < t)

lemma divide_unit {a : Space M} (p : 0 < b*t) (h : ‖a‖ < b*t) (i) :
    |divide (b*t) a i| ≤ 1 :=
  (norm_le_pi_norm _ i).trans (divide_small p h).le

include c pos tp
theorem solves {a : Space M} (h : ‖a‖ < σ*b*t) :
    grad l M β τ A (a,continued X (σ*b) t a) = 0 := by
  have p := mul_pos pos tp
  have d := out_solves c _ (divide_unit p h)
  rw [pair_right p] at d
  exact d

theorem bounded {a : Space M} (h : ‖a‖ < σ*b*t) (i) (j) :
    |continued X (σ*b) t a i j| ≤ (σ*b)/2 := by
  change |σ*b*out X _ (i,j)| ≤ _
  rw [abs_mul,abs_of_pos pos,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (out_bound c _
    (divide_unit (mul_pos pos tp) h) _) pos.le

theorem unique {a : Space M} (h : ‖a‖ < σ*b*t) {z : Space2 l M}
    (g : ∀ i j, |z i j| ≤ (σ*b)/2)
    (e : grad l M β τ A (a,z) = 0) : z = continued X (σ*b) t a := by
  let x := fun i : Slot l M => (σ*b)⁻¹ * z i.1 i.2
  have u (i) : |x i| ≤ 1/2 := by
    unfold x
    rw [abs_mul,abs_inv,abs_of_pos pos,inv_mul_le_iff₀ pos]
    simpa only [mul_one_div] using g i.1 i.2
  have y : (σ*b) • vector x = z := by
    ext i j
    exact mul_inv_cancel_left₀ pos.ne' _
  have p := mul_pos pos tp
  have b₀ := divide_unit p h
  have m : x = out X (divide (σ*b*t) a) := by
    rw [out_eq _ b₀]
    exact (c.solves _ b₀).2 x u (by rw [pair_right p,y,e])
  rw [m] at y
  exact y.symm

end
end YMCS.Torus.Vacuum.Slice.Continuation
