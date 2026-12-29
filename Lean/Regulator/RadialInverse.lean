import RadialTest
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

theorem local_rad : ∀ᶠ z in 𝓝 (0:Angular.R), Angular.undo z = rad (length z) • z := by
  have g : Tendsto length (𝓝 0) (𝓝 0) := by
    have a : Continuous length := by unfold length; fun_prop
    simpa [length] using a.tendsto 0
  have b : Tendsto (fun z => rad (length z)) (𝓝 0) (𝓝 1) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := fun z => length z ^2) (fun _ => dist_nonneg) ?_ ?_)
    · intro x
      rw [Real.dist_eq]
      exact rad_bound _
    simpa using g.pow 2
  have c : Tendsto (fun z => rad (length z) • z) (𝓝 0) (𝓝 0) := by
    simpa using b.smul (tendsto_id (x := 𝓝 (0:Angular.R)))
  have p : ∀ᶠ z in 𝓝 (0:Angular.R), Angular.undo (Angular.test z) = z :=
    (Angular.analytic.hasStrictFDerivAt' Angular.linear (by simp)).eventually_left_inverse
  filter_upwards [c.eventually p] with z a
  rwa [rad_right] at a

theorem box_rad : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : Angular.R, Box z →
    Angular.undo (t • z) = rad (length (t • z)) • (t • z) := by
  obtain ⟨b,hb,e⟩ := Metric.mem_nhds_iff.mp local_rad
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with t a b z d
  have q : 0 < t := a
  apply e
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos q]
  exact lt_of_le_of_lt (mul_le_of_le_one_right q.le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun i => by simpa using d i)) b

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
