import GroupedCost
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

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Angular

theorem cap_recipe (h : 0 < ρ) (u : 0 < y) : ∃ b, 0 < b ∧ b ≤ y ∧ ∃ T, Recipe ρ b T := by
  obtain ⟨ε,p,d⟩ := Metric.eventually_nhds_iff.mp (link_regular.2.2.eventually angle_put)
  have g : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b ∧ b < ε ∧ b ≤ y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u)]
      with b hb t s using ⟨hb,t,le_of_lt s⟩
  obtain ⟨b,⟨a,e,le⟩,f⟩ := (g.and (eventually_all.mpr (parameter_cube ρ))).exists
  choose T c t using f
  have u : 0 < b := a
  refine ⟨b,u,le,T,c,fun v hv k => t k v hv,?_⟩
  intro v hv
  have z : ρ • parameter ρ (b • v) = angle (link (b • v)) := by
    funext i; rw [Pi.smul_apply,smul_eq_mul,parameter,mul_div_cancel₀ _ h.ne']
  rw [z]
  apply d
  have n : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simpa using hv i)
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos u]
  exact lt_of_le_of_lt (mul_le_of_le_one_right u.le n) e




end
end YMCS.Torus.Vacuum.Slice.Continuation
