import SelectedStep
/-! Ordered derivatives of the normalized joint energy. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
open RootGauge Infinitesimal Assembly.Smoothing
variable {I J : Type} {R : ℝ}

lemma split_three (s : SelectedStep l τ) (a b c : JointPoint l s.M) :
    D₃ s.jointEnergy 0 a b c = (l.val:ℝ) *
      D₃ s.incoming 0 (fineInput l s.M a) (fineInput l s.M b) (fineInput l s.M c) +
      τ⁻¹ * ∑ e : Site s.M × Axis, D₃ (cost l e) 0 a b c := by
  have h := energy_derivative s.ok (p := 3) ![a,b,c]
  simp only [iteratedFDeriv_succ_apply_right] at h
  exact h

lemma split_four (s : SelectedStep l τ) (a b c d : JointPoint l s.M) :
    D₄ s.jointEnergy 0 a b c d = (l.val:ℝ) *
      D₄ s.incoming 0 (fineInput l s.M a) (fineInput l s.M b) (fineInput l s.M c) (fineInput l s.M d) +
      τ⁻¹ * ∑ e : Site s.M × Axis, D₄ (cost l e) 0 a b c d := by
  have h := energy_derivative s.ok (p := 4) ![a,b,c,d]
  simp only [iteratedFDeriv_succ_apply_right] at h
  exact h

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
