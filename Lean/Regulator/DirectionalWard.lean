import WardInfinitesimal
import ThirdProduct
/-! Each gradient insertion trades the top derivative for lower degrees,
also at nonzero integration depth. -/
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

open YMCS.Variation Continuation
namespace Infinitesimal
open Assembly.Smoothing
variable {q : Site N → Axis → ℝ} {x : Vars N} (i : AngleSlot N)

variable (h : Solved τ N β C F) (q : Site N → Axis → ℝ)
include h

theorem cubic (a b : Vars N) :
    D₃ (value β F) 0 a b (gradient q) =
      -(D₂ (value β F) 0 a (D₁ (generator q) 0 b) +
        D₂ (value β F) 0 b (D₁ (generator q) 0 a)) := by
  have t := apply₂ (reg (analytic h)) (smooth_field q) a b
  rw [(same₂ (ward h q)).self_of_nhds,base,vacuum_slope h] at t
  have k : D₂ (fun _ : Vars N => (0:ℝ)) 0 a b = 0 := by simp [D₂,D₁]
  rw [k,_root_.zero_apply,zero_add] at t
  apply eq_neg_of_add_eq_zero_right
  rw [add_assoc]
  exact t.symm

set_option maxHeartbeats 480000 in
theorem quartic (a b c : Vars N) :
    D₄ (value β F) 0 a b c (gradient q) =
      -((D₂ (value β F) 0 a (D₂ (generator q) 0 b c) +
        (D₂ (value β F) 0 b (D₂ (generator q) 0 a c) +
         D₃ (value β F) 0 a b (D₁ (generator q) 0 c))) +
        (D₂ (value β F) 0 c (D₂ (generator q) 0 a b) +
         D₃ (value β F) 0 a c (D₁ (generator q) 0 b) +
         D₃ (value β F) 0 b c (D₁ (generator q) 0 a))) := by
  have t := apply₃ (reg (analytic h)) (smooth_field q) a b c
  rw [(same₃ (ward h q)).self_of_nhds,base,vacuum_slope h] at t
  have k : D₃ (fun _ : Vars N => (0:ℝ)) 0 a b c = 0 := by simp [D₃,D₂,D₁]
  rw [k,_root_.zero_apply,zero_add] at t
  apply eq_neg_of_add_eq_zero_right
  simp only [add_assoc] at t ⊢
  exact t.symm

end Infinitesimal

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
