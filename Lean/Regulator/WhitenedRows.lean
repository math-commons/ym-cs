import SignedRoot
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

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {s z : ℝ} (hs : 0 ≤ s) (rate : s ≤ r*(1/l.val))
  (root : Moment (anchor l M) (HighForm.root W.symm) r D)
  (hz : 0 ≤ z) (room : 3*D*z ≤ 1/2)

abbrev mix (l : ℕ+) (M : Shape) := TwoFields.mark (TwoFields.corners l M)

include root hz rate
theorem white_bound (i : Free l M) (a : Axis) :
    cost (w (markAt l M) hs {locate i.val.1}) (whitened W z i a) ≤ 3 * D * z := by
  rw [whitened]
  refine (sumCost _ _ _).trans ?_
  refine (sum_le_sum (g := fun _ => z * D) fun k _ => ?_).trans_eq ?_
  · refine (sumCost _ _ _).trans ((sum_le_sum (g := fun j =>
        z * (Real.exp (r * dist (loc (i,a)) (loc (j,k))) * |root_entry W (i,a) (j,k)|))
      fun j _ => ?_).trans ?_)
    · rw [letter_cost hs,abs_mul,abs_of_nonneg hz,mul_left_comm]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ?_) (abs_nonneg _)) hz
      unfold loc anchor scaledSite
      rw [YMCS.Ward.Path.scaled (by positivity),← mul_assoc]
      exact mul_le_mul_of_nonneg_right rate dist_nonneg
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (signed_root W root (i,a) k) hz
  · simp [Axis]
    ring

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
