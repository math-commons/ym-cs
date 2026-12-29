import CloverShellStationStart
/-! The quantitative gauge still shrinks after paying for logarithmically long transport paths. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

lemma frame_gain :
    Tendsto (fun B => log B * √(√(2*radius B))) atTop (𝓝 0) := by
  have e := (isLittleO_log_rpow_rpow_atTop 6 (zero_lt_one : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have u : Tendsto (fun B => 2*(log B ^ 6/B)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,mul_zero] using e.const_mul 2
  have t := u.sqrt.sqrt
  rw [sqrt_zero,sqrt_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with B b
  have i := log_pos b
  have a : 2*(log B ^ 6/B) = (log B ^ 2)^2 * (2 * radius B) := by unfold radius; ring
  rw [a,sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq i.le]

end
end YMCS.Torus.Vacuum.Forest
