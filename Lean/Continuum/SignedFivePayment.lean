import SignedFiveKeep
import CloverShellInteriorLog
/-! A logarithmic face radius absorbs every prescribed inverse power of the spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {C c D l : ℝ}

lemma radius_large (p : 0 < l) (d : 0 < c) (C : ℝ) :
    ∀ᶠ β : ℝ in atTop, C * Real.log β ≤ β * (c * MarkFlow.radius (β / l)) / 16 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max (2*|Real.log l|) (64*C/(l*c))))] with β b h
  obtain ⟨x,y⟩ := max_le_iff.mp (show _ ≤ Real.log β from h)
  have g : 0 ≤ Real.log β := by linarith [abs_nonneg (Real.log l)]
  have t : Real.log β / 2 ≤ Real.log (β / l) := by
    rw [Real.log_div b.ne' p.ne']
    linarith [le_abs_self (Real.log l)]
  have q := pow_le_pow_left₀ (div_nonneg g (by norm_num)) t 2
  have m := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < l*c)).mp y) g
  rw [MarkFlow.radius,show β * (c * (Real.log (β/l)^2/(β/l))) / 16 =
    l*c*Real.log (β/l)^2/16 by field_simp]
  linarith only [m,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ l*c)]

lemma absorb_power (C D : ℝ) (p : 0 < l) (d : 0 < c) (a : 0 ≤ C) (j : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ (r : ℕ), ((r:ℝ)+1)^3 ≤ D*Real.log β →
      ∀ v : ℝ, c * MarkFlow.radius (β/l) ≤ v →
      Real.exp (C*((r:ℝ)+1)^3 - β*v/16) ≤ (4/β)^j := by
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large p d (C*D+j)] with β b h r x v z
  have e : C*((r:ℝ)+1)^3 - β*v/16 ≤ -((j:ℝ) * Real.log β) := by
    linarith only [h,mul_le_mul_of_nonneg_left x a,mul_le_mul_of_nonneg_left z b.le]
  refine (Real.exp_le_exp.mpr e).trans ?_
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log b,← inv_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) b.le) _

end YMCS.Marked.Shell.LocalPhase
end
