import LevelPureThreshold
/-!
# Pay volume and mismatch costs uniformly for shrinking thresholds
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}
open SiteCut (Place)

theorem root_log (C L : ℝ) (h : 0 < r) :
    ∀ᶠ β : ℝ in atTop, C + L*log β ≤ √β*r := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (affine C (2*L) h),
    eventually_gt_atTop (0:ℝ)] with β a v
  have e : log β = 2 * log (√β) := by
    nth_rw 1 [← Real.sq_sqrt v.le]
    rw [Real.log_pow,Nat.cast_ofNat]
  rw [e,← mul_assoc,mul_comm L]
  exact a

theorem root_space {C : ℝ} (hc : 0 < C) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, C*β^3 ≤ exp (√β*r/8) := by
  filter_upwards [root_log (log C) 3 (show 0 < r/8 by positivity),
    eventually_gt_atTop (0:ℝ)] with β h b
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [h]

def saving (β r : ℝ) := exp (-(√β*r/8))

theorem root_noise (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, ∀ M : Shape, (Fintype.card (Place M):ℝ) ≤ 648*β^3 →
      ∀ x, √β*r ≤ β*x →
      (Noise.law M β).real (failure M x) ≤ saving β r := by
  obtain ⟨D,d,u⟩ := uniform_noise
  filter_upwards [eventually_ge_atTop 1,root_space (show 0 < 648*D by positivity) hr]
    with β h z
  have b := zero_lt_one.trans_le h
  intro N a x f
  refine (spikes N x b.le).trans ?_
  rw [noiseCost,← count_link]
  have e : (Fintype.card (Site N × Axis):ℝ) * (normal (β/2)/normal β) ≤ exp (√β*r/8) := by
    refine (mul_le_mul a (u β h)
      (div_pos (normal_pos _) (normal_pos _)).le (by positivity)).trans ?_
    linarith only [z]
  refine (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans ?_
  rw [← exp_add,saving,Real.exp_le_exp]
  linarith only [f,mul_pos (sqrt_pos.mpr b) hr]

#print axioms root_log
#print axioms root_space
#print axioms root_noise

end YMCS.Level.PureGuard
