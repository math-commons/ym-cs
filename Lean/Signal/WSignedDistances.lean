import WSignedCap
/-! Two scales of separation in the exchange bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Profile
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

variable {ρ : ℝ}

lemma resolved (t : 0 ≤ B) (e : 0 < z) (u : 0 < α) (y : α*z ≤ ρ) (v : j < N)
    (g : cutoff ρ α z ^2*N ≤ (j:ℝ)) :
    B*α*z*(1+Real.log (zoom N j)) ≤ 3*B*ρ := by
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (zoom_log v g) 1)
    (show 0 ≤ B*α*z by positivity)).trans ?_
  calc
    _ = B*(α*z+2*ρ) := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left y t]

lemma far (t : 0 ≤ B) (v : j < N) (s : N ≤ 8*(j+1)) :
    B * (1+Real.log (zoom N j)) ≤ B * (1+Real.log 8) := by
  have e : zoom N j ≤ 8 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast s)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le (zoom_one v)) e)) t

lemma limit_small {x : ℝ} (u : 0 < x) :
    Tendsto (fun z : ℝ => Real.exp (-x/z)) (𝓝[>] 0) (𝓝 0) := by
  have e := tendsto_inv_nhdsGT_zero.const_mul_atTop u
  simpa [Function.comp_def,div_eq_mul_inv] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp e)

lemma cutoff_limit (p : 0 < ρ) (u : 0 < α) :
    Tendsto (cutoff ρ α) (𝓝[>] 0) (𝓝 0) := by
  unfold cutoff
  simpa only [neg_div,div_mul_eq_div_div] using
    limit_small (div_pos p u)

lemma coupling_grows (p : 0 < h) :
    Tendsto (fun z : ℝ => 10*(h:ℝ)/z) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop
    (show (0:ℝ) < 10*h by positivity)

#print axioms resolved
#print axioms far
#print axioms cutoff_limit

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
