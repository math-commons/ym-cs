import GibbsRadial
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

open Conditioned

def Ratio (c a b : ℝ) : Prop := a ≤ exp c*b ∧ b ≤ exp c*a

lemma Ratio.logs {c a b : ℝ} (h : Ratio c a b) (p : 0 < a) (q : 0 < b) :
    |log a-log b| ≤ c := by
  have u := Real.log_le_log p h.1
  have v := Real.log_le_log q h.2
  rw [Real.log_mul (exp_pos _).ne' q.ne',Real.log_exp] at u
  rw [Real.log_mul (exp_pos _).ne' p.ne',Real.log_exp] at v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma raw (μ : Measure E) (s : ℝ) (f : E → ℝ) :
    part (law μ s) f = ballZ μ s f / Z μ s := by
  rw [part,Conditioned.eval]
  simp only [Triple.g,← exp_add,neg_div,← sub_eq_add_neg,ballZ,radial]

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma bare (μ : Measure E) (s : ℝ) :
    ballZ μ s (fun _ => 0) = Z μ s := by
  simp only [ballZ,radial,zero_sub,Z,Triple.g,neg_div]

theorem normalize (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {f : E → ℝ} (c : Continuous f) (b : Slow R f) {s : ℝ} (r : 0 < R)
    (l : R/2 ≤ s) (u : s ≤ R) :
    Ratio (128/R^2) (part (law μ R) f) (part (law μ s) f) := by
  have y := ball_mono μ (continuous_const (y := (0:ℝ))) u
  have v := shell μ dim (continuous_const (y := (0:ℝ))) (by
    intro x _ z _
    rw [sub_self,abs_zero]
    positivity) r l u
  rw [bare,bare] at y v
  have a : 0 < Z μ R := Triple.positive μ r
  have d : 0 < Z μ s := Triple.positive μ (by linarith)
  have k (z : ℝ) : 0 ≤ ballZ μ z f := integral_nonneg fun _ => (exp_pos _).le
  rw [raw,raw,Ratio,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ a d,div_le_div_iff₀ d a]
  constructor
  · exact mul_le_mul (shell μ dim c b r l u) y d.le (mul_nonneg (exp_pos _).le (k _))
  · exact (mul_le_mul (ball_mono μ c u) v a.le (k _)).trans_eq (by ring)

end YMCS.Gibbs
end
