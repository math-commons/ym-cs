import GibbsComparison
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}


variable {f g : E → ℝ} {s : ℝ}

lemma ball_pos (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R) (c : Continuous f) :
    0 < ballZ μ R f := by
  letI := prob μ r
  have y := (single μ R).pos c
  rw [raw] at y
  have z : 0 < Z μ R := Triple.positive μ r
  simpa using (lt_div_iff₀ z).mp y

lemma avg_ball (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R) (c : Continuous f) (g : E → ℝ) :
    avg (law μ R) f g * ballZ μ R f =
      ∫ x in closedBall (0:E) R, g x*radial f x ∂μ := by
  rw [avg,Conditioned.eval,raw]
  have z : 0 < Z μ R := Triple.positive μ r
  have p := ball_pos μ r c
  simp only [mul_assoc,Triple.g,← exp_add,neg_div,← sub_eq_add_neg,radial]
  field_simp
  simp_rw [mul_comm (2:ℝ)]

theorem keep (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < s) (w : s ≤ R)
    (c : Continuous f) (e : Continuous g) (a : ∀ x ∈ closedBall (0:E) R, 0 ≤ g x) :
    avg (law μ s) f g * ballZ μ s f ≤ avg (law μ R) f g * ballZ μ R f := by
  rw [avg_ball μ r c,avg_ball μ (r.trans_le w) c]
  letI := FiniteDimensional.proper ℝ E
  have d : Continuous (fun x => g x*radial f x) := by unfold radial; fun_prop
  apply setIntegral_mono_set (d.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact mul_nonneg (a x hx) (exp_pos _).le
  exact Filter.Eventually.of_forall fun _ e => closedBall_subset_closedBall w e

end YMCS.Gibbs
end
