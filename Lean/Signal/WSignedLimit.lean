import WSignedScaled
/-! Nested small-period and refinement thresholds for the complete marked error. -/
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

def refinements := (𝓝[>] (0:ℝ)).curry (atTop : Filter ℕ)

lemma period_limit : Tendsto Prod.fst refinements (𝓝 (0:ℝ)) := by
  intro U h
  show ∀ᶠ v in refinements, v.1 ∈ U
  exact eventually_curry_iff.mpr ((eventually_nhdsWithin_of_eventually_nhds
    (show ∀ᶠ x in 𝓝 (0:ℝ), x ∈ U from h)).mono fun _ g => Eventually.of_forall fun _ => g)

lemma depth_limit : Tendsto Prod.snd refinements atTop := by
  intro U h
  show ∀ᶠ v in refinements, v.2 ∈ U
  exact eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

lemma sum_layers (g : 2 ≤ l.val) :
    Tendsto (fun n : ℕ => (n:ℝ) / (l.val:ℝ)^n) atTop (𝓝 0) := by
  have z := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity)
    (inv_lt_one_of_one_lt₀ (show 1 < (l.val:ℝ) by exact_mod_cast (show 1 < l.val from g)))
  simpa only [pow_one,div_eq_mul_inv,inv_pow] using z

lemma side_scale (g : 2 ≤ l.val) (p : 0 < h) (u : 0 < α) :
    Tendsto (fun n => (side l h (10*α) n:ℝ) / (l.val:ℝ)^n)
      atTop (𝓝 (10*α*h)) := by
  refine ((ratio_limit g p (show 0 < 10*α by positivity)).mul_const (h:ℝ)).congr' ?_
  exact Eventually.of_forall fun n => by simp only [sideRatio];field_simp

lemma fee_limit (g : 2 ≤ l.val) (p : 0 < h) (u : 0 < α) (C : ℝ) :
    Tendsto (fun v : ℝ × ℕ => fee (side l h (10*α) v.2) v.2 d s δ w
      (10*h/v.1*l.val^v.2) (10*h/v.1) b σ C) refinements
      (𝓝 (residue w b d l (10*α*h) C)) := by
  have a := (side_scale g p u).comp depth_limit
  have i := (sum_layers g).comp depth_limit
  have r : Tendsto (fun v : ℝ × ℕ => (10*(h:ℝ)/v.1)⁻¹) refinements (𝓝 0) := by
    simpa only [inv_div, zero_div] using period_limit.div_const (10*(h:ℝ))
  let f := fun y : ℝ × ℝ × ℝ => scaled s δ w b σ d y.1 y.2.1 y.2.2 C
  have t : Continuous f := by
    unfold f scaled halo Rod.externalPrice Rod.priceTwo
    fun_prop
  rw [← scaled_zero s δ w b σ d]
  refine (t.continuousAt.tendsto.comp (a.prodMk_nhds (r.prodMk_nhds i))).congr' ?_
  filter_upwards [depth_limit.eventually (eventually_gt_atTop 0)] with v hv
  exact (fee_scaled s δ w b σ d hv).symm

#print axioms fee_limit

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
