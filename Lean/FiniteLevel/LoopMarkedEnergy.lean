import LoopMarkedSubgradient

/-!
# Exact finite-radius Gaussian loss by tangency at unit dilation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric Real
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Conditioned
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)

lemma contact {f : ℝ → ℝ} (c : Continuous f) (h : ∀ a, 0 < a → (1-a) * f a ≤ 0) :
    f 1 = 0 := by
  have p : ∀ᶠ a : ℝ in 𝓝 1, 0 < a := lt_mem_nhds zero_lt_one
  apply le_antisymm
  · refine le_of_tendsto ((c.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio 1))) ?_
    filter_upwards [self_mem_nhdsWithin,p.filter_mono nhdsWithin_le_nhds] with a t u
    exact nonpos_of_mul_nonpos_right (h _ u) (sub_pos.mpr t)
  refine ge_of_tendsto ((c.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 1))) ?_
  filter_upwards [self_mem_nhdsWithin,p.filter_mono nhdsWithin_le_nhds] with a t u
  have d : a - 1 > 0 := sub_pos.mpr t
  exact nonneg_of_mul_nonneg_right (show 0 ≤ (a-1)*f a by linarith [h _ u]) d

include dim hr in
theorem identity :
    energy μ r = 3*(YMCS.Conditioned.Z μ r - boundary μ r) := by
  have h := contact
    (f:=fun a => a^3 * (1+a) * energy μ r -
      2*(1+a+a^2)*(YMCS.Conditioned.Z μ r - boundary μ r))
    (by fun_prop) (fun _ ha => subgradient μ dim hr ha)
  linarith only [h]

def variance (r : ℝ) := 1 - boundary μ r / YMCS.Conditioned.Z μ r

include dim hr in
theorem total_variance :
    (∫ x, ‖x‖^2 ∂YMCS.Conditioned.law μ r) = 3 * variance μ r := by
  have p : 0 < YMCS.Conditioned.Z μ r := YMCS.Triple.positive μ hr
  rw [YMCS.Conditioned.eval,← energy,identity μ dim hr,variance]
  field_simp

#print axioms contact
#print axioms identity
#print axioms total_variance
end YMCS.Torus.WilsonLoop.Marked.Ball
