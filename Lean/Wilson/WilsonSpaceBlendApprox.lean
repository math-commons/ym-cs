import WilsonSpaceBlendDates
/-!
# A general L² transfer lemma with only eventual domination
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked



variable {α : Type} [MeasurableSpace α] {μ : Measure α} {D : α → ℝ}
    {B : ℕ → α → ℂ} {K : α → ℂ}


structure Approx (μ : Measure α) (D : α → ℝ) (B : ℕ → α → ℂ) (K : α → ℂ) : Prop where
  int : Integrable D μ
  meas : ∀ i, AEStronglyMeasurable (B i) μ
  bound : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, ‖B i x‖^2 ≤ D x
  tends : ∀ᵐ x ∂μ, Tendsto (fun i => B i x) atTop (𝓝 (K x))

variable (h : Approx μ D B K)
include h

lemma Approx.dom : ∀ᵐ x ∂μ, ‖K x‖^2 ≤ D x := by
  obtain ⟨i,g⟩ := eventually_atTop.mp h.bound
  have e : ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ _ : i ≤ j, ‖B j x‖^2 ≤ D x :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (g j)
  filter_upwards [e,h.tends] with x y z
  exact le_of_tendsto (z.norm.pow 2) ((eventually_ge_atTop i).mono y)

lemma Approx.mem : MemLp K 2 μ := by
  have m := aestronglyMeasurable_of_tendsto_ae atTop h.meas h.tends
  rw [memLp_two_iff_integrable_sq_norm m]
  apply h.int.mono' (m.norm.pow 2)
  filter_upwards [h.dom] with x hx
  rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

lemma Approx.eventual : ∀ᶠ i in atTop, MemLp (B i) 2 μ := by
  filter_upwards [h.bound] with i d
  rw [memLp_two_iff_integrable_sq_norm (h.meas i)]
  apply h.int.mono' ((h.meas i).norm.pow 2)
  filter_upwards [d] with x hx
  rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem Approx.strong :
    Tendsto (fun i => ∫ x, ‖B i x - K x‖^2 ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero (μ:=μ) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall (fun i => ((h.meas i).sub h.mem.1).norm.pow 2))
    ?_ (h.int.const_mul 4) ?_
  · filter_upwards [h.bound] with i e
    filter_upwards [e,h.dom] with x a z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith only [a,z,sq_nonneg (‖B i x‖ - ‖K x‖)]
  filter_upwards [h.tends] with x e
  simpa using ((e.sub_const (K x)).norm.pow 2)

#print axioms Approx.mem
#print axioms Approx.eventual
#print axioms Approx.strong
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
