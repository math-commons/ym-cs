import LoopStepSpectrumDyadic
/-!
# Summing spectral integrals from a scaled Laplace limit
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Spectral
open Real

variable {a s : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ}

lemma positive_tsum {F : ℕ → Ω → ℝ} (u : ∀ n, Integrable (F n) μ)
    (v : ∀ n z, 0 ≤ F n z) (w : Summable (fun n => ∫ z, F n z ∂μ))
    {n : ℕ} (p : 0 < ∫ z, F n z ∂μ) :
    Integrable (fun z => ∑' i, F i z) μ := by
  have g : Summable fun i => ∫ z, ‖F i z‖ ∂μ := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (v _ _)] using w
  apply Integrable.of_integral_ne_zero
  rw [← integral_tsum_of_summable_integral_norm u g]
  exact (p.trans_le (w.le_tsum n (fun i _ => integral_nonneg (v i)))).ne'

lemma comparison {c : ℝ} (pl : a < s)
    (t : Tendsto (fun n => ∫ z, damping a (step n) (y z) ∂μ) atTop (𝓝 c)) :
    Summable (fun n => ∫ z, damping s (step n) (y z) ∂μ) := by
  obtain ⟨C,hC⟩ := t.bddAbove_range
  refine Summable.of_nonneg_of_le
    (fun i => integral_nonneg (fun z => (damp_pos s (y z) i).le))
    (fun i => ?_) ((step_series (sub_pos.mpr pl)).mul_right C)
  simp_rw [splitting s a,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self i))
    (rpow_nonneg (step_pos _).le _)

end Spectral
end Step

#print axioms Step.Spectral.positive_tsum
#print axioms Step.Spectral.comparison

end YMCS.Torus.WilsonLoop.Time
