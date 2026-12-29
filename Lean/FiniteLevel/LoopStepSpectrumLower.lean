import LoopStepSpectrumCost
/-!
# A nonzero contact coefficient excludes the threshold weight by dominated convergence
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

variable {x a s : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ}

theorem small_integrable (p : 0 < a) (q : a ≤ 1) (r : s ≤ a)
    (b : ∀ z, 1 ≤ y z)
    (v : ∀ n, AEStronglyMeasurable (fun z => damping a (step n) (y z)) μ)
    (u : Integrable (fun z => (y z)^(-s)) μ) :
    Tendsto (fun n => ∫ z, damping a (step n) (y z) ∂μ) atTop (𝓝 0) := by
  have bound (n : ℕ) (z : Ω) : ‖damping a (step n) (y z)‖ ≤ y z ^ (-s) := by
    have nn : 0 ≤ damping a (step n) (y z) :=
      mul_nonneg (rpow_nonneg (step_pos n).le _) (exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg nn]
    exact expense (b z) (step_pos n).le p.le q r
  simpa using tendsto_integral_of_dominated_convergence (f:=fun _ => (0:ℝ))
    _ v u (fun n => Eventually.of_forall (bound n))
    (Eventually.of_forall fun z => cooled p (y z))

theorem necessary {c : ℝ} (p : 0 < a) (q : a ≤ 1) (c₀ : c ≠ 0) (b : ∀ z, 1 ≤ y z)
    (v : ∀ n, AEStronglyMeasurable (fun z => damping a (step n) (y z)) μ)
    (mass : Tendsto (fun n => ∫ z, damping a (step n) (y z) ∂μ) atTop (𝓝 c))
    (u : Integrable (fun z => (y z)^(-s)) μ) : a < s := by
  by_contra! h
  exact c₀ (tendsto_nhds_unique mass (small_integrable p q h b v u))

end Spectral
end Step

#print axioms Step.Spectral.small_integrable
#print axioms Step.Spectral.necessary

end YMCS.Torus.WilsonLoop.Time
