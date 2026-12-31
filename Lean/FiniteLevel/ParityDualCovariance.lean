import JetGaussian
/-!
# Passing limits of bounded complex marks through a covariance
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Curvature.Jet
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℝ → Ω → ℂ} {x y : Ω → ℂ}

structure MarkLimit (μ : Measure Ω) (f : ℝ → Ω → ℂ) (x : Ω → ℂ) : Prop where
  measurable : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (f t) μ
  bounded : ∃ C : ℝ, ∀ᶠ t in 𝓝 0, ∀ᵐ ω ∂μ, ‖f t ω‖ ≤ C
  converges : ∀ᵐ ω ∂μ, Tendsto (fun t => f t ω) (𝓝 0) (𝓝 (x ω))

namespace MarkLimit
theorem product (a : MarkLimit μ f x) (b : MarkLimit μ g y) :
    MarkLimit μ (fun t ω => f t ω * g t ω) (fun ω => x ω * y ω) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [a.measurable,b.measurable] with t u v using u.mul v
  · obtain ⟨C,c⟩ := a.bounded
    obtain ⟨D,d⟩ := b.bounded
    refine ⟨C*D,?_⟩
    filter_upwards [c,d] with t u v
    filter_upwards [u,v] with ω p q
    exact (norm_mul_le _ _).trans (mul_le_mul p q (norm_nonneg _) ((norm_nonneg _).trans p))
  filter_upwards [a.converges,b.converges] with ω u v using u.mul v

variable [IsFiniteMeasure μ]

theorem mean (a : MarkLimit μ f x) :
    Tendsto (fun t => ∫ ω, f t ω ∂μ) (𝓝 0) (𝓝 (∫ ω, x ω ∂μ)) := by
  obtain ⟨C,c⟩ := a.bounded
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    a.measurable c (integrable_const _) a.converges

theorem cov (a : MarkLimit μ f x) (b : MarkLimit μ g y) :
    Tendsto (fun t => covariance μ (f t) (g t)) (𝓝 0) (𝓝 (covariance μ x y)) :=
  (a.product b).mean.sub (a.mean.mul b.mean)
end MarkLimit

lemma covariance_scale (μ : Measure Ω) (x y : Ω → ℂ) (a b : ℂ) :
    covariance μ (fun ω => a * x ω) (fun ω => b * y ω) = a*b*covariance μ x y := by
  have e (ω : Ω) : a*x ω * (b*y ω) = a*b*(x ω*y ω) := by ring
  simp only [covariance,e,integral_const_mul]
  ring

#print axioms MarkLimit.cov
#print axioms covariance_scale
end YMCS.Curvature.Jet
end
