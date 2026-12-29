import CloverShellRotorBias
/-! Exact centering correction after reinstating an incident interaction. All densities can be complex. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

open ProbabilityTheory
variable [IsProbabilityMeasure μ] {W₁ : (ι → E) → ℂ}

variable {J : Finset ι → (ι → E) → ℂ}

omit [IsProbabilityMeasure μ] in
lemma bias_shift (a : Integrable W μ) (t : Local T q g) (c : Price μ A H K)
    (d₁ : ∀ x, W₁ x = W x * (H x + 1)) (v : Integrable W₁ μ) (u : Local S p f) :
    (∫ x, bias μ W₁ g x * f x ∂μ) =
      (∫ x, (bias μ W g * H) x * f x ∂μ) + (∫ x, bias μ W g x * f x ∂μ) -
      (∫ x, W₁ x * f x ∂μ) * (readAt μ W₁ g - readAt μ W g) := by
  have y := bias_int a t
  have e : (fun x => bias μ W₁ g x * f x) =
      fun x => ((bias μ W g * H * f) x + (bias μ W g * f) x) -
        (W₁*f) x * (readAt μ W₁ g - readAt μ W g) := by
    funext x
    simp only [bias,Pi.mul_apply,d₁]
    ring
  have j := integrable_right (integrable_right y c.meas c.bound) u.meas u.bound
  have i := integrable_right y u.meas u.bound
  have ji : Integrable (fun x => (bias μ W g * H * f) x + (bias μ W g * f) x) μ := j.add i
  rw [e,integral_sub ji ((integrable_right v u.meas u.bound).mul_const _),
    integral_add j i,integral_mul_const]
  rfl

omit [IsProbabilityMeasure μ] in
lemma bias_delta (a : Integrable W μ) (t : Local T q g) (c : Price μ A H K)
    (d₁ : ∀ x, W₁ x = W x * (H x + 1)) (v : Integrable W₁ μ)
    (z : Z μ W ≠ 0) (z₁ : Z μ W₁ ≠ 0) :
    ‖Z μ W₁‖ * ‖readAt μ W₁ g - readAt μ W g‖ = ‖∫ x, (bias μ W g * H) x ∂μ‖ := by
  have h := bias_shift a t c d₁ v Local.one
  simp only [Pi.one_apply,mul_one,bias_zero a z t,bias_zero v z₁ t,add_zero] at h
  rw [← norm_mul]
  exact congrArg norm (sub_eq_zero.mp h.symm).symm

end YMCS.Marked.Patch
end
