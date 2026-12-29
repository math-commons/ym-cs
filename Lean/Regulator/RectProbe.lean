import HaarVariation
set_option autoImplicit false
open MeasureTheory Real Filter
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Comparison.Laws
noncomputable section
variable {M : Shape} {I J : Laws M} {t : ℝ}

def probe (I : Laws M) (f : Field M → ℂ) := ∫ x, f x * I.a x ∂prior M
def normalizedProbe (I : Laws M) (f : Field M → ℂ) := I.probe f / I.trace

variable {f : Field M → ℂ}
lemma probe_le (I : Laws M) (p : ∀ x, ‖f x‖ ≤ 1) :
    ‖I.probe f‖ ≤ I.mass := by
  apply norm_integral_le_of_norm_le I.ia.norm
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (p x)

lemma probe_diff (I J : Laws M) (m : Measurable f) (p : ∀ x, ‖f x‖ ≤ 1) :
    ‖I.probe f - J.probe f‖ ≤ (I.sub J).mass := by
  have y (U : Laws M) : Integrable (fun x => f x * U.a x) (prior M) := by
    refine U.ia.norm.mono' (m.aestronglyMeasurable.mul U.ia.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (p x)
  have z := (I.sub J).probe_le p
  simp only [probe,sub,mul_sub] at z
  rwa [probe,probe,← integral_sub (y I) (y J)]

def Accurate (I J : Laws M) (t : ℝ) :=
  J.trace ≠ 0 ∧ ‖J.trace / I.trace - 1‖ ≤ exp (-(4*t)) ∧
    ∀ f : Field M → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      ‖I.normalizedProbe f - J.normalizedProbe f‖ ≤ exp (-t)

end
end YMCS.Torus.Vacuum.Comparison.Laws
