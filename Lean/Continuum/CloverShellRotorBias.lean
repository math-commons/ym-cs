import CloverShellRotorSeries
/-! Represent covariance by integration against a centered complex density. -/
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

def bias (μ : Measure (ι → E)) (W g : (ι → E) → ℂ) :=
  fun x => W x * (g x - readAt μ W g)

omit [IsProbabilityMeasure μ] in
lemma bias_local (a : Local A M W) (t : Local T q g) :
    ∃ L, Local (A ∪ T) L (bias μ W g) := by
  let z := readAt μ W g
  have h : Local T (q+‖z‖) (fun x => g x - z) :=
    ⟨add_nonneg t.nn (norm_nonneg _),t.meas.sub measurable_const,
      fun x => (norm_sub_le _ _).trans (add_le_add (t.bound x) le_rfl),
      fun x y v => congrArg (· - z) (t.depends x y v)⟩
  exact ⟨_,a.mul h⟩

omit [LinearOrder ι] [IsProbabilityMeasure μ] in
lemma bias_int (a : Integrable W μ) (t : Local T q g) :
    Integrable (bias μ W g) μ := by
  unfold bias
  simp only [mul_sub]
  exact (integrable_right a t.meas t.bound).sub (a.mul_const (readAt μ W g))

omit [LinearOrder ι] [IsProbabilityMeasure μ] in
lemma bias_zero (a : Integrable W μ) (z : Z μ W ≠ 0) (t : Local T q g) :
    ∫ x, bias μ W g x ∂μ = 0 := by
  have u : Integrable (fun x => W x * g x) μ := integrable_right a t.meas t.bound
  simp only [bias,mul_sub]
  rw [integral_sub u (a.mul_const _),integral_mul_const,show (∫ x, W x ∂μ) = Z μ W from rfl,mul_comm,normalize z,sub_self]

end YMCS.Marked.Patch
end
