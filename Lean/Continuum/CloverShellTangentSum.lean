import CloverShellTangentMultiply
/-! Combine countably many supported changes before estimating the normalized response. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {α : Type*} [Countable α] {u : α → (ι → E) → ℂ} {b : α → ℝ}

omit [LinearOrder ι] in
lemma sum_integral (w : Integrable W μ) (h : Summable b)
    (m : ∀ i, Measurable (u i)) (e : ∀ i x, ‖u i x‖ ≤ b i) :
    (∫ x, W x * (∑' i, u i x) ∂μ) = ∑' i, ∫ x, W x * u i x ∂μ := by
  have y (i) := integrable_right w (m i) (e i)
  have z : Summable (fun i => ∫ x, ‖W x * u i x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun x => norm_nonneg _))
      _ (h.mul_left (∫ x, ‖W x‖ ∂μ))
    intro i
    rw [← integral_mul_const]
    exact integral_mono (y i).norm (w.norm.mul_const (b i))
      (fun x => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (e i x) (norm_nonneg _)))
  simp_rw [← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm y z).symm

lemma Price.sum (h : HasSum b K) (v : ∀ j, Price μ A (u j) (b j)) :
    Price μ A (fun x => ∑' j, u j x) K := by
  refine ⟨ge_of_tendsto' h (fun _ => Finset.sum_nonneg (fun i _ => (v i).nn)),?_,
    fun x => tsum_of_norm_bounded h (fun i => (v i).bound x),?_⟩
  · exact Measurable.tsum (fun i => (v i).meas)
  intro W M w z a S p f t
  change ‖∫ x, W x * (∑' j, u j x) * f x ∂μ‖ ≤ _
  simp_rw [mul_right_comm (W _) _ (f _)]
  change ‖∫ x, (W*f) x * (∑' j, u j x) ∂μ‖ ≤ _
  rw [sum_integral (integrable_right w t.meas t.bound) h.summable (fun i => (v i).meas)
    (fun i => (v i).bound)]
  refine tsum_of_norm_bounded (((h.mul_left M).mul_right _).mul_right p) ?_
  intro i
  simp only [Pi.mul_apply,mul_right_comm (W _) (f _)]
  exact (v i).acts w z a t

end YMCS.Marked.Patch
end
