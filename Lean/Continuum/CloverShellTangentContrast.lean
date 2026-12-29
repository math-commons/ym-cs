import CloverShellTangentFirst
/-! Comparison against operators with dense support and finite price. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open ProbabilityTheory
variable [IsProbabilityMeasure μ] {W₁ : (ι → E) → ℂ}

variable [Fintype ι]

def contrast (μ : Measure (ι → E)) (W : (ι → E) → ℂ) :=
  fun x => W x / Z μ W - 1

omit [LinearOrder ι] [Fintype ι] in
lemma contrast_integral (w : Integrable W μ) (a : Measurable f) (b : ∀ x, ‖f x‖ ≤ p) :
    (∫ x, contrast μ W x * f x ∂μ) = readAt μ W f - ∫ x, f x ∂μ := by
  simp only [contrast,sub_mul,one_mul,div_mul_eq_mul_div]
  change (∫ x, (W*f) x / Z μ W - f x ∂μ) = _
  rw [integral_sub ((integrable_right w a b).div_const (Z μ W))
    (Integrable.of_bound a.aestronglyMeasurable _ (Eventually.of_forall b)),integral_div,readAt]
  rfl

omit [IsProbabilityMeasure μ] in
lemma Close.reads (a : Close μ W r) : Reads μ univ W ‖Z μ W‖ := by
  intro S p f t
  have h := a.bound t
  rw [readAt,norm_div,div_le_iff₀ (norm_pos_iff.mpr a.live)] at h
  rw [inter_univ,mul_assoc,mul_comm ‖Z μ W‖]
  exact h

lemma Close.reads_diff (a : Close μ W r) (z : 0 ≤ r) :
    Reads μ univ (contrast μ W) (8*r) := by
  intro S p f t
  rw [contrast_integral a.int t.meas t.bound,inter_univ,mul_assoc]
  exact (a.test t).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) t.nn) (by positivity))

lemma Close.transfer (a : Close μ W r) (z : 0 ≤ r) (h : Price μ univ f p) :
    ‖readAt μ W f - ∫ x, f x ∂μ‖ ≤ 8*r*p := by
  have w : Integrable (contrast μ W) μ :=
    (a.int.div_const (Z μ W)).sub (integrable_const (1 : ℂ))
  rw [← contrast_integral a.int h.meas h.bound]
  simpa using h.acts w (by positivity) (a.reads_diff z) Local.one

omit [IsProbabilityMeasure μ] in
lemma Close.price (a : Close μ W r) (h : Price μ univ f p) : ‖readAt μ W f‖ ≤ p := by
  rw [readAt,norm_div,div_le_iff₀ (norm_pos_iff.mpr a.live),mul_comm p]
  simpa using h.acts a.int (norm_nonneg _) a.reads Local.one

end YMCS.Marked.Patch
end
