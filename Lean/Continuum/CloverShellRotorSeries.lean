import CloverShellRotorReach
/-! Countable weighted costs multiply under the full complex exponential. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

variable {α : Type*} [Countable α] {u : α → (ι → E) → ℂ} {c : α → ℝ}

lemma Weighted.sum (h : HasSum c K) (v : ∀ j, Weighted μ A w d (u j) (c j)) :
    Weighted μ A w d (fun x => ∑' j, u j x) K := by
  refine ⟨Price.sum h (fun j => (v j).price),?_⟩
  intro W M a m r S p f t b z y q
  change ‖∫ x, W x * (∑' j, u j x) * f x ∂μ‖ ≤ _
  simp_rw [mul_right_comm (W _) _ (f _)]
  change ‖∫ x, (W*f) x * (∑' j, u j x) ∂μ‖ ≤ _
  rw [sum_integral (integrable_right a t.meas t.bound) h.summable
    (fun i => (v i).price.meas) (fun i => (v i).price.bound)]
  refine tsum_of_norm_bounded ((((h.mul_left M).mul_right _).mul_right p).mul_right b) ?_
  intro i
  simp only [Pi.mul_apply,mul_right_comm (W _) (f _)]
  exact (v i).shift a m r t b z y q

lemma Weighted.scalar (μ : Measure (ι → E)) (A : Finset ι) (w : ι → ℝ) (d c : ℝ) (z : 0 ≤ c) :
    Weighted μ A w d (fun _ => (c:ℂ)) c := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z] using Weighted.const μ A w d c

lemma Weighted.growth (h : Weighted μ A w d f p) :
    Weighted μ A w d (fun x => Complex.exp (f x) - 1) (Real.exp p - 1) := by
  have a (z : ℂ) := YMCS.OrderedExp.shifted z
  simp only [← Complex.exp_eq_exp_ℂ] at a
  have u := YMCS.OrderedExp.shifted p
  rw [← Real.exp_eq_exp_ℝ] at u
  simp_rw [← (a _).tsum_eq]
  apply Weighted.sum u
  intro n
  simp only [Complex.real_smul,smul_eq_mul]
  exact (Weighted.scalar μ A w d ((↑(n+1).factorial)⁻¹) (by positivity)).mul (h.power (n+1))

lemma Weighted.gain (h : Weighted μ A w d f p) (k : p ≤ 1/2) :
    Weighted μ A w d (fun x => Complex.exp (f x) - 1) (2*p) := by
  refine h.growth.mono ?_
  have a := Real.exp_bound_div_one_sub_of_interval h.price.nn (by linarith : p < 1)
  have b := (le_div_iff₀ (by linarith : 0 < 1-p)).mp a
  nlinarith only [b, h.price.nn, k,
    mul_nonneg (show 0 ≤ 1/2-p by linarith) h.price.nn,
    mul_nonneg (show 0 ≤ 1/2-p by linarith) (sub_nonneg.mpr (Real.one_le_exp h.price.nn))]


end YMCS.Marked.Patch
end
