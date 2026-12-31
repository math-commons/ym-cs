import JetOddResponse
/-!
# The real first variation of a complex connected covariance

Here the covariance is bilinear. The sign of the first variation
would change for one of the two marks under conjugation.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YMCS.Curvature.Jet.Response
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g x y : Ω → ℂ}

lemma exchange (μ : Measure Ω) (f g : Ω → ℂ) : covariance μ f g = covariance μ g f := by
  unfold covariance
  simp_rw [mul_comm (f _) (g _)]
  rw [mul_comm (∫ t, f t ∂μ)]

lemma real_mark (hf : Integrable f μ) (hg : Integrable g μ)
    (fg : Integrable (fun t => f t * g t) μ) (real : ∀ t, (f t).im = 0) :
    (covariance μ f g).im = cov μ (fun t => (f t).re) (fun t => (g t).im) := by
  rw [covariance,Complex.sub_im,Complex.mul_im,im_avg fg,re_avg hf,im_avg hf,im_avg hg]
  simp [Complex.mul_im,cov,real]

lemma two_changes (hf : Integrable f μ) (hg : Integrable g μ)
    (hx : Integrable x μ) (hy : Integrable y μ)
    (fg : Integrable (fun t => f t * g t) μ) (fy : Integrable (fun t => f t * y t) μ)
    (xg : Integrable (fun t => x t * g t) μ) (xy : Integrable (fun t => x t * y t) μ)
    (a : ℂ) :
    covariance μ (fun t => f t + a*x t) (fun t => g t + a*y t) =
      covariance μ f g + a*(covariance μ f y + covariance μ x g) + a^2*covariance μ x y := by
  have e (t) : (f t + a*x t) * (g t + a*y t) =
      f t*g t + a*(f t*y t + x t*g t) + a^2*(x t*y t) := by ring
  simp only [covariance,e]
  have mid : Integrable (fun t => a*(f t*y t + x t*g t)) μ := (fy.add xg).const_mul a
  have all : Integrable (fun t => f t*g t + a*(f t*y t + x t*g t)) μ := fg.add mid
  rw [integral_add all (xy.const_mul (a^2)),integral_add fg mid,integral_const_mul,integral_const_mul,
    integral_add fy xg,integral_add hf (hx.const_mul a),integral_add hg (hy.const_mul a),
    integral_const_mul,integral_const_mul]
  ring

theorem odd_tangent (hf : Integrable f μ) (hg : Integrable g μ)
    (hx : Integrable x μ) (hy : Integrable y μ)
    (fg : Integrable (fun t => f t * g t) μ) (fy : Integrable (fun t => f t * y t) μ)
    (xg : Integrable (fun t => x t * g t) μ) (xy : Integrable (fun t => x t * y t) μ)
    (rf : ∀ t, (f t).im = 0) (rg : ∀ t, (g t).im = 0) (a : ℝ) :
    (covariance μ (fun t => f t + (a:ℂ)*x t) (fun t => g t + (a:ℂ)*y t)).im =
      a * (cov μ (fun t => (f t).re) (fun t => (y t).im) +
        cov μ (fun t => (g t).re) (fun t => (x t).im)) +
        a^2 * (covariance μ x y).im := by
  have gx : Integrable (fun t => g t * x t) μ := by simpa only [mul_comm] using xg
  rw [two_changes hf hg hx hy fg fy xg xy,exchange μ x g,← Complex.ofReal_pow]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    real_mark hf hg fg rf,real_mark hf hy fy rf,real_mark hg hx gx rg]
  simp [cov,rg]

#print axioms odd_tangent
end YMCS.Curvature.Jet.Response
end
