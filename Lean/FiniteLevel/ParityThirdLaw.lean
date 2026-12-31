import JetOddResponse
/-!
# Changing the normalization and representatives of the two marks
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
namespace YMCS.Curvature.Jet.Response
variable {E : Type} [MeasurableSpace E] (μ : Measure E)

lemma cov_right (a f : E → ℝ) (c : ℝ) :
    cov μ a (fun x => c * f x) = c * cov μ a f := by
  rw [cov,cov,integral_const_mul]
  have h : (fun x => a x * (c * f x)) = (fun x => c * (a x * f x)) := by
    funext x; ring
  rw [h,integral_const_mul]
  ring

theorem third_scale (a f g : E → ℝ) (c d : ℝ) :
    third μ a (fun x => c * f x) (fun x => d * g x) = (c*d) * third μ a f g := by
  have e : (fun x => c * f x * (d * g x)) = fun x => c*d * (f x * g x) := by
    funext x; ring
  rw [third,third,e,cov_right,cov_right,cov_right,integral_const_mul,integral_const_mul]
  ring

lemma cov_ae {f g u v : E → ℝ} (a : f =ᵐ[μ] u) (b : g =ᵐ[μ] v) :
    cov μ f g = cov μ u v := by
  rw [cov,cov,integral_congr_ae a,integral_congr_ae b,integral_congr_ae (show (fun x => f x * g x) =ᵐ[μ] (fun x => u x * v x) from a.mul b)]

theorem third_ae {f g h u v w : E → ℝ} (a : f =ᵐ[μ] u) (b : g =ᵐ[μ] v)
    (c : h =ᵐ[μ] w) : third μ f g h = third μ u v w := by
  rw [third,third,cov_ae μ a b,cov_ae μ a c,cov_ae μ a (show (fun x => g x * h x) =ᵐ[μ] (fun x => v x * w x) from b.mul c),
    integral_congr_ae b,integral_congr_ae c]

#print axioms third_scale
#print axioms third_ae
end YMCS.Curvature.Jet.Response
end
