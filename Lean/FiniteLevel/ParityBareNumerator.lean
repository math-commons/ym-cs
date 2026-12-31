import ParityCloverQuadratic
import ParityBarePhase
/-!
# The first possible odd term of the full two-clover integrand

Both limits retain all numerical factors and divide the determinant by
its free value. The fixed-β expansion starts at degree six. Restoring
β = 1/t² in both fields and the gauge factor leaves degree two with
Maxwell weight. No integration or change of limits is used.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
variable {N : Shape} {U : ℝ → Field N} {A : Fields N}

def bareProduct (β : ℝ) (x y : Site N) (e f : Label) (U : Field N) :=
  Torus.gauge β U * (relative U).im * (Y β U x e).re * (Y β U y f).re

def insertion (x y : Site N) (e f : Label) (A : Fields N) :=
  Wilson.quadratic N A * leading A x e * leading A y f

theorem real_Y_limit (β : ℝ) (A : Fields N) (x : Site N) (e : Label) :
    Tendsto (fun t : ℝ => (Y β (Wilson.path A t) x e).re / t^2) (𝓝[≠] 0)
      (𝓝 (β * leading A x e)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (Y_limit (path_tangent A) β x e)
  simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.div_ofReal_re,
    ← Complex.ofReal_mul,Complex.ofReal_re] using h

lemma restore (U : Field N) (x : Site N) (e : Label) (t : ℝ) :
    (Y (t^2)⁻¹ U x e).re = (Y 1 U x e).re / t^2 := by
  have z : Y (t^2)⁻¹ U x e = Y 1 U x e / ((t^2:ℝ):ℂ) := by
    rw [Y,Y,Complex.ofReal_inv,Complex.ofReal_one]
    ring
  rw [z,Complex.div_ofReal_re]

theorem degree_six (β : ℝ) (x y : Site N) (e f : Label) (A : Fields N) :
    Tendsto (fun t : ℝ => bareProduct β x y e f (Wilson.path A t) / t^6)
      (𝓝[≠] 0) (𝓝 (β^2 * insertion x y e f A)) := by
  have h := (((gauge_fixed β A).mul (odd_limit A)).mul
    (real_Y_limit β A x e)).mul (real_Y_limit β A y f)
  rw [show 1 * Wilson.quadratic N A * (β * leading A x e) * (β * leading A y f) =
    β^2 * insertion x y e f A by unfold insertion; ring] at h
  apply h.congr'
  filter_upwards with t
  unfold bareProduct
  ring

theorem scaled_numerator (x y : Site N) (e f : Label) (A : Fields N) :
    Tendsto (fun t : ℝ => bareProduct (t^2)⁻¹ x y e f (Wilson.path A t) / t^2)
      (𝓝[≠] 0) (𝓝 (freeWeight A * insertion x y e f A)) := by
  have h := (((gauge_scaling A).mul (odd_limit A)).mul
    (real_Y_limit 1 A x e)).mul (real_Y_limit 1 A y f)
  simp only [one_mul,mul_assoc] at h
  simp only [insertion,mul_assoc]
  apply h.congr'
  filter_upwards with t
  rw [bareProduct,restore,restore]
  ring

#print axioms real_Y_limit
#print axioms degree_six
#print axioms scaled_numerator
end YMCS.Curvature.Block.Clover
end
