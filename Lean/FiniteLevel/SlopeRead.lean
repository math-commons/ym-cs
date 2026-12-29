import SlopeWard
/-!
# Integrating the alternating response under the oriented sphere-volume identity
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


open MeasureTheory

def point (q : Triple) : Tensor := fun i k j => deriv (bubble q i k j) 0

def band (μ : Measure Triple) : Tensor := fun i k j => ∫ q, point q i k j ∂μ

theorem integral_polar (μ : Measure Triple)
    (b : ∀ i k j, Integrable (fun q => point q i k j) μ) :
    polar (band μ) = -4 * (∫ q, radial q ∂μ : ℝ) := by
  have p : polar (band μ) = ∫ q, polar (point q) ∂μ := by
    unfold polar band
    rw [integral_div]
    rw [← integral_sub (b 0 1 2) (b 0 2 1)]
    erw [← integral_add ((b 0 1 2).sub (b 0 2 1)) (b 1 2 0)]
    erw [← integral_sub (((b 0 1 2).sub (b 0 2 1)).add (b 1 2 0)) (b 1 0 2)]
    erw [← integral_add ((((b 0 1 2).sub (b 0 2 1)).add (b 1 2 0)).sub (b 1 0 2)) (b 2 0 1)]
    erw [← integral_sub (((((b 0 1 2).sub (b 0 2 1)).add (b 1 2 0)).sub (b 1 0 2)).add
      (b 2 0 1)) (b 2 1 0)]
    rfl
  have r (q) : polar (point q) = -4*(radial q:ℂ) := response_jacobian q
  rw [p]
  simp only [r,integral_const_mul,integral_complex_ofReal]

def factor := (2*(Real.pi:ℂ))^3

theorem first_order {μ : Measure Triple} (b : ∀ i k j, Integrable (fun q => point q i k j) μ)
    (d : ∫ q, radial q ∂μ = -2 * Real.pi^2)
    (T : Tensor) (h : Transverse T)
    (e : ∀ i k j, i ≠ k → k ≠ j → i ≠ j → T i k j = band μ i k j / factor) :
    T 0 1 2 = 1 / (Real.pi:ℂ) := by
  have t : polar T = polar (band μ) / factor := by
    unfold polar
    rw [e 0 1 2 (by decide) (by decide) (by decide),e 0 2 1 (by decide) (by decide) (by decide),
      e 1 2 0 (by decide) (by decide) (by decide),e 1 0 2 (by decide) (by decide) (by decide),
      e 2 0 1 (by decide) (by decide) (by decide),e 2 1 0 (by decide) (by decide) (by decide)]
    ring
  rw [← h.fundamental,t,integral_polar μ b,d]
  apply leading
  unfold factor
  push_cast
  ring

#print axioms integral_polar
#print axioms first_order

end YMCS.Terminal.Band
