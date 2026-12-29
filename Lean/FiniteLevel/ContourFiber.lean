import ContourAverage
/-!
# Combining a holomorphic fiber logarithm and an output energy moment on a fixed cut
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open Metric MeasureTheory
/-- X is the output cap. Y is the fixed compact set of integration variables,
with any positive reference measure. The parameter θ allows the exponential
moment of A to be available only at a small energy coefficient. -/
structure Fiber where
  X : Type
  Y : Type
  [mx : MeasurableSpace X]
  [my : MeasurableSpace Y]
  μ : Measure X
  ν : Measure Y
  w : X → Y → ℝ
  φ : X → Y → ℝ
  A : X → ℝ
  θ : ℝ
  V : ℝ
  R : ℝ
  F : X → ℂ → ℂ
  a : X → ℝ
  c : X → ℝ

attribute [instance] Fiber.mx Fiber.my
namespace Fiber
variable (f : Fiber)

def W (x : f.X) := ∫ y, f.w x y ∂f.ν
def D (x : f.X) := ‖tilt f.ν (f.w x) (f.φ x) Complex.I‖
def positive := ∫ x, f.W x ∂f.μ
def signed := ∫ x, f.D x ∂f.μ

structure Control : Prop where
  nn : 0 ≤ f.θ
  small : f.θ ≤ 1
  disk : 1 < f.R
  iw : Integrable f.W f.μ
  idens : Integrable f.D f.μ
  ia : Integrable (fun x => f.D x * Real.exp (f.A x)) f.μ
  moment : (∫ x, f.D x * Real.exp (f.A x) ∂f.μ) ≤ Real.exp f.V * f.signed
  diff : ∀ x, DifferentiableOn ℂ (f.F x) (ball 0 f.R)
  val : ∀ x, ∀ z ∈ ball (0:ℂ) f.R, tilt f.ν (f.w x) (f.φ x) z =
    Complex.exp (f.a x + z * f.c x + f.F x z)
  size : ∀ x, ∃ B : ℝ, 2*B*(1/f.R)^2 ≤ f.θ*f.A x ∧
    ∀ z ∈ ball (0:ℂ) f.R, ‖f.F x z‖ ≤ B

variable {f}

theorem Control.price (h : f.Control) :
    f.positive ≤ Real.exp (f.θ * f.V) * f.signed := by
  refine average h.nn h.small h.iw h.idens h.ia
    (Filter.Eventually.of_forall (fun x => norm_nonneg _)) ?_ h.moment
  refine Filter.Eventually.of_forall fun x => ?_
  obtain ⟨B,b,s⟩ := h.size x
  exact (phase_loss f.ν (f.w x) (f.φ x) (f.a x) (f.c x) h.disk (h.diff x) s (h.val x)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (norm_nonneg _))

end Fiber

#print axioms Fiber.Control.price

end YMCS.Contour
