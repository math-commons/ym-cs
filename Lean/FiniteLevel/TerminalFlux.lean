import TerminalHaar
/-!
# Pointwise cancellation in the weighted divergence
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open MeasureTheory YMCS.Torus.WilsonLoop.Time.Charge

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Group X] [MeasurableMul X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

variable {ι : Type} [Fintype ι] {n c : ℂ} {f g w : X → ℂ}

def mean (μ : Measure X) (w f : X → ℂ) := (∫ x, w x * f x ∂μ) / (∫ x, w x ∂μ)

namespace Fiber
variable (p : Fiber n w ι)

def action (x : X) := ∑ i, p.W i x * p.E i x
def divergence (x : X) := ∑ i, p.dW i x
def winding (g : X → ℂ) (x : X) := p.divergence x - g x + ∑ i, p.W i x * p.Δ i x
def boundary (x : X) := ∑ i, p.b i x * p.W i x

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableMul X] in
theorem point (g : X → ℂ) (x : X) :
    ∑ i, p.term i x =
       (w x * g x + w x * p.winding g x + p.boundary x)
              - n * (w x * p.action x) := by
  have eq (i : ι) : p.term i x =
      (w x * p.dW i x + w x * (p.W i x * p.Δ i x) + p.b i x * p.W i x)
      - n * (w x * (p.W i x * p.E i x)) := by
    unfold term
    ring
  simp only [eq, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
    winding, divergence, boundary, action]
  ring

variable (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem force (g : X → ℂ)
    (hg : Integrable (fun x => w x * g x) μ)
    (hw : Integrable (fun x => w x * p.winding g x) μ)
    (hb : Integrable p.boundary μ)
    (ha : Integrable (fun x => w x * p.action x) μ) :
    n * mean μ w p.action = mean μ w g + mean μ w (p.winding g) +
       (∫ x, p.boundary x ∂μ) / (∫ x, w x ∂μ) := by
  have t := p.total_zero μ
  simp_rw [p.point g] at t
  rw [integral_sub ((hg.fun_add hw).fun_add hb) (ha.const_mul n),
    integral_add (hg.fun_add hw) hb,integral_add hg hw,integral_const_mul,sub_eq_zero] at t
  unfold mean
  rw [← add_div, ← add_div, ← mul_div_assoc, t]

end Fiber

#print axioms Fiber.point
#print axioms Fiber.force

end YMCS.Terminal
