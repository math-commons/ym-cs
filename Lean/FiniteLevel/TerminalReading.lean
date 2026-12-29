import TerminalFlux
/-!
# One normalized Haar identity retaining the real cutoff error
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

namespace Fiber
variable (p : Fiber n w ι) (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable (f g : X → ℂ) (c : ℂ)

def rest (x : X) := f x - c - p.action x

def face := (∫ x, p.boundary x ∂μ) / (∫ x, w x ∂μ)

omit [CompactSpace X] [BorelSpace X] [MeasurableMul X] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] in
theorem restore (hi : (∫ x, w x ∂μ) ≠ 0) (iw : Integrable w μ)
    (ha : Integrable (fun x => w x * p.action x) μ)
    (hr : Integrable (fun x => w x * p.rest f c x) μ) :
    mean μ w f = c + mean μ w p.action + mean μ w (p.rest f c) := by
  have e (x : X) : w x * f x = w x * c + w x * p.action x + w x * p.rest f c x := by
    unfold rest
    ring
  unfold mean
  simp_rw [e]
  rw [integral_add ((iw.mul_const c).fun_add ha) hr, integral_add (iw.mul_const c) ha,
    integral_mul_const,add_div,add_div, mul_comm _ c, mul_div_cancel_right₀ _ hi]

structure Valid : Prop where
  nonzero : (∫ x, w x ∂μ) ≠ 0
  weight : Integrable w μ
  output : Integrable (fun x => w x * g x) μ
  periodic : Integrable (fun x => w x * p.winding g x) μ
  cutoff : Integrable p.boundary μ
  force : Integrable (fun x => w x * p.action x) μ
  high : Integrable (fun x => w x * p.rest f c x) μ

theorem relation (hn : n ≠ 0) (h : p.Valid μ f g c) :
    mean μ w f = c + n⁻¹ * mean μ w g + (mean μ w (p.rest f c) +
      n⁻¹ * (mean μ w (p.winding g) + p.face μ)) := by
  have y := p.force μ g h.output h.periodic h.cutoff h.force
  rw [p.restore μ f c h.nonzero h.weight h.force h.high]
  have e := congrArg (fun z => n⁻¹ * z) y
  rw [inv_mul_cancel_left₀ hn] at e
  rw [e]
  unfold face
  ring

end Fiber

#print axioms Fiber.restore
#print axioms Fiber.relation

end YMCS.Terminal
