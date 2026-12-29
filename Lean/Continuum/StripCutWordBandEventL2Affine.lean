import StripCutWordBandEventL2Masks
/-! Affine changes of a mask and exact scaling of its integrated variance under a probability. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}

variable [IsProbabilityMeasure ρ]

lemma mask_int (ρ : Measure X) [IsProbabilityMeasure ρ] (f : Mask X) :
    Integrable f.f ρ := by
  simpa using integral_mask measurable_id
    (integrable_const (μ := ρ) (1:ℝ)) f

lemma mask_sq (ρ : Measure X) [IsProbabilityMeasure ρ] (f : Mask X) :
    Integrable (fun x => f.f x ^ 2) ρ := by
  simpa only [sq,Mask.mul] using mask_int ρ (f.mul f)

lemma affine_mean (f : Mask X) (a b : ℝ) :
    (∫ x, (a*f.f x+b) ∂ρ) = a*(∫ x, f.f x ∂ρ)+b := by
  rw [integral_add ((mask_int ρ f).const_mul _) (integrable_const _),integral_const_mul]
  simp

lemma affine_second (f : Mask X) (a b : ℝ) :
    (∫ x, (a*f.f x+b)^2 ∂ρ) =
      a^2*(∫ x, f.f x^2 ∂ρ) + 2*a*b*(∫ x, f.f x ∂ρ) + b^2 := by
  have e : (fun x => (a*f.f x+b)^2) =
      fun x => a^2*f.f x^2 + 2*a*b*f.f x + b^2 := by funext x; ring
  have h : Integrable (fun x => a^2*f.f x^2 + 2*a*b*f.f x) ρ :=
    ((mask_sq ρ f).const_mul (a^2)).add ((mask_int ρ f).const_mul (2*a*b))
  rw [e,integral_add h
    (integrable_const _),integral_add ((mask_sq ρ f).const_mul _) ((mask_int ρ f).const_mul _),
    integral_const_mul,integral_const_mul]
  simp

lemma affine_spread (f : Mask X) (a b : ℝ) :
    spread ρ (fun x => a*f.f x+b) = a^2*spread ρ f.f := by
  rw [spread,spread,affine_second,affine_mean]
  ring

lemma center_norm (f : Mask X) :
    (∫ x, (f.f x - (∫ y, f.f y ∂ρ))^2 ∂ρ) = spread ρ f.f := by
  simpa only [one_mul,← sub_eq_add_neg] using
    (affine_second (ρ := ρ) f 1 (-(∫ y, f.f y ∂ρ))).trans
      (show _ = spread ρ f.f by unfold spread; ring)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
