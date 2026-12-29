import StripCutWordBandEventL2Quadratic
/-! For a mean-zero density the least constant in the variance inequality is its squared integral norm. -/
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

lemma center_sq_int (ρ : Measure X) [IsProbabilityMeasure ρ] (f : Mask X) (t : ℝ) :
    Integrable (fun x => (f.f x-t)^2) ρ := by
  have e : (fun x => (f.f x-t)^2) = fun x => f.f x^2 - (2*t)*f.f x + t^2 := by
    funext x
    ring
  rw [e]
  exact ((mask_sq ρ f).sub ((mask_int ρ f).const_mul (2*t))).add (integrable_const _)

lemma spread_nn (ρ : Measure X) [IsProbabilityMeasure ρ] (f : Mask X) :
    0 ≤ spread ρ f.f := by
  rw [← center_norm]
  exact integral_nonneg fun _ => sq_nonneg _

theorem best (a : Integrable w ρ) (z : (∫ x, w x ∂ρ) = 0)
    (q : Integrable (fun x => w x ^ 2) ρ) :
    Controls ρ w (information ρ w) := by
  intro f
  let t := ∫ x, f.f x ∂ρ
  have h : Integrable (fun x => f.f x*w x) ρ := integral_mask measurable_id a f
  have e : Integrable (fun x => (f.f x-t)*w x) ρ := by
    simp only [sub_mul]
    exact h.sub (a.const_mul _)
  have l : score ρ w (fun x => f.f x-t) = score ρ w f.f := by
    simp only [score,sub_mul]
    rw [integral_sub h (a.const_mul _),integral_const_mul,z,mul_zero,sub_zero]
  have y := schwarz (center_sq_int ρ f t) q e
  have c : information ρ (fun x => f.f x-t) = spread ρ f.f := center_norm f
  rwa [l,c] at y

theorem optimal (a : Integrable w ρ) (h : Measurable w) (z : (∫ x, w x ∂ρ) = 0)
    (q : Integrable (fun x => w x ^ 2) ρ) (p : 0 ≤ c) :
    Controls ρ w c ↔ information ρ w ≤ c := by
  refine ⟨fun e => (e.square p a h z).2,fun b f => ?_⟩
  exact (best a z q f).trans (mul_le_mul_of_nonneg_left b (spread_nn ρ f))

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
