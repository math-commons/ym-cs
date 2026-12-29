import StripCutWordBandEventL2Square
import Mathlib.Algebra.QuadraticDiscriminant
/-! The mixed integral is bounded by the two quadratic norms, including null directions. -/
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

lemma quadratic (a : Integrable (fun x => g x ^ 2) ρ) (b : Integrable (fun x => w x ^ 2) ρ)
    (h : Integrable (fun x => g x*w x) ρ) (t : ℝ) :
    information ρ (fun x => t*g x+w x) =
      information ρ g*(t*t) + 2*score ρ w g*t + information ρ w := by
  have q : Integrable (fun x => t^2*g x^2 + (2*t)*(g x*w x)) ρ :=
    (a.const_mul (t^2)).add (h.const_mul (2*t))
  have y : (fun x => (t*g x+w x)^2) =
      fun x => t^2*g x^2 + (2*t)*(g x*w x) + w x^2 := by funext x; ring
  unfold information score
  rw [y,integral_add q b,integral_add (a.const_mul _) (h.const_mul _),
    integral_const_mul,integral_const_mul]
  ring

lemma schwarz (a : Integrable (fun x => g x ^ 2) ρ) (b : Integrable (fun x => w x ^ 2) ρ)
    (h : Integrable (fun x => g x*w x) ρ) :
    score ρ w g ^ 2 ≤ information ρ g * information ρ w := by
  have e := discrim_le_zero (a := information ρ g) (b := 2*score ρ w g)
    (c := information ρ w) fun t => (quadratic a b h t) ▸ information_nn ρ (fun x => t*g x+w x)
  unfold discrim at e
  linarith only [e]

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
