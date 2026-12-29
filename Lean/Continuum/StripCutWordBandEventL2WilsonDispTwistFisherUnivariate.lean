import StripCutWordBandEventL2WilsonDispTwistFisherEnvelope
import StripCutWordBandEventL2WilsonDispTwistFisherRadial
import StripCutWordBandEventL2WilsonDispTwistFisherSharp
/-! The envelope can be measured entirely in the real half-trace marginal. -/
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
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Fisher
open Conditional Block
variable {k : ℤ}


variable {r E : ℝ → ℝ} {μ : Measure SU}

structure Cover (ρ : Measure ℝ) (r E : ℝ → ℝ) : Prop where
  ok : ∀ᵐ x ∂ρ, Supports r E x
  finite : Integrable E ρ

theorem Sharp.lower (h : Sharp μ (r ∘ halfTrace) C) (p : ∀ x, 0 ≤ r x) (z : Measurable r)
    (b : Cover (μ.map halfTrace) r E) :
    C ≤ ∫ x, E x ∂μ.map halfTrace := by
  obtain ⟨Q,q,_,j⟩ := h 1 one_pos
  have v := average_bound (μ:=μ) p z
    (ae_of_ae_map continuous_half.measurable.aemeasurable b.ok)
    (b.finite.comp_measurable continuous_half.measurable) Q
  rw [integral_map continuous_half.measurable.aemeasurable b.finite.aestronglyMeasurable]
  apply le_of_mul_le_mul_left _ q
  exact (mul_comm _ _).le.trans (j.trans v)

end Fisher

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
