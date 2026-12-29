import StripCutWordBandEventL2WilsonDispTwistCondProject
/-! A local mass excess forces an explicit first-moment tail. -/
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
namespace Conditional
variable {k : ℤ}

variable {X : Type} {m₁ m₂ : MeasurableSpace X} [mX : MeasurableSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
variable {S : Set X}

def high (f : X → ℝ) (b : ℝ) := {x | b < f x}

lemma high_meas (a : Measurable f) (b : ℝ) : MeasurableSet (high f b) :=
  measurableSet_lt measurable_const a

theorem tail (a : Measurable f) (d : Integrable f μ) (S : Set X) {b : ℝ} (p : 0 ≤ b) :
    (∫ x in S, f x ∂μ) ≤ b * μ.real S + ∫ x in S ∩ high f b, f x ∂μ := by
  have t := high_meas a b
  rw [← setIntegral_indicator t,mul_comm b,← smul_eq_mul,← setIntegral_const,
    ← integral_add (integrable_const _) (d.indicator t).integrableOn]
  apply integral_mono d.integrableOn ((integrable_const _).add (d.indicator t).integrableOn)
  intro x
  rw [Pi.add_apply]
  by_cases h : x ∈ high f b
  · rw [Set.indicator_of_mem h]
    exact le_add_of_nonneg_left p
  · rw [Set.indicator_of_notMem h,add_zero]
    exact le_of_not_gt h

end Conditional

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
