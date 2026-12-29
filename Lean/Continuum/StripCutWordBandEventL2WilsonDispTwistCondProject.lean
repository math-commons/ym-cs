import StripCutWordBandEventL2WilsonDispTwistLift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
/-! Local Hilbert space projection for the real part of a change of weight. -/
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

def power (μ : Measure X) (f : X → ℝ) (S : Set X) := ∫ x in S, f x ^ 2 ∂μ

lemma power_nn (μ : Measure X) (f : X → ℝ) (S : Set X) : 0 ≤ power μ f S :=
  integral_nonneg fun _ => sq_nonneg _



lemma cross_term (h : m₁ ≤ mX) (a : MemLp f 2 μ) (s : MeasurableSet[m₁] S) :
    (∫ x in S, μ[f | m₁] x * f x ∂μ) = power μ (μ[f | m₁]) S := by
  have b : MemLp (μ[f | m₁]) 2 μ := a.condExp (by norm_num)
  have u := b.integrable_mul a
  have e := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_condExp (m:=m₁) (f:=f) (μ:=μ)) u (a.integrable (by norm_num))
  have t := setIntegral_condExp h u s
  refine t.symm.trans ?_
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [e] with x v
  simpa only [Pi.mul_apply,sq] using v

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
