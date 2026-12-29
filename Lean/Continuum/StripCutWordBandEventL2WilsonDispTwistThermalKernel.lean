import StripCutWordBandEventL2WilsonDispTwistFisherTests
/-! Normalized positive density of a zero-width patch in a finite transfer representation. -/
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
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable [Fintype I] {A B : Type}
  [TopologicalSpace A] [TopologicalSpace B] [Group A] [Group B]
  [MeasurableSpace A] [MeasurableSpace B] {ζ : Measure B} {ξ : Measure A}
  [BorelSpace A] [BorelSpace B] [CompactSpace A] [CompactSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B]
  [IsProbabilityMeasure ξ] [IsProbabilityMeasure ζ]
  {O : Bridge.Open A B J ζ} (T : Gate O I)

def patch (T : Gate O I) (ξ : Measure A) [IsProbabilityMeasure ξ] (s : ℕ) (z : Patch A B 0) :=
  ((T.heat ξ)^s * T.sealed z).trace.re / ((T.heat ξ)^(s+1)).trace.re

lemma patch_nn (s : ℕ) (z : Patch A B 0) :
    0 ≤ patch T ξ s z :=
  div_nonneg (Words.trace_pair ((T.positive (μ:=ξ)).pow s) (sealed_positive T z))
    (Complex.nonneg_iff.mp (((T.positive (μ:=ξ)).pow (s+1)).trace_nonneg)).1

omit [BorelSpace A] [BorelSpace B] [CompactSpace A] [CompactSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B] [IsProbabilityMeasure ζ] in
lemma patch_cont (s : ℕ) : Continuous (patch T ξ s) := by
  unfold patch
  have t : Continuous (fun z : Patch A B 0 => ((T.heat ξ)^s * T.sealed z).trace) :=
    (continuous_const.matrix_mul T.sealed_cont).matrix_trace
  exact (Complex.continuous_re.comp t).div_const _

end Thermal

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
