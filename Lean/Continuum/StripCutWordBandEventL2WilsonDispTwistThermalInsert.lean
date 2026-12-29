import StripCutWordBandEventL2WilsonDispTwistThermalKernel
/-! Move the transfer power under the gate integral for arbitrary bounded masks. -/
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

lemma trace_insert (f : Mask (Patch A B 0)) (M : WilsonSlice.Mat I) :
    (M * T.value ξ f).trace.re =
    ∫ z, f.f z * (M*T.sealed z).trace.re ∂Bridge.Strip.base ξ ζ 0 := by
  have i := (T.integrable (μ:=ξ) f).const_mul M
  have t : Integrable (fun z => (M*(f.f z • T.sealed z)).trace) (Bridge.Strip.base ξ ζ 0) :=
    (traceLinearMap I ℝ ℂ).toContinuousLinearMap.integrable_comp i
  unfold Gate.value
  have v := mean_sandwich (T.integrable (μ:=ξ) f) M 1
  simp only [Matrix.mul_one] at v
  rw [← v,mean_trace i]
  refine (integral_re t).symm.trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  change (M * (f.f z • T.sealed z)).trace.re = _
  simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem observe (s : ℕ) (f : Mask (Patch A B 0)) :
    (∫ z, f.f z * patch T ξ s z ∂Bridge.Strip.base ξ ζ 0) =
      ((T.heat ξ)^s * T.value ξ f).trace.re / ((T.heat ξ)^(s+1)).trace.re := by
  simp only [patch,← mul_div_assoc,integral_div,trace_insert]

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
