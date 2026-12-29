import StripCutWordBandEventL2WilsonDispTwistBlockTiny
/-! The two rotated continuous tests are bounded by the paired cap probabilities. -/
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
namespace Block
variable {k : ℤ}

variable {L M : ℕ} {u B : ℝ} {μ : Measure SU} [IsProbabilityMeasure μ]

def movedMean (μ : Measure SU) (n : ℕ) (Q : SU) :=
  ∫ A, profile n (Q*A) ∂μ

lemma flipped (μ : Measure SU) (n : ℕ) (Q : SU) :
    movedMean μ n Q = movedMean (μ.map Inv.inv) n Q⁻¹ := by
  have m : Continuous (fun A : SU => profile n (Q⁻¹*A)) :=
    (profile_cont n).comp (continuous_const.mul continuous_id)
  rw [movedMean,movedMean,integral_map measurable_inv.aemeasurable m.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun A => ?_)
  change profile n (Q*A) = profile n (Q⁻¹*A⁻¹)
  have h : halfTrace (Q*A) = halfTrace (Q⁻¹*A⁻¹) := by
    rw [← mul_inv_rev,trace_inv,halfTrace,halfTrace,su_cyclic]
  rw [profile,profile,h]

lemma rotated_upper (μ : Measure SU) [IsProbabilityMeasure μ] (n : ℕ) (B : ℝ) (s : Cube m) :
    movedMean μ n (point3 s)⁻¹ ≤ μ.real (patch n B s) + exp (-(B/16)) := by
  let f := fun A => (point3 s)⁻¹*A
  have a : Measurable f := by unfold f; fun_prop
  haveI := Measure.isProbabilityMeasure_map (μ:=μ) a.aemeasurable
  have t := Spatial.profile_upper (μ:=μ.map f) n B
  rw [response,integral_map a.aemeasurable (profile_cont _).aestronglyMeasurable,
    Measure.real,Measure.map_apply a (cap_meas n B)] at t
  exact t

end Block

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
